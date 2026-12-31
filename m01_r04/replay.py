"""R04 Colab payload; run.py prepends the shared R03 Linux bootstrap."""
import resource


def check_tree(name):
    pkg = packages/name
    get('git', 'diff', '--exit-code', '--quiet', cwd=pkg,
        env={'GIT_INDEX_FILE': str(root/(name+'.index'))})
    get('git', 'apply', '--reverse', '--check', lean/'patches'/(name+'-lean4341.patch'), cwd=pkg)


def build_driver():
    # Link the unchanged proof replayer against Comparator's pinned library.
    # An alternate Lake file leaves the tracked project manifest and config alone.
    (cmpdir/'Replay.lean').write_text(REPLAY)
    cfg = (cmpdir/'lakefile.toml').read_text()
    (cmpdir/'replay.toml').write_text(cfg+'\n[[lean_exe]]\nname = "r04Replay"\nroot = "Replay"\n')
    status, _ = run(['lake','-f','replay.toml','build','r04Replay'],cmpdir,must=False)
    emit('native_build',status)
    if status['rc']:
        return None
    driver = cmpdir/'.lake/build/bin/r04Replay'
    if (cmpdir/'Replay.lean').read_text()!=REPLAY or not driver.is_file():
        raise RuntimeError('unexpected native replay build')
    get('git','diff','--exit-code','--quiet',cwd=cmpdir)
    return driver


def group(name, paths, suffix=''):
    try:
        res = patch_replay(name, paths, build_limit=8800, check_limit=7400, native=driver)
        check_tree(name)
        res['tree_rechecked'] = True
    except (OSError, RuntimeError, ValueError, TimeoutError) as exc:
        res = {'error': clean(str(exc))[-1350:]}
    modules = res.get('modules', [])
    ok = bool(res.get('passed') and len(set(modules)) == len(paths) and
              sum(res['roots_by_module'].values()) == res['roots'])
    res.update(package=name, passed=ok, paths=[str(p.relative_to(packages/name)) for p in paths])
    emit('pkg_'+name.replace('-', '_')+suffix, res)
    note(f'PACKAGE {name}{suffix} dual={ok} files={len(paths)} roots={res.get("roots")}')
    return res


def replay_packages():
    # A changed entry in this manifest warrants a new audit, not a silent retry.
    emit('plan', PLAN)
    tools()
    (root/'Enum.lean').write_text(ENUMERATE)
    (root/'Replay.lean').write_text(REPLAY)
    preflight, _ = run(['lake', 'env', 'lean', root/'Replay.lean'], cmpdir)
    emit('driver_compile', preflight)
    global driver
    driver = build_driver()
    controls()
    sources = prepare()
    if {n: len(paths) for n, paths in sources.items()} != PLAN['sources']:
        raise ValueError('R03/R04 source inventory mismatch')
    decisions = {}
    for name in PLAN['order']:
        if time.monotonic()+90 >= deadline:
            break
        paths = sources[name]
        if not paths or len(set(paths)) != len(paths):
            raise ValueError(f'{name}: missing or duplicate source paths')
        result = group(name, paths)
        decisions[name] = result['passed']
        if not result['passed'] and len(decisions) == 1 and name == 'HexBareiss':
            raise RuntimeError('first-package gate failed; inspect pkg_HexBareiss')
        # Separate partitions only for resource/argument-size limits. Keep the
        # first result; a split must cover the original file set exactly.
        limited = (any(result.get(k, {}).get('rc') in (124, -9) for k in ('export', 'lean', 'nanoda'))
                   or 'Argument list too long' in result.get('error', ''))
        if limited and len(paths) > 1 and time.monotonic()+500 < deadline:
            parts = [paths[:len(paths)//2], paths[len(paths)//2:]]
            checks = [group(name, part, '_part'+str(i))['passed'] for i, part in enumerate(parts)]
            decisions[name] = all(checks)
    get('git', 'diff', '--exit-code', '--quiet', '--', 'OAI', 'ComparatorChallenges', 'patches',
        'lakefile.lean', cwd=lean)
    emit('tracked_source_check', True)
    emit('largest_child_maxrss_kib', resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss)
    emit('decisions', decisions)


WALL = PLAN['wall']
remote(workload=replay_packages, audit_id=PLAN['id'], standard_cpu=PLAN['standard_cpu'])
