# Verification Archive: `openai/math` Lean 4.34.1 Dependency-Patch Replay (R04/R05)

Author: Zining Li (Independent Researcher)
License: MIT (`LICENSE` for code) / CC-BY-4.0 (audit receipts and paper)

## Scope

This archive holds sanitized JSON receipts and a standalone Python verifier for an audit of `openai/math` at commit `0364b3e06d1c` (pinned Lean toolchain `leanprover/lean4:v4.34.1`, commit `5045d0056413`, Lake `5.0.0-src+5045d00`, `leanprover/comparator` `d03acab154d2`, `ammkrn/nanoda_lib` `7aa17cf6d5ac`, `leanprover/lean4export` `076e8e57707e`, `Zouuup/landrun` `69e763080fda`).

This archive contains zero `.lean` files and does not run Lean, Lake, Comparator, or `nanoda`. It replays and cross-checks the recorded dual-kernel audit outputs offline using Python 3 standard library modules.

## Re-run the Offline Verifier

```sh
env -i PATH="/usr/bin:/bin" OMP_NUM_THREADS=1 PYTHONDONTWRITEBYTECODE=1 \
  sh reproduce_all.sh
```

`verify_all.py` checks four sets of invariants:

1. **R04 patch replay receipts**: 59 pinned manifest packages, 27 patches forward/reverse applied and tree-matched (24 source-modifying packages covering 703 `.lean` files plus 3 config-only patches: `SphereEversion`, `genl`, `tate-curves-theta`), 24/24 source packages passing both Lean 4.34.1 and `nanoda`, 691 root-bearing modules, 12 zero-root modules (`unexplained = []`, including the `ClassFieldTheory` split across 5 modules and 30 named blocks), 23,078 roots, 1,481,384 matching declarations (closure counts include cross-package overlap), and 13,127,493,231 export bytes.
2. **R05 compatibility-bridge receipts**: 7 groups (`Ord`, `Herbrand`, `Limit`, `Cheby`, `Moved`, `Visibility`, `Wiener`), 13 bridge theorems, permitted axioms limited to `propext`, `Quot.sound`, and `Classical.choice`, zero `sorry` inside bridges, header equality flags, API probe verdicts, and `Herbrand` legacy tactic check (`rc = 0`).
3. **Destructive negative controls**: 7 in-memory mutations (decremented `HexBareiss` `nanoda` count, injected `sorryAx`, dropped `pkg_AINTLIB`, `sorry` in `Ord` bridge, dropped `Wiener` API probe, non-empty `unexplained` zero-root entry, and `caught_sorryAx = false`) that `verify_all.py` must reject with `ValueError`.
4. **Bundle hygiene**: checks for private identifiers, email addresses, `.lean` files, binaries, symlinks, cache files, Python syntax errors, and files over 2 MiB.

## Contents

- `verify_all.py`: standalone stdlib verifier and negative-control suite.
- `reproduce_all.sh`: POSIX shell entrypoint running `verify_all.py`.
- `LICENSE`: MIT License text.
- `m01_r04/M01_R04_{a,b,c,i,j,k}.json`: sanitized R04 execution receipts (`b` ended after resolution before package replay; `c` ended after forward patch application before reverse-check and resolution; `i` passed `ClassFieldTheory` and timed out on `oka`; `j` passed `oka`; `k` passed `AINTLIB`).
- `m01_r04/M01_R05_{b,c}.json`: sanitized R05 bridge execution receipts.
- `m01_r04/audit_r04.json`, `m01_r04/audit_r05.json`: summary tables checked against the session receipts.
- `m01_r04/sources.json`, `m01_r04/zero_root_sources.json`: patched file lists and zero-root accounting.
- `m01_r04/r05_inputs.json`, `m01_r04/r05_wiener_inputs.json`: original/patched headers, bridges, and challenge texts.
- `m01_r04/bridges.py`: original R05 bridge generator archived for provenance only (not executed by `verify_all.py`).

## Sanitization and Known Limitations

- Runner metadata fields (`plan.account`, `run.agent`) were removed from the eight session JSON files, and temporary runner working-directory prefixes were replaced with `<runner_workdir>/`. No theorem counts, axiom lists, patch checks, or control outcomes changed.
- In `m01_r04/M01_R05_c.json`, the JSON text contains a newline escape directly before `@cheby.bigO`. That token is Lean explicit-binder syntax, not an email address.
- During recorded kernel replay runs, `landrun` emitted `Landlock is not available on this kernel: the sandbox is disabled entirely`. Process isolation therefore relied on the container runtime rather than Landlock.
- Declaration totals (`1,481,384`) sum per-package transitive closures and include cross-package overlap.
- This archive covers the Lean 4.34.1 dependency-patch replay (R04/R05) only. It does not audit unformalized PDFs or claim mathematical novelty for `openai/math`.
