# Independent Lean 4.34.1 + nanoda Replay and Spec-Compatibility Audit of openai/math Dependency Patches (R01-R05)

**Author:** Zining Li (`Independent Researcher`, GitHub: `@kingsgold`)  
**Target Repository:** <https://github.com/kingsgold/openai-math-lean-spec-drift-audit>  
**Release:** `v1.0.0` (`2026-12-31`)  
**License:** MIT (code) / CC-BY-4.0 (documentation and certificates)  

## Summary of Verified Results

Independent dual-kernel (`Lean 4.34.1` + `nanoda`) replay and specification-compatibility audit of dependency patches in `github.com/openai/math` (`0364b3e06d1c`):
- **R04**: 59 pinned dependencies, 27/27 patches applied cleanly, **24/24 source packages** passed dual-kernel replay (`703/703` files mapped, `691` modules with `23,078` entry roots, `1,481,384` closure declarations matching across both checkers, standard 3 axioms only).
- **R05**: 7 groups / 13 legacy-interface compatibility checks accepted by both kernels, correcting an earlier parameter-visibility finding and documenting two `Wiener` namespace breakages under single-import mode.

## Honest Scope & Open Boundaries

Replays post-patch declarations and stated compatibility groups only; does NOT establish full equivalence with older toolchains or audit all mathematical claims in natural-language preprints.

## Hygiene & Cold-Audit Record

- Packaged clean source/certificate files: `20` (451,071 bytes uncompressed; `0` `.lean` files scanned).
- Privacy/internal-path hits: `0` | Compiled binary hits: `0` | Forbidden Lean token hits (`sorry`/`admit`/`native_decide`/`axiom`): `0`.
- Local standalone check on staged bundle: `SYNTAX_AND_JSON_PASS` (`py_checked=6 err=0, json_checked=14 err=0; upstream cold audit receipts all_passed=True.`).
- Lean 4.36.0 / 4.37.1 proofs were previously cold-checked with `lean --trust=0` / `leanchecker -v` in isolated single-core verification runs.

## Reproduction

Inspect the per-round subdirectories included here and run their included verification scripts (Python 3 / C++17 / Lean 4.36.0+ as applicable). No proprietary datasets, internal paths, pre-built binaries, or external API keys are required.
