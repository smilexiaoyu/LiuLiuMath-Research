# Verification procedure and status boundaries

The exact target is
`Papers.periodic_ar_algebraic_transcendence.periodic_ar_transcendence : MainStatement.{u}`.
It is a theorem with a proof body. The main-statement audit independently writes
out its full quantified type and prints the actual definitions of the limit,
nonconstant coding, algebraicity, interval witness and real suspension.

## Mechanical procedure

`checks/verify.py` is the reproduction entry. It reads the actual fixed package
manifest and toolchain, checks every dependency checkout SHA, then creates a new
empty output directory. Earlier paper outputs are removed from `LEAN_PATH`.
Each Lean module is rebuilt under all package options, with warnings as errors.
Dependency caches are reused; missing reachable dependency artifacts were prepared
in a separate local overlay without changing the fixed dependency sources.

The unchanged pinned upstream scripts then perform:

1. Source-options and syntactic source lint.
2. `runLinter`, using the already rebuilt objects.
3. Module-system checks.
4. Transitive axiom and duplicate-declaration checks.
5. Per-module `KernelCheck.lean --forbid-new-axioms`.

The script requires the compiled axiom audit to pass the stricter project
allowlist. It feeds the actual `axioms-used` output into the pinned upstream
pre-commit metadata-stamping function. The resulting `formalization.yaml` axiom
metadata is generated from the compiled objects, not supplied manually.

It then exports the exact main declaration and its dependency closure with
`leanexport`. The export is checked for a genuine main proof body and for the
permitted axiom set. `leanchecker --from-export` replays that complete export in
Lean's kernel. `nanoda_bin` independently replays the same bytes with unpermitted
axioms configured as hard errors. The receipt records the export hash and the
hashes of the actual checker executables.

The verification output contains exact commands, exit statuses, source hashes,
checker logs, and a machine-readable `results.json`. These generated files are
distributed separately from the proposed review diff. A PASS reported for a
source-semantic review is not used as evidence that a mechanical check ran.

## PaperLib workflow

The standalone paper must not add shared hub files under `scripts/`; its local
reproduction and regression entries therefore live under `checks/`. Run the
pinned upstream workflow tools from the package as follows:

```sh
python3 .lake/packages/PaperLib/scripts/pre_commit.py --audit-package --fast
python3 .lake/packages/PaperLib/scripts/formalization_yaml.py validate \
  --repo-root . formalization.yaml
```

The fast pre-commit mode checks package layout, links, source options, source
hygiene, metadata and the import graph. It does not itself run the mechanical
proof checks; those are separately run in full by `checks/verify.py`. The final
receipt labels this distinction explicitly.

For the annual-repository diff, run the pinned `doctor.py check-pr` with the local
annual repository, base `704d409a167f1834d9c4b31e8c03bba27373ed83`, year 2026,
category `other`, and slug `periodic-ar-algebraic-transcendence`. The exact invocation
and its actual result are in the workflow receipt. Source-intake eligibility is a
separate check from YAML schema validity.

## Nondegeneracy and finite regression

`main_hypotheses_joint_witness` proves one joint instance of the full domain,
including noninjectivity, a nonconstant coded infinite word, a nonreal algebraic
base and absolute convergence. `existsUnique_limitWord` handles existence and
uniqueness for every period under the main assumptions.

The existing standard-library Python checks independently recompute `012`, `0012`,
`0123`, signed and merged codings, and `β=1+i` using exact Gaussian rationals.
The countercheck with period `0123` and digits `(-4,-4,0,13)` preserves the exact
vanishing of two anchored evaluations and the nonvanishing of the third. These
computations are not used to infer the infinite-word theorem.

## Source and remote boundaries

The [work page](../README.md) links the revised manuscript and its license.
The table below concerns the original frozen-source run, including the earlier
source-intake preflight, not a new submission. No new source-intake run,
native Lake rebuild, remote CI, CLA check, or maintainer review is claimed.

## Recorded local result (2026-12-15, Asia/Shanghai)

The final frozen-source run is `full-clean-verification-v5`. All 45 paper
modules were compiled from empty paper outputs. The complete main proof export
has a proof body and was replayed successfully in both checkers. No Lean source
changed during this run. The exact receipt and logs are delivered separately.

| Gate | Recorded result | Scope |
|---|---|---|
| Lean 4.36.0 and dependency revisions | PASS | Actual version and all 13 manifest revisions checked. |
| Strict fresh paper compilation | PASS | Empty paper outputs; pinned dependency artifacts reused. |
| Source options and source lint | PASS | Unchanged pinned upstream scripts. |
| runLinter | PASS | Rebuilt objects; no workspace scan was requested. |
| Module system | PASS | All paper modules. |
| Transitive axioms and metadata stamp | PASS | Actual compiled audit; metadata generated by upstream code. |
| Per-module kernel hygiene | PASS | Every paper module; new axioms forbidden. |
| Exact main export | PASS | Real proof body and complete exported dependency closure. |
| Lean kernel replay | PASS | `leanchecker --from-export`. |
| Independent replay | PASS | `nanoda_bin`; unpermitted axioms are hard errors. |
| Expanded main type and joint witness | PASS | Actual definitions and full quantified target checked. |
| Declaration mapping | PASS | All 62 explicitly mapped declaration names resolve. |
| Baseline preservation | PASS | Original hashes and normalized 61 theorem bodies unchanged. |
| Exact finite regressions | PASS | Formula/index checks, including actual cancellation. |
| Local pre-commit | PASS | `--audit-package --fast`; proof checks were run separately above. |
| Local doctor and review-diff hygiene | PASS | Annual package scope and required files. |
| Metadata schema | PASS | This is not the source-licence intake decision. |
| Strict source intake | FAIL | Original private manuscript; the revised release has not been resubmitted for intake. |
| Native `lake build` / default full pre-commit invocation | NOT RUN | Direct pinned Lean rebuild and checker commands were used to avoid redundant dependency builds. |
| Remote CI, new server CLA check, maintainer review | NOT RUN | This task remained local. |

The first development mapping audit caught one missing namespace in a Markdown
entry; the entry was corrected and all mapped names then passed. Earlier lint
and documentation failures were corrected before this final frozen-source run.
Those preliminary runs are not represented as successful final validations.
