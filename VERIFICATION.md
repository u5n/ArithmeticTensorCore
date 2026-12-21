# Verification record for 0.2.0

Local runs used Lean 4.36.0 on Windows. The logs give UTC times, commands, results and job memory peaks. The two exported units have different roots. Their dependency counts overlap.

## Scope

| Unit | Roots selected | Checks |
|---|---|---|
| Specification and implementation | Five ATG names in [Comparator configuration](comparator.json). These include both 0.1.0 results and the new filtered cut, orbit and Tate results. | [Challenge export](audit/export-challenge.log), [Solution export](audit/export-solution.log), [Comparator](audit/comparator.log), [Lean replay](audit/checker-export.log) and [con-ron](audit/con-ron.log) |
| Public library | All 127 explicitly named public declarations of the ten modules. The selection includes all 51 additions and the symmetric-power analysis. | [Root list and export](audit/export-library.log), [NanoDa](audit/nanoda-library.log), [Lean](audit/checker-library.log) and [con-ron](audit/con-ron-library.log) |

Comparator accepted the five statements, including both kernel invocations. The separate library check replays proofs without comparing statements. con-ron reported 59,519 declarations for Solution and 60,337 for the library in verified mode. Its logs describe the in-process model of the Lean.Syntax block. The direct NanoDa library run uses one worker and rejects unpermitted axioms. The configuration appears verbatim in its log.

**Trust boundary.** Comparator ran on Windows with its internal sandbox disabled. Its warning is retained. Use the default `lake comparator` in a supported Linux environment with bubblewrap for an isolated run. There is no claim of a protected rebuild, hosted preflight, registration or editorial review.

## Source and consumer checks

| Check | Result | Evidence |
|---|---|---|
| `lake --wfail build` | 7,128 jobs including cached dependencies | [Build](audit/build.log) |
| `lake --wfail lean ImportCheck.lean` | The sole import is `ArithmeticTensorCore` | [Tests](audit/import.log) |
| Independent downstream project | Path dependency on this library and the same nine pinned Git packages. Consumer SHA-256 and output agree with the in-tree run. | [Configuration and output](audit/external.log) |
| `lake --wfail lean AxiomAudit.lean` | 130 explicit library declarations, including three private helpers, and five Solution theorems | [Axiom output](audit/proofs.log) |
| `lake --wfail lean ChallengeAudit.lean` | 13 private lemmas and five public theorems | [Challenge](audit/statements.log) |
| `lake --wfail lean TargetTests.lean` | Direct tests of each new ATG theorem. A second pass substitutes only `import Challenge` for `import Solution`. | [Solution](audit/targets-solution.log) and [Challenge](audit/targets-challenge.log) |
| Consistency | All 253 named source declarations paired with their individual axiom reports. The total includes 82 import-test declarations and 18 direct-test declarations counted once. | [Coverage report](audit/coverage.log) and [export records](audit/headers.log) |
| Submission inputs | v0.4 schema, named author and maintainer, ORCID, classifications, dependency pins, source-token scan and basic file limits | [Metadata](audit/metadata.log), [dependency checks](audit/dependencies.log) and [standards](audit/standards.csv) |

Only `propext`, `Classical.choice` and `Quot.sound` occur in the reports. The count of source declarations excludes Lean-generated auxiliaries. Kernel replay includes their reachable dependencies. Run `node audit/check.cjs` at the project root to cross-check the recorded logs, tests and line anchors. Node is optional for this check. All mathematical proofs and examples run in Lean.

## Reproduction

1. Use the pinned manifest and toolchain. Follow the [build sequence](README.md). To check a second consumer, use the minimal Lake file in [external.log](audit/external.log), adjusting the relative paths. Copy the toolchain and the unchanged import test into that project.
2. Build Challenge and Solution as separate modules. They declare identical names. The export logs contain the complete target lists. Create `.work` and redirect each export's standard output to the corresponding `.ndjson` file below. For the direct library export, set the project search path with `lake env` or prefix the recorded invocation with `lake env`. Keep diagnostics separate from the JSON data.
3. The Windows runs checked the file digests before every replay. A local `which` helper resolved executable names on PATH. The original checker executables were resolved from the local Lean toolchain directory. The recorded commands for trusted local files were

```sh
lake comparator --inadvisably-no-sandbox --challenge-from-export .work/Challenge.ndjson --solution-from-export .work/Solution.ndjson
leanchecker --from-export .work/Solution.ndjson
con-ron .work/Solution.ndjson
leanchecker --from-export .work/Library.ndjson
con-ron .work/Library.ndjson
nanoda_bin .work/library-nanoda.json
```

Use the JSON object in [the NanoDa log](audit/nanoda-library.log) as the configuration file for the last command. [The optional header reader](audit/exports.cjs) streams the three exports, checks the recorded digests and looks up individual declaration headers. Run `node audit/exports.cjs` on the recorded bytes. A regenerated export may have a different byte digest, so retain corresponding receipts for a new run. Raw exports are local build products.

### Resource controls

Heavy jobs ran sequentially with `LEAN_NUM_THREADS=1` and `LAKE_JOBS=1`. Each Windows job had a hard committed-memory cap of 4,608 MiB, increased to 6,144 MiB for one export at a time. The watcher also monitored available physical memory and commit headroom. Lake uses its own configuration for its NanoDa subprocess. The [earlier failure](audit/checker.log) is a historical 0.1.0 module-loading diagnostic at a memory limit. That path was not retried for this release. The successful replays above use explicit exports. A clean build elsewhere may have different resource requirements.

## Paper

The [13-page draft](paper/main.pdf) was written after the independent library checks. Compile [main.tex](paper/main.tex) twice with pdfLaTeX. The recorded rendering used TeX Live 2026, `-no-shell-escape` and `SOURCE_DATE_EPOCH=1797894056`. The final log had no missing characters, box diagnostics or unresolved references. All 13 pages were rasterized for visual inspection. The [source concordance](ANCHORS.md) maps the mathematical claims to Lean and to the original manuscripts. The discussion of limitations applies to the paper and to the code.

## Packaging

The [policy snapshot](https://github.com/PalomarRegistry/PalomarPolicy/blob/e82841006f41e7f9d7504869134b7989e3a73d07/CONTRIBUTING.md) was checked against the closing response. The [minimum Lean version](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) was v4.35.0-rc2. The pinned v4.36.0 matches Mathlib. It is above the minimum and outside the [guaranteed Verso repair window](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json) recorded at the time. Rendering is therefore best effort. The [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json) and Palomar classification tables were used for the local checks.

The [compatibility check](audit/compatibility.log) compares the seven source files byte for byte and the two original theorem signatures in both proof files against the 0.1.0 commit. The attributed 0.1.0 tree is a separate checkout. The [release instructions](RELEASE_V010_STEPS.md) refer to its own SHA and tag. Version 0.2.0 has a separate branch and metadata. Neither version has been pushed or submitted here.

[SHA256SUMS](SHA256SUMS) covers the submitted-source candidate, documentation and logs, excluding the checksum file itself. To verify a clean extraction, run `sha256sum -c SHA256SUMS` in the package root. The downloadable package omits the build cache, private working files, downloaded papers and temporary consumer project. Its checksums correspond to the recorded bytes before any future edits to the metadata.
