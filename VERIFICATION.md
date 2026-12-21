# Verification record

Checks ran on Windows with Lean 4.36.0 on 21 December 2026 UTC. The logs retain the commands, output, exit statuses, times and measured peak job memory for the recorded Lean runs. All times in the logs are UTC. The verified unit is this directory as an independent Lake project. No external submission was made.

## Results

| Check | Outcome | Evidence |
|---|---|---|
| `lake --wfail build` | Passed. Lake reported 7,116 jobs including cached dependencies. | [Build](audit/build.log) |
| `lake --wfail lean ImportCheck.lean` | Passed. The only import is `ArithmeticTensorCore`. | [In-project run](audit/import.log) |
| Separate downstream Lake project | Passed with identical output. The project used a path dependency on this checkout and the same nine resolved Git packages. | [Consumer configuration, source hash and output](audit/external.log) |
| `lake --wfail lean AxiomAudit.lean` | Passed for 79 library declarations and both Solution results, including private dependencies defined in the library. | [Library and Solution](audit/proofs.log) |
| `lake --wfail lean ChallengeAudit.lean` | Passed for 12 private lemmas and two public theorems. | [Challenge](audit/statements.log) |
| Declaration coverage | Matched all 113 explicitly named source declarations to individual `#print axioms` reports, including 18 test declarations. Checked all 14 Challenge line references. | [Coverage](audit/coverage.log) |
| Lean export | Successfully exported the dependency closures of the two named theorems from each module. | [Challenge](audit/export-challenge.log) and [Solution](audit/export-solution.log) |
| Comparator | Both targets passed locally. NanoDa and the default Lean kernel accepted the solution. The internal sandbox was disabled. | [Full output with warning](audit/comparator.log) |
| Direct module replay | Unsuccessful. The targeted run reached the 4,608 MiB limit while loading a Mathlib object. | [Original diagnostic](audit/checker.log) |
| Standalone proof replay | The default kernel accepted the explicit Solution export. Peak committed memory was 775.75 MiB. | [Targeted replay](audit/checker-export.log) |
| con-ron | Accepted 59,431 declarations in verified mode. Its message about the modeled Lean.Syntax block is included. | [Independent kernel](audit/con-ron.log) |
| Submission metadata | Parsed the v0.4 file, verified the human author and maintainer and classification codes, matched dependency pins and checked file limits, imports and source tokens. | [Metadata](audit/metadata.log), [LFS checks](audit/dependencies.log) and [standards](audit/standards.csv) |

The axiom reports use only `propext`, `Classical.choice` and `Quot.sound`. The count covers source declarations. Lean also generates auxiliaries such as recursors. The kernel export covers transitive dependencies of the two public Comparator targets, including automatically generated declarations used by the proofs. The kernel count is therefore much larger than the number of project declarations.

## Replay method and limits

The recorded checks were run sequentially. The Lean thread count was one. Each check ran under a Windows job memory limit of 4,608 MiB, except for the two exports, which used 6,144 MiB each with a free-memory guard. These are peak committed-memory limits for the job, not estimates of the memory needed by a fresh build.

The direct replay of the module attempted to load the wider Mathlib environment. After the capped failure, the successful checks used the explicit exported proof closure. The failing path and the successful path are recorded separately. No successful direct replay of the entire module is claimed.

The Challenge and Solution have different implementations and the same theorem names. To reproduce the local comparison, first build the project. The two export logs give the full `lake env leanexport` invocations with Lean 4.36's primitive targets, the permitted axioms and the names from [comparator.json](comparator.json). Redirect their standard output separately to `.work/Challenge.ndjson` and `.work/Solution.ndjson`. The logs record file lengths and SHA-256 digests. Both digests were verified before each comparison or replay. The raw exports are local build products and are excluded from the source package.

On this Windows host the installed Lake command required an executable named `which`. A local path resolver looked up the requested names in PATH and returned the absolute Windows executable paths recorded in the log. The actual comparison and kernel executables were unchanged. The following commands identify the three recorded checks on the exported files.

```sh
lake comparator --inadvisably-no-sandbox --challenge-from-export .work/Challenge.ndjson --solution-from-export .work/Solution.ndjson
leanchecker --from-export .work/Solution.ndjson
con-ron .work/Solution.ndjson
```

**Trust boundary.** Windows lacked the Linux bubblewrap environment. The local Comparator warning is material. For independent sandboxed verification use the normal `lake comparator` on a supported Linux machine. The local results do not establish Palomar intake, a protected rebuild, Verso rendering or editorial acceptance.

The compared Solution imports `ArithmeticTensorCore.Transfer`, whose project dependencies are Adelic, Local and Cut. The Challenge imports only Mathlib. Later work on the size formula and on consumer tests did not change either target or its dependencies. The complete library, including Prices, Frequency and Size, was checked by the strict build and declaration audit.

## Packaging

The [policy snapshot](https://github.com/PalomarRegistry/PalomarPolicy/blob/e82841006f41e7f9d7504869134b7989e3a73d07/CONTRIBUTING.md) was checked against the closing response. The [minimum Lean version](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/toolchains.json) was v4.35.0-rc2. The pinned v4.36.0 matches Mathlib. It is above the minimum and outside the [guaranteed Verso repair window](https://github.com/PalomarRegistry/PalomarSubmission/blob/main/verso-toolchains.json) recorded at the time. Rendering is therefore best effort. The [v0.4 schema](https://github.com/mathlib-initiative/formalization.yaml/blob/main/schema/v0.4.schema.json) and Palomar classification tables were used for the local checks.

Haozun Huang supplied the final author, maintainer and ORCID information. The attributed release retains the original proof files and logs. The refreshed metadata check also verifies the citation and the manually dispatched preflight configuration.

[SHA256SUMS](SHA256SUMS) covers the submitted-source candidate, documentation and logs, excluding the checksum file itself. To verify a clean extraction, run `sha256sum -c SHA256SUMS` in the package root. The downloadable package omits the build cache, private working files, downloaded papers and temporary consumer project. Its checksums correspond to the recorded bytes before any future edits to the metadata.
