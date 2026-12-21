# Publishing ArithmeticTensorCore 0.1.0

Haozun Huang · [ORCID 0009-0001-3656-0400](https://orcid.org/0009-0001-3656-0400)

## 1. Publish the reviewed commit

Use the independent v0.1.0 checkout on `main`. Create an empty public GitHub repository named `u5n/ArithmeticTensorCore` if necessary. Enable Actions. The local remote is already configured. Run in PowerShell.

```powershell
git status --short
git remote get-url origin
$sha = git rev-parse --verify 'refs/tags/v0.1.0^{commit}'
if ($sha -notmatch '^[0-9a-f]{40}$' -or (git rev-parse HEAD) -ne $sha) { throw 'Wrong version' }
git push -u origin main refs/tags/v0.1.0
if ((git ls-remote origin refs/heads/main).Split()[0] -ne $sha) { throw 'Check remote' }
$sha
```

Stop before pushing if the tree is dirty or the remote is wrong. Save the printed 40-character **source commit**. The tag, ZIP digest and workflow revision cannot substitute for it.

## 2. Run the mechanical preflight

In GitHub Actions choose **Palomar mechanical preflight → Run workflow → main**. Confirm the responsible-author or maintainer declaration in the workflow applies to you before dispatch. The job uses the [full pinned workflow](.github/workflows/palomar-preflight.yml) with read-only permissions. Check its source SHA and download the mechanical report. Proceed on a pass. For a failure, follow the [official preflight guidance](https://submit.palomar-registry.org/llms.txt), including its hosted-runner resource exception. This check does not submit the project.

## 3. Submit and review

Open [Palomar intake](https://submit.palomar-registry.org/) and start a public submission. Enter `u5n/ArithmeticTensorCore`, the saved SHA, and `comparator.json`. Use the repository root and default `formalization.yaml`. Leave the existing ID empty for the first version. Select your actual authorization relationship. Review the abstract and both ATG statements. Complete GitHub authorization yourself and submit once. Keep the private status link and access token secret.

After verification and review, inspect the results and choose registration if appropriate. Record the assigned ID for future versions. The [submission policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md) governs the process.
