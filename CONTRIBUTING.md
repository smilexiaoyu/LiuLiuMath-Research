# Maintaining the public catalog

The catalog is a public index. Prepare unapproved material in a separate private
workspace, not in branches, pull requests or draft releases of this repository.

## Add or update an entry

1. Confirm publication approval, author order and permission for any files to
   be added. Use only the authors' approved English names in every language
   edition and in public metadata. Prefer links to existing public proofs and
   manuscripts.
2. State exactly what was proved and what is outside the claim. Keep
   machine verification, upstream inclusion and peer review distinct.
3. Point evidence links at full commit SHAs (or, in the work page, an
   immutable published version). Test access without a signed-in session.
   Do not replace historical proofs or rearrange existing repositories.
4. Edit `catalog.yaml` and `works/<id>/README.md`, then run
   `python3 scripts/catalog.py --write`. Run `python3 scripts/catalog.py` to verify
   both index pages. The catalog is YAML 1.2 written in JSON-compatible syntax
   so a standard Python installation suffices.
5. Record substantive revisions in `HISTORY.md` and tag catalog releases
   separately from the individual results.

Only state that a proof is independently checked, peer reviewed, or accepted
upstream when the specific evidence supports that status. A link in an index
or a pending PR is not itself upstream acceptance.

## What belongs here

Use an independent toolchain and lockfile if a future work needs source hosted
here. This repository does not impose one Lean environment on linked projects.
Do not add manuscripts that are not approved for release, compiled objects,
dependency caches, routine build logs or working notes. The root license
applies to the catalog content and scripts only. Verification sources retain
their original licenses and notices, including third-party notices.
