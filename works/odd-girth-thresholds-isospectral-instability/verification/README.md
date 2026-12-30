# GLN-P1 frozen Lean verification source

Chunqing Liu and Chuyu Liu. Apache-2.0.

Companion source for *Odd-Girth Thresholds and Isospectral Instability in Finite Spectral Recovery*. This archive contains all 94 exact frozen Lean files (93 mathematical modules and the Audit module), and the 156 named audit roots. The declared project boundary is the first finite recovery experiment only; later GLN-P2/Next work is not included.

Native Lean 4.37.0 and the project axiom audit accepted the frozen first-stage proof. Six independent routes accepted the same complete positive export (191,825,628 bytes, SHA-256 db1e0cec5ac736fbc3b4b0436963515899e9135738fa5916d419d5f24fa89eee). Con-Leche and Con-Ron passed direct strict positive/negative checking; the other four routes are accepted with exact diagnostic or semantic negative-rejection supplements, not four ordinary negative exit-1 results. Original failures and restricted retry history remain preserved. The actual rollup receipt is 763c8e8939f69738d43b376ad82e258abad5b319516c347f785128cafaa88632 and result is 83873bb9d090441ba09dc94b630676c4e424754751facfd0c1f21e1cd5cc5ef8. The public evidence summary records literal exit codes and receipt digests without private machine paths or credentials. Statement-level manuscript correspondence is a separate mathematical review; in particular the paper's noisy nonlinear minimax supplement is a written argument, not a separately audited Lean theorem.

The file manifest lists original exact source SHA-256 and all 156 roots. The Lean toolchain and Mathlib dependency pins are supplied for reproducibility. A standalone Lake project wrapper was prepared for release; it was not separately compiled when packaging. Use the pinned environment, then build and audit the original source (e.g. lake build GLNLeanFirst.Audit). No cached objects, private proof exports, external GLN project files, private transcripts or Chinese materials are released here.

The finite observation problem is inspired by the separate constantterm/gln and OpenAI mathematical research repositories, cited in the paper. No source from either external project is included. External dependency source is acquired separately under its own license. The paper PDF and TeX are CC BY 4.0.

## Release artifact SHA-256

- Complete public Lean source ZIP: f0b5b519ad9869a30e5727cd7c35b606a79cb0fcdaf855da4b1f5ddf180d0364
- Sanitized validation summary within archive: 3eb8aef6cf4190231a6568e5ed73640a61cc1113f3cb134e2e04435208e0c99b
- Author English PDF: 375192ed33b6b0eb70a43f940cca0c79aeb5c99594106955b6e90e245dd33df2
- Author English TeX ZIP: 40648f0cdd5e86008ba491d9af63dee6f0dab301442ea0a7861ebab4c75ce868

## Standalone archive layout

After extracting the public source archive, change into its lean/ directory. The supplied exact-version Lake wrapper exposes the audit target GLNLeanFirst.Audit (for example, lake build GLNLeanFirst.Audit in that directory). This separately packaged wrapper was not rebuilt here; original native and six-route acceptance is bound to the frozen source and original production environment.
