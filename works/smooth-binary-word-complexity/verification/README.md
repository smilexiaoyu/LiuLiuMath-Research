# Smooth binary words: exact frozen Lean sources

Chunqing Liu and Chuyu Liu. Lean 4.37.0. Apache-2.0.

The original native build accepted all 237 files (236 build modules, one audit module), with 3,416 ordered audited roots. The original proof guard permits only propext, Classical.choice and Quot.sound. The unconditional full smooth-language complexity theorem is SmoothBinary.smooth_binary_complexity in EnergyClosure.lean. The exact main source and native audit receipts are recorded in evidence/NATIVE-VERIFICATION-EN.json; source SHA-256 and every ordered audited root are preserved.

The independent 16-layer stopping certificate and complete 27-layer signed-energy certificate, including the full potential grid, are included as original source bytes. The first written proof uses the external Cassaigne–Henry frequency bound; the second establishes the unconditional main exponent independently. The separately stated Rao improvement is conditional on the paper's reported input.

For reproducibility, the archive provides a standalone Lake wrapper with Lean 4.37.0 and Mathlib revision b19a33db3379b26e9dd8e640ee93c4f0548fca0a. From the extracted lean/ directory run lake build SmoothBinary.ProofGuard SmoothBinary.Audit. The standalone packaging wrapper has not been separately rebuilt. Dependencies are fetched separately under their existing licenses.

Paper and English TeX: CC BY 4.0. Original Lean source: Apache-2.0.

Exact Lean source ZIP SHA-256: b44cd9bf5f19522d2c1a6c6ef04aacfb2669da38eb1012bddf4f55954b1ed45a.

[Native verification evidence](NATIVE-VERIFICATION-EN.json) · [Historical auxiliary verification](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/c7cd64d39ec54f2098ed0f020a1cb860846dec44/works/smooth-binary-word-complexity/verification/README.md).

[Download complete verified source ZIP](https://media.githubusercontent.com/media/smilexiaoyu/LiuLiuMath-Research/main/works/smooth-binary-word-complexity/verification/lean-source.zip) (35,464,790 bytes; SHA-256 b44cd9bf5f19522d2c1a6c6ef04aacfb2669da38eb1012bddf4f55954b1ed45a). The repository stores this exact artifact through Git LFS.
