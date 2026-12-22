# Breaking the 10,000 Barrier: Infinite Additive-Square-Free Words on Four Integers of Diameter 9,946

**Chunqing Liu and Chuyu Liu**

An explicit infinite additive-square-free word uses all four integers `{1, 137, 9912, 9947}` and has alphabet diameter 9,946. This is an upper bound, not a proof of optimality.

Fixed research-preprint deposit: [GitHub Release `four-integer-diameter-9946-v1`](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/tag/four-integer-diameter-9946-v1).
The version tag identifies the deposit; compare downloads with the checksums in this signed record.

## Paper

[Manuscript PDF](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Manuscript.pdf) · [pdfLaTeX source](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-LaTeX-Source.zip). Both are licensed [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Formalization

[Lean 4.36.0 source archive](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Lean436-Verified-Source.zip), [Apache-2.0](https://www.apache.org/licenses/LICENSE-2.0). The endpoint is `Four.D9946.Theorem.breaking10000`.
The formalization proves the main theorem for the same explicit word with a separate geometric proof. It uses only `propext`, `Classical.choice` and `Quot.sound`.

## Verification

[Runnable computational companion](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Reproducibility-Companion.zip), with reproduction instructions and the original included notices.
All four release artifacts and the checksum file were independently downloaded from the public release and matched the deposited bytes.

| File | SHA-256 |
| --- | --- |
| [D9946-Manuscript.pdf](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Manuscript.pdf) | `7612afb786caef0fca0bfa4104259cd55c068dc1600bcf7dc7851294f25b2c8a` |
| [D9946-LaTeX-Source.zip](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-LaTeX-Source.zip) | `52c40deaf2fbac112351b72f1b3654e55f410d715d79dbbf9c3fc85613ecd7f8` |
| [D9946-Reproducibility-Companion.zip](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Reproducibility-Companion.zip) | `64e5ff733769c12bc9a06c9c97e5dfae8eaf99df34f0f98e00c381605be483f9` |
| [D9946-Lean436-Verified-Source.zip](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/D9946-Lean436-Verified-Source.zip) | `5dbba39b279b7974f17745a2a3a94d310f839f6cdc55d6bd1ea7df5f65cabf72` |
| [SHA256SUMS](https://github.com/smilexiaoyu/LiuLiuMath-Research/releases/download/four-integer-diameter-9946-v1/SHA256SUMS) | `ca4e282d0de154d4b86c06fea5837c1412eb1d8eb2af74358fe147edb10ff5d9` |

Earlier related preprint: [Four Integers Suffice for an Infinite Additive-Square-Free Word](https://hexagonmath.org/2612.04047v1).
