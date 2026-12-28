# Complete source-adapter replays (2026-12-28)

Paper: [2612.09483v1](https://hexagonmath.org/2612.09483v1). Authors: Chunqing Liu and Chuyu Liu.

The published mathematical native Lean 4.34.1 release 068 is unchanged. It contains 3,197 accepted mathematical project modules and three verified shared upstream modules, 1,509 audited roots, and the standard axioms Classical.choice, Quot.sound and propext. The 27 historical compiler warnings in the accepted graph remain recorded. [Original source distribution and scope](https://github.com/smilexiaoyu/LiuLiuMath-Research/blob/e655af8fe0ccf11937a7ac2d96134787861f5f76/works/synthetic-arithmetic-cohomology-finite-seam-graphs-riemann-roch/verification/README.md).

## Digest-fixed checks

The positive input (3,058,918,044 bytes) has SHA-256 `3a2cf4306bc8e7b74c3adfd6c9b62bd7c408e10d5d3d1c96f88240bb6199f126`: 249,099 declarations and 1,509 roots. Both implementations start with an empty checking environment and use the same input. The negative input has the same size and SHA-256 `f6e1a7dc2089f5c9249cecaa4797ee798f218c3f08752f51509a6938c95e1742`; exactly one theorem value is corrupted, `SACRR.Final.page111_realization`. Both implementations reject that declaration with a type mismatch, not a parser or resource failure.

| Source-adapter and input | Result | Inner checker / outer process exit | Seconds | Peak RSS MiB |
|---|---|---:|---:|---:|
| KernelPositive | Accepted full input | 0 / 0 | 902.139 | 4026 |
| KernelNegative | Rejected intended corrupt theorem | 1 / 0 | 889.028 | 4027 |
| L4LPositive | Accepted full input | 0 / 0 | 2859.225 | 3655 |
| L4LNegative | Rejected intended corrupt theorem | 1 / 0 | 2862.843 | 3656 |

The default Lean kernel export adapter is based on LeanChecker revision `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`; the independent Lean4Lean implementation is based on `0048ed71e784ecb5344de3c056cc415e8564f016` (compare=false, checkQuot=true, 240,311 replay additions). Both confirm the complete mixed-root coverage. This is not credit for a standalone executable run.

### Frozen evidence fingerprints

| Source-adapter case | Native receipt SHA-256 | Raw log SHA-256 | Validated result SHA-256 |
|---|---|---|---|
| KernelPositive | `fd20060d0f27f26b09c8b42b4753da1590a5a3684969bec82b80b300d65f8aa0` | `08c9b6508ba99f0b1a7b99f7c85b88963dd572b2d05f4cae6b67ad79fcbfb897` | `007a8fd6c62b0d73347dbca7470beaaec7ee7f31be87cf2bdfcd41aeb8fab710` |
| KernelNegative | `63a4f1abfe75500cf86f8e2406c19f81533a7d89b9266179b9db52954a74691c` | `aad33380488da0e6f6b9eb5520b371edfa601af56945d2b03e96ec73198c0db1` | `9517cf7fb066b3c772df6b849d15b858c625667c55634811bf8258e958214e02` |
| L4LPositive | `e9c3374d2a55b163d61817fef345de4dcb91f715a70ef085e73e4535f8dd86db` | `c3499015c2dad3a3cdd5cd2de605d09641e6384a31fd28a7ae868ac1f89c5cea` | `7cbbfbc43a6d5cb58eb2dfdbc291dc45583f0f117e4bf514417514d5e76ff81c` |
| L4LNegative | `24dc5063c52b776a80b0888d6b09df6e4add5dd5033f866b48011e55921095d5` | `c06a28fd215dea29bdd62c89ef459a528d4fb26d24782c7de3aecf507309088a` | `9a25de97c7e8717a087243f0e6a07e6e075bbca1c03c3c802aefaed80157a67c` |

The complete native mathematical receipt set retains frozen SHA-256 `c5b10e1b2529aab8feede2a4768331ab6b1fab1ac728ffe53f4c8e6904d9649f`. The author-side safe-pause record is frozen at SHA-256 `f3681355e5ec2d959f0442511a42e7a96cb8fede6b318906a08c2aeaf36d39ec`. These hashes identify the author's retained evidence; they do not mean the raw runtime logs or the full multi-gigabyte export are posted here.

## Scope and pause

Ordinary native Lean formalization is complete for the paper's actual finite-seam scope. Two complete proof source-adapter pairs are validated. The six separately named executable acceptance runs (leanchecker, leanchecker-paranoid, lean4lean, nanoda_bin, con-leche, con-ron) have not been completed. Additional checking is safely paused, and no third route was started. This is not a claim of full six-checker acceptance or independent peer review.

The public source-only archive remains immutable, SHA-256 `104c01ef77937f4abec64d26b62751e8cc97cb6f5cf0451a99376e70449d9a74`; its 29 object-path-only relocations have not been freshly recompiled. The unchanged Hexagon version 1 is the paper-only deposit.
