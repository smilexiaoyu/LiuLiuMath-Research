# The classical four-letter Rauzy tile is a closed 3-ball
**Chunqing Liu and Chuyu Liu**

[Hexagon preprint 2612.04493v1](https://hexagonmath.org/2612.04493v1)

For the substitution **1 → 12, 2 → 13, 3 → 14, 4 → 1**, the central Rauzy tile
is homeomorphic to the closed unit ball in three dimensions. This statement
concerns the classical Tetranacci substitution, not arbitrary four-letter
substitutions.

- [Lean 4.33.1 source and reproduction instructions](verification/README.md).
- [Main theorem](verification/RauzyN4/OriginalClosedThreeBallCertified.lean):
  `RauzyN4.OriginalClosedThreeBallCertified.originalTile_closedThreeBall`.
- [Source and tooling checksums](verification/RELEASE_SHA256SUMS).
- [Apache-2.0 license](verification/LICENSE) and [notices](verification/NOTICE).

This is a source-only release. To verify it, run the documented replay script
in the `verification` directory. It uses a pinned toolchain and a separate
build directory; routine build outputs are not part of the release.

See also the [complete closed-ball classification for classical n-bonacci central Rauzy tiles](../classical-n-bonacci-rauzy-ball-classification/README.md). This stand-alone result retains its own scope and toolchain.
