# GLN-P3 frozen Lean source and verification

Chunqing Liu and Chuyu Liu. Apache-2.0.

Companion to *Local Indistinguishability and Unbounded Global Stability Gaps*. Exactly 84 frozen original Lean source files (83 ordinary build modules and one independent audit module); 116 ordered audited roots. All source bytes match the accepted source manifest. The complete dependency closure for the Intrinsic final audit is included; unrelated later ArithmeticBridge or ArithmeticCost work is not included.

Native Lean 4.37.0 accepted the project. Six independent routes accepted the same complete positive proof export: 179,216,904 bytes, SHA-256 3e9837608f49f73c2c3042a08cc53ce79cc77247489bd5c49f587fcca8079ca4. Four direct strict negative rejections (leanchecker, leanchecker-paranoid, Con-Leche, Con-Ron) and two exact semantic negative-rejection supplements (Lean4Lean and NaNoDa) were accepted. Original diagnostic HOLDs, resource-related export retry and negative-control history remain preserved in the verification ledger. Actual final rollup receipt SHA-256: 2487dea03df061a3fcc33e83f656da6d0a332c95605fd4ec240bc252b8859b38. The public English acceptance summary, exact source manifest, full root inventory, and paper-root bindings provide the scope of verification without private machine details.

The pinned standalone Lake wrapper is a reproduction convenience and has not been rebuilt during packaging. From the extracted `lean/` directory use the pinned Lean/Mathlib environment and run `lake build GLNLeanFirst.Next.Intrinsic.Final.Audit`. No serialized proof, cache, credentials, private manuscript, or external repository source is included. Not all written ancillary consequences are individually enumerated audited roots; the paper-root binding records their scope.

The English paper and TeX source are CC BY 4.0. Lean files are Apache-2.0. Upstream Lean and Mathlib dependencies are retrieved separately at their pinned revisions under their existing licenses.

## Release SHA-256

- Lean source archive: aff6059edd0cc6a7051285740de97c04ebec3cf0aacd16e894d4ca8e38395c54
- English PDF: 8073228d4108e5cd10b7220de71e52d1278cdcb891ce7d7bbddc63dee6bf1021
- English TeX archive: be5b98a0a8c7ac28454bdd692806e1a6f1f07806834d177629ad0d7fd15ed125
- Acceptance summary: 8d60accfd4c4735b93e671afa6d1bbf5a59cb3c6bc478deb733682c6d55963ea
