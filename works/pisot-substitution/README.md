# Pure discrete spectrum for irreducible Pisot substitutions

**Chunqing Liu, Chuyu Liu**

For irreducible Pisot substitutions over any finite nonempty alphabet, the
two-sided subshift has pure discrete spectrum. The real suspension using any
positive left Perron tile-length vector at the Pisot eigenvalue also has pure
discrete spectrum. The scope includes non-unimodular cases.

**Scope.** This is the stationary one-dimensional substitution result. It does
not state an unrestricted S-adic theorem or a theorem about physically
higher-dimensional tile translations.

- [Hexagon preprint (v1)](https://hexagonmath.org/2612.04443v1)
- [English manuscript](https://github.com/smilexiaoyu/pisot-substitution-paper/blob/df590834239dcfa8c9e170946674a1c7f51c48e6/main.pdf) (source commit df59083).
- [PaperLib Lean source](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/PaperLib/Dynamics/SymbolicDynamics/PisotSubstitution/PureDiscreteSpectrum.lean#L350-L450) (ingestion commit c563da3).
- [Upstream verification and incorporation record](https://github.com/google-deepmind/formal-papers/commit/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e).
- [PaperLib build and contribution instructions](https://github.com/google-deepmind/formal-papers/blob/c563da3cfb34c6d5f92a43ef54308b0029b3ff4e/README.md).

The main declarations are `PaperLib.SymbolicDynamics.Substitution.pisotSubstitutionConjecture`
and `PaperLib.SymbolicDynamics.Substitution.pisotSubstitution_shift_and_suspension`.
PaperLib's integration is not a claim of journal peer review. Cite the
manuscript for the mathematics and the fixed PaperLib commit for the proof object.
