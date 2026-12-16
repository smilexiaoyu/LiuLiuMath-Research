import RauzyN4.BingFixedCapSeparation
import RauzyN4.BingDiskReplacementThreeDomainControl
import DifferentialGeometry.Topology.Connected.SeparatingComponent
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

The same actual essential compression and point-separation data produce
a strict separating compression together with its actual closed discarded
old disk. Outside the surgery domain U, membership in the produced sphere
is exactly membership outside that discarded disk.

Both actual disk-pair branches also preserve every inner-to-outer free-loop
control whose two domains each contain or miss the whole surgery domain.
The discarded disk need not be small. The ambient nullity domain M is kept fixed and may differ from the
surface filling domain B. All such three-domain controls are preserved by
the same constructed compression, with no new choice depending on them.
Unconditional ambient nullity is also preserved for every saturated inner
A inside one fixed M, without any saturation condition on M.
Historical sources remain unchanged.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSeparatingCompressionThreeDomainControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

section Generic
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem sphere_of_two_disks {P Q : Set E}
    {p q : (Fin 3 → ℝ) → E} (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) P)
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hPQ : P ∩ Q = p '' stdSimplexBoundary 2)
    (hpq : q '' stdSimplexBoundary 2 = p '' stdSimplexBoundary 2) :
    IsPLSphere 2 (P ∪ Q) := by
  classical
  have hP : IsPLBall 2 P := ⟨p, hp⟩
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  obtain ⟨KP, hKPfin, hKPspace⟩ := hP.isPolyhedron.exists_simplicialComplex
  obtain ⟨KQ, hKQfin, hKQspace⟩ := hQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite KP.faces := hKPfin.to_subtype
  let _ : Finite KQ.faces := hKQfin.to_subtype
  have h₁ : p '' stdSimplexBoundary 2 = (boundaryComplex 2 KP).space := by
    simpa only [simplexBoundary_stdVertices_space] using
      (boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 1) KP
        (hKPspace.symm ▸ hp)).symm
  have h₂ : q '' stdSimplexBoundary 2 = (boundaryComplex 2 KQ).space := by
    simpa only [simplexBoundary_stdVertices_space] using
      (boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 1) KQ
        (hKQspace.symm ▸ hq)).symm
  have h := isPLSphere_union_of_isPLBall KP KQ (hKPspace.symm ▸ hP) (hKQspace.symm ▸ hQ)
    (by rw [hKPspace, hKQspace, hPQ, h₁]) (by rw [hKPspace, hKQspace, hPQ, ← hpq, h₂])
  rwa [hKPspace, hKQspace] at h


private theorem exists_strictly_smaller_retained_half
    {ι : Type} (indices : Finset ι) (pieces : ι → Set E)
    {S J U F P Q : Set E} (hP : IsPLBall 2 P) (hQ : IsPLBall 2 Q)
    (hcover : P ∪ Q = S) (hmeet : P ∩ Q = J)
    (hJL : J ⊆ S ∩ U) (hFU : F ⊆ U)
    (hpieces : ∀ i ∈ indices, IsPreconnected (pieces i))
    (houtside : S \ U = ⋃ i ∈ indices, pieces i)
    (hessential : ¬ (⟨Set.inclusion hJL, continuous_inclusion hJL⟩ :
      C(↥J, ↥(S ∩ U))).Nullhomotopic) :
    ∃ kept : Finset ι, kept ⊆ indices ∧ kept.card < indices.card ∧
      (P ∪ F) \ U = ⋃ i ∈ kept, pieces i ∧
      (∀ i ∈ indices, i ∈ kept ↔ pieces i ⊆ P ∪ F) ∧
      (∀ i ∈ indices, i ∉ kept → Disjoint (pieces i) (P ∪ F)) := by
  classical
  have hPS : P ⊆ S := subset_union_left.trans hcover.subset
  have hQS : Q ⊆ S := subset_union_right.trans hcover.subset
  have hJQ : J ⊆ Q := hmeet.symm.subset.trans inter_subset_right
  have hpieceOutside : ∀ i ∈ indices, pieces i ⊆ S \ U := by
    intro i hi x hx
    exact houtside.symm.subset (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
  have hpieceJ : ∀ i ∈ indices, Disjoint (pieces i) J := by
    intro i hi
    exact disjoint_left.mpr (fun x hx hxJ =>
      (hpieceOutside i hi hx).2 ((hJL hxJ).2))
  have hside : ∀ i ∈ indices, pieces i ⊆ P ∨ pieces i ⊆ Q := by
    intro i hi
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (hpieces i hi)
      P Q hP.isPolyhedron.isClosed hQ.isPolyhedron.isClosed
      (((hpieceOutside i hi).trans sdiff_subset).trans hcover.symm.subset)
    rw [hmeet, (hpieceJ i hi).inter_eq]
  let kept : Finset ι := indices.filter fun i => pieces i ⊆ P
  have hkept : ∀ i ∈ indices, i ∈ kept ↔ pieces i ⊆ P := by
    intro i hi
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hi, h⟩⟩
  have hsub : kept ⊆ indices := Finset.filter_subset _ _
  have hproper : ¬ indices ⊆ kept := by
    intro hall
    have hQU : Q ⊆ S ∩ U := by
      intro x hxQ
      refine ⟨hQS hxQ, ?_⟩
      by_contra hxU
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (houtside.subset ⟨hQS hxQ, hxU⟩)
      have hxP : x ∈ P := (hkept i hi).mp (hall hi) hxi
      exact hxU ((hJL (hmeet.subset ⟨hxP, hxQ⟩)).2)
    exact hessential (hQ.nullhomotopic_inclusion hJQ hQU)
  have hcard : kept.card < indices.card := Finset.card_lt_card ⟨hsub, hproper⟩
  have htrace : (P ∪ F) \ U = ⋃ i ∈ kept, pieces i := by
    apply Subset.antisymm
    · rintro x ⟨hxP | hxF, hxU⟩
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (houtside.subset ⟨hPS hxP, hxU⟩)
        have hiP : pieces i ⊆ P := (hside i hi).resolve_right (fun hiQ =>
          hxU ((hJL (hmeet.subset ⟨hxP, hiQ hxi⟩)).2))
        exact mem_iUnion₂.mpr ⟨i, (hkept i hi).mpr hiP, hxi⟩
      · exact False.elim (hxU (hFU hxF))
    · intro x hx
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
      exact ⟨Or.inl ((hkept i (hsub hi)).mp hi hxi), (hpieceOutside i (hsub hi) hxi).2⟩
  have hwhole : ∀ i ∈ indices, i ∈ kept ↔ pieces i ⊆ P ∪ F := by
    intro i hi
    constructor
    · intro hk
      exact ((hkept i hi).mp hk).trans subset_union_left
    · intro hT
      apply (hkept i hi).mpr
      intro x hx
      exact (hT hx).resolve_right (fun hxF => (hpieceOutside i hi hx).2 (hFU hxF))
  have hremoved : ∀ i ∈ indices, i ∉ kept → Disjoint (pieces i) (P ∪ F) := by
    intro i hi hnot
    have hiQ : pieces i ⊆ Q := (hside i hi).resolve_left
      (fun hiP => hnot ((hkept i hi).mpr hiP))
    apply disjoint_left.mpr
    rintro x hxi (hxP | hxF)
    · exact disjoint_left.mp (hpieceJ i hi) hxi (hmeet.subset ⟨hxP, hiQ hxi⟩)
    · exact (hpieceOutside i hi hxi).2 (hFU hxF)
  exact ⟨kept, hsub, hcard, htrace, hwhole, hremoved⟩


private theorem retained_half_iff_not_other
    {S U F P Q : Set E} (hcover : P ∪ Q = S)
    (hmeet : P ∩ Q ⊆ U) (hFU : F ⊆ U)
    {x : E} (hxS : x ∈ S) (hxU : x ∉ U) :
    x ∈ P ∪ F ↔ x ∉ Q := by
  constructor
  · rintro (hxP | hxF) hxQ
    · exact hxU (hmeet ⟨hxP, hxQ⟩)
    · exact hxU (hFU hxF)
  · intro hxQ
    exact Or.inl ((hcover.symm.subset hxS).resolve_right hxQ)

end Generic

private theorem exists_path_avoiding_sphere_of_not_separates
    {T : Set Space3} (hT : IsPLSphere 2 T) {a b : Space3}
    (ha : a ∈ Tᶜ) (hb : b ∈ Tᶜ) (hnot : ¬ Separates T {a} {b}) :
    ∃ beta : Path a b, Disjoint (range beta) T := by
  classical
  obtain ⟨K, hKfin, hKT⟩ := hT.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hKsphere : IsPLSphere 2 K.space := hKT.symm ▸ hT
  obtain ⟨u, hu, v, hv, hd, hcover, _hclcover, _hcl, _hfr0, _hfr1⟩ :=
    hKsphere.isCombinatorialManifold.exists_connectedComponentIn_pair_compl
      K (by simp) hKsphere.isConnected
  let A := connectedComponentIn K.spaceᶜ u
  let B := connectedComponentIn K.spaceᶜ v
  have hAo : IsOpen A := (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn
  have hBo : IsOpen B := (isPolyhedron_space K).isClosed.isOpen_compl.connectedComponentIn
  have hAc : IsConnected A := isConnected_connectedComponentIn_iff.mpr hu
  have hBc : IsConnected B := isConnected_connectedComponentIn_iff.mpr hv
  have hcover' : A ∪ B = Tᶜ := by simpa only [A, B, hKT] using hcover
  have hj : JoinedIn Tᶜ a b := by
    rcases hcover'.symm.subset ha with haA | haB
    · have hbA : b ∈ A := (hcover'.symm.subset hb).resolve_right (fun hbB =>
        hnot ⟨A, B, hAo, hBo, hd, hcover',
          singleton_subset_iff.mpr haA, singleton_subset_iff.mpr hbB⟩)
      exact ((hAo.isConnected_iff_isPathConnected.mp hAc).joinedIn a haA b hbA).mono
        (subset_union_left.trans hcover'.subset)
    · have hbB : b ∈ B := (hcover'.symm.subset hb).resolve_left (fun hbA =>
        hnot ⟨B, A, hBo, hAo, hd.symm, (union_comm B A).trans hcover',
          singleton_subset_iff.mpr haB, singleton_subset_iff.mpr hbA⟩)
      exact ((hBo.isConnected_iff_isPathConnected.mp hBc).joinedIn a haB b hbB).mono
        (subset_union_right.trans hcover'.subset)
  refine ⟨hj.somePath, disjoint_left.mpr ?_⟩
  rintro x ⟨t, rfl⟩ hxT
  exact hj.somePath_mem t hxT

/-- One actual essential compression produces a PL sphere with strictly
fewer complete outside pieces while retaining the separation of the
specified two U-exterior points. All path and cap data are constructed. -/
theorem exists_separating_compression_preserving_all_three_domain_loop_controls
    {ι : Type} (indices : Finset ι) (pieces : ι → Set Space3)
    {S J F U : Set Space3} (hS : IsPLSphere 2 S) (hJ : IsPLSphere 1 J)
    (hJL : J ⊆ S ∩ U)
    (hpieces : ∀ i ∈ indices, IsPreconnected (pieces i))
    (houtside : S \ U = ⋃ i ∈ indices, pieces i)
    {f : (Fin 3 → ℝ) → Space3} (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hfJ : f '' stdSimplexBoundary 2 = J) (hFS : F ∩ S = J) (hFU : F ⊆ U)
    (hessential : ¬ (⟨Set.inclusion hJL, continuous_inclusion hJL⟩ :
      C(↥J, ↥(S ∩ U))).Nullhomotopic)
    {a b : Space3} (hsep : Separates S {a} {b}) (haU : a ∉ U) (hbU : b ∉ U) :
    ∃ (T : Set Space3) (kept : Finset ι) (R : Set Space3),
      IsPLSphere 2 T ∧ T ⊆ S ∪ U ∧ kept ⊆ indices ∧ kept.card < indices.card ∧
      T \ U = ⋃ i ∈ kept, pieces i ∧
      (∀ i ∈ indices, i ∈ kept ↔ pieces i ⊆ T) ∧
      (∀ i ∈ indices, i ∉ kept → Disjoint (pieces i) T) ∧
      Separates T {a} {b} ∧ IsClosed R ∧
      (∀ x ∈ S \ U, x ∈ T ↔ x ∉ R) ∧
      (∀ (A M B : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B),
        (U ⊆ A ∨ Disjoint U A) → (U ⊆ B ∨ Disjoint U B) →
        (∀ gamma : C(loopCircle, ↥(S ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥M)).comp gamma).Nullhomotopic →
          ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥(S ∩ B))).comp gamma).Nullhomotopic) →
        ∀ gamma : C(loopCircle, ↥(T ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic →
          ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥(T ∩ B))).comp gamma).Nullhomotopic) ∧
      ∀ (A M : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M),
        (U ⊆ A ∨ Disjoint U A) →
        (∀ gamma : C(loopCircle, ↥(S ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥M)).comp gamma).Nullhomotopic) →
        ∀ gamma : C(loopCircle, ↥(T ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic := by
  classical
  obtain ⟨D, Q, d, q, hd, hq, hdJ, hqJ, hcover, hmeet⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hS hJ (hJL.trans inter_subset_left)
  have hD : IsPLBall 2 D := ⟨d, hd⟩
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  have hDS : D ⊆ S := subset_union_left.trans hcover.subset
  have hQS : Q ⊆ S := subset_union_right.trans hcover.subset
  have hJD : J ⊆ D := hmeet.symm.subset.trans inter_subset_left
  have hDF : D ∩ F = J := by
    apply Subset.antisymm
    · rintro x ⟨hxD, hxF⟩
      exact hFS.subset ⟨hxF, hDS hxD⟩
    · intro x hxJ
      exact ⟨hJD hxJ, (hFS.symm.subset hxJ).1⟩
  have hDFsphere : IsPLSphere 2 (D ∪ F) :=
    sphere_of_two_disks hd hf (hDF.trans hdJ.symm) (hfJ.trans hdJ.symm)
  by_cases hfirst : Separates (D ∪ F) {a} {b}
  · obtain ⟨kept, hsub, hcard, htrace, hwhole, hremoved⟩ :=
      exists_strictly_smaller_retained_half indices pieces hD hQ hcover hmeet
        hJL hFU hpieces houtside hessential
    refine ⟨D ∪ F, kept, Q, hDFsphere, union_subset_union hDS hFU,
      hsub, hcard, htrace, hwhole, hremoved, hfirst, hQ.isPolyhedron.isClosed,
      (fun x hx => retained_half_iff_not_other hcover
        (hmeet.subset.trans (hJL.trans inter_subset_right)) hFU hx.1 hx.2), ?_, ?_⟩
    · intro A M B hA hAM hAB hUA hUB hcontrol
      exact BingDiskReplacementThreeDomainControl.free_loop_control_survives_three_domain_saturated_disk_replacement
        hD.isPolyhedron hq hf hqJ hfJ hmeet hDF hA hAM hAB hFU hUA hUB
        (by cases hcover; exact hcontrol)
    · intro A M hA hAM hUA hnull
      exact BingDiskReplacementThreeDomainControl.ambient_loop_nullity_survives_saturated_disk_replacement
        (Q := Q) hD.isPolyhedron hf hfJ hDF hA hAM hFU hUA
        (by cases hcover; exact hnull)
  · have haDF : a ∈ (D ∪ F)ᶜ := by
      rintro (haD | haF)
      · exact hsep.left_subset_compl (mem_singleton a) (hDS haD)
      · exact haU (hFU haF)
    have hbDF : b ∈ (D ∪ F)ᶜ := by
      rintro (hbD | hbF)
      · exact hsep.right_subset_compl (mem_singleton b) (hDS hbD)
      · exact hbU (hFU hbF)
    obtain ⟨beta, hbeta⟩ :=
      exists_path_avoiding_sphere_of_not_separates hDFsphere haDF hbDF hfirst
    let cap : Set Space3 := Q \ J
    have hcap : IsPreconnected cap := by
      have hc : IsConnected (Q \ J) := by
        simpa only [hqJ] using hq.isConnected_sdiff_image_stdSimplexBoundary
      exact hc.isPreconnected
    have hcapS : cap ⊆ S := sdiff_subset.trans hQS
    have hpieceOutside : ∀ i ∈ indices, pieces i ⊆ S \ U := by
      intro i hi x hx
      exact houtside.symm.subset (mem_iUnion₂.mpr ⟨i, hi, hx⟩)
    have hCutL : S \ (cap ∪ ⋃ i ∈ indices, pieces i) ⊆ S ∩ U := by
      rintro x ⟨hxS, hxnot⟩
      refine ⟨hxS, ?_⟩
      by_contra hxU
      exact hxnot (Or.inr (houtside.subset ⟨hxS, hxU⟩))
    have hJcut : J ⊆ S \ (cap ∪ ⋃ i ∈ indices, pieces i) := by
      intro x hxJ
      refine ⟨(hJL hxJ).1, ?_⟩
      rintro (hxcap | hxpieces)
      · exact hxcap.2 hxJ
      · exact (houtside.symm.subset hxpieces).2 (hJL hxJ).2
    have hessentialCut : ¬ (⟨Set.inclusion hJcut, continuous_inclusion hJcut⟩ :
        C(↥J, ↥(S \ (cap ∪ ⋃ i ∈ indices, pieces i)))).Nullhomotopic := by
      intro hn
      apply hessential
      exact hn.comp_right
        (⟨Set.inclusion hCutL, continuous_inclusion hCutL⟩ :
          C(↥(S \ (cap ∪ ⋃ i ∈ indices, pieces i)), ↥(S ∩ U)))
    have hbetaCap : range beta ∩ S ⊆ cap := by
      rintro x ⟨hxBeta, hxS⟩
      have hxnot : x ∉ D ∪ F := disjoint_left.mp hbeta hxBeta
      refine ⟨(hcover.symm.subset hxS).resolve_left (fun hxD => hxnot (Or.inl hxD)), ?_⟩
      intro hxJ
      exact hxnot (Or.inl (hJD hxJ))
    have hbetaF : Disjoint (range beta) F := hbeta.mono_right subset_union_right
    obtain ⟨D', Q', d', q', kept, hd', hq', hdJ', _hqJ', hcover', hmeet',
        _hcapD', _hcapQ', hnew, _hnewOld, _hcapNew, hnewSub, hsub, hcard,
        hkept, hremoved, hnewPieces, hnewSep, _hnewBeta⟩ :=
      BingFixedCapSeparation.exists_separating_fixed_cap_compression_strictly_fewer_pieces
        indices pieces hS hcap hcapS
        (fun i hi => (hpieceOutside i hi).trans sdiff_subset) hpieces
        hJ hJcut hf hFS hfJ hessentialCut hsep beta hbetaCap hbetaF
    have htrace : (Q' ∪ F) \ U = ⋃ i ∈ kept, pieces i := by
      apply Subset.antisymm
      · rintro x ⟨hxT, hxU⟩
        have hxS : x ∈ S := (hnewSub hxT).resolve_right (fun hxF => hxU (hFU hxF))
        exact hnewPieces.subset ⟨hxT, houtside.subset ⟨hxS, hxU⟩⟩
      · intro x hx
        have hx' := hnewPieces.symm.subset hx
        exact ⟨hx'.1, (houtside.symm.subset hx'.2).2⟩
    have hwhole : ∀ i ∈ indices, i ∈ kept ↔ pieces i ⊆ Q' ∪ F := by
      intro i hi
      constructor
      · intro hk
        exact ((hkept i hi).mp hk).trans subset_union_left
      · intro hiT
        apply (hkept i hi).mpr
        intro x hx
        exact (hiT hx).resolve_right (fun hxF => (hpieceOutside i hi hx).2 (hFU hxF))
    have hD' : IsPLBall 2 D' := ⟨d', hd'⟩
    have hQ'S : Q' ⊆ S := subset_union_right.trans hcover'.subset
    have hQ'F : Q' ∩ F = J := by
      apply Subset.antisymm
      · rintro x ⟨hxQ', hxF⟩
        exact hFS.subset ⟨hxF, hQ'S hxQ'⟩
      · intro x hxJ
        exact ⟨(hmeet'.symm.subset hxJ).2, (hFS.symm.subset hxJ).1⟩
    have hQ'poly : IsPolyhedron Q' := (show IsPLBall 2 Q' from ⟨q', hq'⟩).isPolyhedron
    have hcoverRev : Q' ∪ D' = S := (union_comm Q' D').trans hcover'
    refine ⟨Q' ∪ F, kept, D', hnew, hnewSub.trans (union_subset_union Subset.rfl hFU),
      hsub, hcard, htrace, hwhole, (fun i hi hn => (hremoved i hi hn).2), hnewSep,
      hD'.isPolyhedron.isClosed, (fun x hx => retained_half_iff_not_other
        hcoverRev
        (((inter_comm Q' D').trans hmeet').subset.trans (hJL.trans inter_subset_right))
        hFU hx.1 hx.2), ?_, ?_⟩
    · intro A M B hA hAM hAB hUA hUB hcontrol
      exact BingDiskReplacementThreeDomainControl.free_loop_control_survives_three_domain_saturated_disk_replacement
        hQ'poly hd' hf hdJ' hfJ ((inter_comm Q' D').trans hmeet') hQ'F
        hA hAM hAB hFU hUA hUB (by cases hcoverRev; exact hcontrol)
    · intro A M hA hAM hUA hnull
      exact BingDiskReplacementThreeDomainControl.ambient_loop_nullity_survives_saturated_disk_replacement
        (Q := D') hQ'poly hf hfJ hQ'F hA hAM hFU hUA
        (by cases hcoverRev; exact hnull)

end RauzyN4.BingSeparatingCompressionThreeDomainControl

