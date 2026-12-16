import DifferentialGeometry.Topology.PiecewiseLinear.SphereSchoenflies
import DifferentialGeometry.Topology.PiecewiseLinear.SphereGluing
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy

/-!
One actual compression step for a punctured PL sphere with a protected cap.
The compressing disk is explicit input.  The two old disks, the new sphere,
the retained finite subfamily, and strict decrease are constructed here.
This does not assert that a fundamental-group kernel produces a proper disk.
-/

open Set
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFixedCapSphereCompression

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/- This is the complete short geometric gluing proof from
ExistsAnnularSplitBall.isPLSphere_union_of_inter_eq_image_stdSimplexBoundary.
That module has no object in the fixed replay environment; the actual
SphereGluing producer and all imports used below do have objects. -/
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

private theorem split_avoiding_preconnected_cap
    {S cap J : Set E} (hS : IsPLSphere 2 S)
    (hcap : IsPreconnected cap) (hcapS : cap ⊆ S)
    (hJ : IsPLSphere 1 J) (hJS : J ⊆ S) (hcapJ : Disjoint cap J) :
    ∃ (D Q : Set E) (d q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn d (stdSimplex ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧
      d '' stdSimplexBoundary 2 = J ∧ q '' stdSimplexBoundary 2 = J ∧
      D ∪ Q = S ∧ D ∩ Q = J ∧ cap ⊆ Q ∧ Disjoint cap D := by
  obtain ⟨D₀, D₁, d₀, d₁, hd₀, hd₁, hb₀, hb₁, hcover, hinter⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hS hJ hJS
  have hclosed₀ : IsClosed D₀ :=
    (show IsPLBall 2 D₀ from ⟨d₀, hd₀⟩).isPolyhedron.isClosed
  have hclosed₁ : IsClosed D₁ :=
    (show IsPLBall 2 D₁ from ⟨d₁, hd₁⟩).isPolyhedron.isClosed
  have hside : cap ⊆ D₀ ∨ cap ⊆ D₁ := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hcap
      D₀ D₁ hclosed₀ hclosed₁ (hcapS.trans hcover.symm.subset)
    rw [hinter, hcapJ.inter_eq]
  rcases hside with hc₀ | hc₁
  · refine ⟨D₁, D₀, d₁, d₀, hd₁, hd₀, hb₁, hb₀,
      (union_comm D₁ D₀).trans hcover, (inter_comm D₁ D₀).trans hinter, hc₀, ?_⟩
    apply disjoint_left.mpr
    intro x hxcap hxD₁
    exact disjoint_left.mp hcapJ hxcap (hinter.subset ⟨hc₀ hxcap, hxD₁⟩)
  · refine ⟨D₀, D₁, d₀, d₁, hd₀, hd₁, hb₀, hb₁, hcover, hinter, hc₁, ?_⟩
    apply disjoint_left.mpr
    intro x hxcap hxD₀
    exact disjoint_left.mp hcapJ hxcap (hinter.subset ⟨hxD₀, hc₁ hxcap⟩)

/-- Replace the old disk disjoint from the protected cap by the given actual
compressing disk.  Every preconnected puncture piece is retained whole or
removed whole.  Essentiality in the literal punctured surface forces at
least one removal, so the retained finite index set has strictly smaller
cardinality.  The new sphere contains the original cap pointwise and adds
no point of the old puncture union. -/
theorem exists_fixed_cap_compression_strictly_fewer_pieces
    {ι : Type*} (indices : Finset ι) (C : ι → Set E)
    {S cap J F : Set E} (hS : IsPLSphere 2 S)
    (hcap : IsPreconnected cap) (hcapS : cap ⊆ S)
    (hCS : ∀ i ∈ indices, C i ⊆ S)
    (hC : ∀ i ∈ indices, IsPreconnected (C i))
    (hJ : IsPLSphere 1 J)
    (hJL : J ⊆ S \ (cap ∪ ⋃ i ∈ indices, C i))
    {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) F)
    (hFmeet : F ∩ S = J) (hFboundary : r '' stdSimplexBoundary 2 = J)
    (hessential : ¬ (⟨Set.inclusion hJL, continuous_inclusion hJL⟩ :
      C(↥J, ↥(S \ (cap ∪ ⋃ i ∈ indices, C i)))).Nullhomotopic) :
    ∃ (D Q : Set E) (d q : (Fin 3 → ℝ) → E) (kept : Finset ι),
      IsPLHomeomorphOn d (stdSimplex ℝ (Fin 3)) D ∧
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧
      d '' stdSimplexBoundary 2 = J ∧ q '' stdSimplexBoundary 2 = J ∧
      D ∪ Q = S ∧ D ∩ Q = J ∧ Disjoint cap D ∧ cap ⊆ Q ∧
      IsPLSphere 2 (Q ∪ F) ∧ (Q ∪ F) ∩ S = Q ∧
      cap ⊆ Q ∪ F ∧ Q ∪ F ⊆ S ∪ F ∧
      kept ⊆ indices ∧ kept.card < indices.card ∧
      (∀ i ∈ indices, i ∈ kept ↔ C i ⊆ Q) ∧
      (∀ i ∈ indices, i ∉ kept →
        C i ⊆ D \ J ∧ Disjoint (C i) (Q ∪ F)) ∧
      (Q ∪ F) ∩ (⋃ i ∈ indices, C i) = ⋃ i ∈ kept, C i := by
  classical
  have hJS : J ⊆ S := hJL.trans sdiff_subset
  have hcapJ : Disjoint cap J := by
    apply disjoint_left.mpr
    intro x hxcap hxJ
    exact (hJL hxJ).2 (Or.inl hxcap)
  have hCJ : ∀ i ∈ indices, Disjoint (C i) J := by
    intro i hi
    apply disjoint_left.mpr
    intro x hxC hxJ
    exact (hJL hxJ).2 (Or.inr (mem_iUnion₂.mpr ⟨i, hi, hxC⟩))
  obtain ⟨D, Q, d, q, hd, hq, hdJ, hqJ, hcover, hinter, hcapQ, hcapD⟩ :=
    split_avoiding_preconnected_cap hS hcap hcapS hJ hJS hcapJ
  have hD : IsPLBall 2 D := ⟨d, hd⟩
  have hQ : IsPLBall 2 Q := ⟨q, hq⟩
  have hDS : D ⊆ S := subset_union_left.trans hcover.subset
  have hQS : Q ⊆ S := subset_union_right.trans hcover.subset
  have hJD : J ⊆ D := hinter.symm.subset.trans inter_subset_left
  have hJQ : J ⊆ Q := hinter.symm.subset.trans inter_subset_right
  have hQF : Q ∩ F = J := by
    apply Subset.antisymm
    · intro x hx
      exact hFmeet.subset ⟨hx.2, hQS hx.1⟩
    · intro x hx
      exact ⟨hJQ hx, (hFmeet.symm.subset hx).1⟩
  have hnew : IsPLSphere 2 (Q ∪ F) :=
    sphere_of_two_disks hq hr (hQF.trans hqJ.symm) (hFboundary.trans hqJ.symm)
  have hnewOld : (Q ∪ F) ∩ S = Q := by
    apply Subset.antisymm
    · rintro x ⟨hxQ | hxF, hxS⟩
      · exact hxQ
      · exact hJQ (hFmeet.subset ⟨hxF, hxS⟩)
    · intro x hxQ
      exact ⟨Or.inl hxQ, hQS hxQ⟩
  have hside : ∀ i ∈ indices, C i ⊆ D ∨ C i ⊆ Q := by
    intro i hi
    apply isPreconnected_iff_subset_of_disjoint_closed.mp (hC i hi)
      D Q hD.isPolyhedron.isClosed hQ.isPolyhedron.isClosed
      ((hCS i hi).trans hcover.symm.subset)
    rw [hinter, (hCJ i hi).inter_eq]
  let kept : Finset ι := indices.filter fun i => C i ⊆ Q
  have hsub : kept ⊆ indices := Finset.filter_subset _ _
  have hkept : ∀ i ∈ indices, i ∈ kept ↔ C i ⊆ Q := by
    intro i hi
    exact ⟨fun h => (Finset.mem_filter.mp h).2,
      fun h => Finset.mem_filter.mpr ⟨hi, h⟩⟩
  have hremoved : ∀ i ∈ indices, i ∉ kept →
      C i ⊆ D \ J ∧ Disjoint (C i) (Q ∪ F) := by
    intro i hi hnot
    have hnotQ : ¬ C i ⊆ Q := fun h => hnot ((hkept i hi).mpr h)
    have hiD : C i ⊆ D := (hside i hi).resolve_right hnotQ
    refine ⟨fun x hx => ⟨hiD hx, fun hxJ => disjoint_left.mp (hCJ i hi) hx hxJ⟩, ?_⟩
    apply disjoint_left.mpr
    intro x hxC hxnew
    rcases hxnew with hxQ | hxF
    · exact disjoint_left.mp (hCJ i hi) hxC (hinter.subset ⟨hiD hxC, hxQ⟩)
    · exact disjoint_left.mp (hCJ i hi) hxC (hFmeet.subset ⟨hxF, hCS i hi hxC⟩)
  have hproper : ¬ indices ⊆ kept := by
    intro hall
    have hDL : D ⊆ S \ (cap ∪ ⋃ i ∈ indices, C i) := by
      intro x hxD
      refine ⟨hDS hxD, ?_⟩
      rintro (hxcap | hxC)
      · exact disjoint_left.mp hcapD hxcap hxD
      · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hxC
        have hxQ := (hkept i hi).mp (hall hi) hxi
        exact disjoint_left.mp (hCJ i hi) hxi (hinter.subset ⟨hxD, hxQ⟩)
    exact hessential (hD.nullhomotopic_inclusion hJD hDL)
  have hcard : kept.card < indices.card := Finset.card_lt_card ⟨hsub, hproper⟩
  refine ⟨D, Q, d, q, kept, hd, hq, hdJ, hqJ, hcover, hinter, hcapD, hcapQ,
    hnew, hnewOld, hcapQ.trans subset_union_left,
    union_subset_union hQS Subset.rfl, hsub, hcard, hkept, hremoved, ?_⟩
  apply Subset.antisymm
  · rintro x ⟨hxnew, hxold⟩
    obtain ⟨i, hi, hxC⟩ := mem_iUnion₂.mp hxold
    have hiKept : i ∈ kept := by
      by_contra hnot
      exact disjoint_left.mp (hremoved i hi hnot).2 hxC hxnew
    exact mem_iUnion₂.mpr ⟨i, hiKept, hxC⟩
  · intro x hx
    obtain ⟨i, hi, hxC⟩ := mem_iUnion₂.mp hx
    have hiold : i ∈ indices := hsub hi
    exact ⟨Or.inl ((hkept i hiold).mp hi hxC),
      mem_iUnion₂.mpr ⟨i, hiold, hxC⟩⟩

end RauzyN4.BingFixedCapSphereCompression
