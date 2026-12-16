import RauzyN4.AnnulusBandSpliceClopen
import Mathlib.Topology.Connected.Clopen

/-!
Finite branch descent for the actual annulus splice.  The old singular
set is a finite disjoint union of nonempty connected closed branches.
The new singular set is proved to be the union of a strictly smaller
subfamily of those same branches.  No finite-complexity conclusion is
inferred merely from strict inclusion of point sets.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandSplice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {X ι : Type*} [TopologicalSpace X] [Fintype ι]

private theorem branch_subset_of_meets_clopen
    {D A : Set X} (B : ι → Set X) (hcover : D = ⋃ i, B i)
    (hconnected : ∀ i, IsConnected (B i))
    (hclopen : IsClopen (((↑) : D → X) ⁻¹' A))
    (i : ι) (hmeets : (B i ∩ A).Nonempty) : B i ⊆ A := by
  have hsub : B i ⊆ D := by
    rw [hcover]
    exact subset_iUnion B i
  let e : B i → D := fun x => ⟨x.val, hsub x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hA : IsClopen (e ⁻¹' (((↑) : D → X) ⁻¹' A)) := hclopen.preimage he
  letI : PreconnectedSpace (B i) :=
    isPreconnected_iff_preconnectedSpace.mp (hconnected i).isPreconnected
  obtain ⟨x, hxi, hxA⟩ := hmeets
  have hwhole := isPreconnected_univ.subset_isClopen hA
    (show (univ ∩ e ⁻¹' (((↑) : D → X) ⁻¹' A)).Nonempty from
      ⟨⟨x, hxi⟩, mem_univ _, hxA⟩)
  intro y hy
  exact hwhole (show (⟨y, hy⟩ : B i) ∈ univ from mem_univ _)

theorem exists_strict_branch_subfamily
    {D A : Set X} (B : ι → Set X) (hcover : D = ⋃ i, B i)
    (hconnected : ∀ i, IsConnected (B i)) (hsub : A ⊆ D)
    (hclopen : IsClopen (((↑) : D → X) ⁻¹' A))
    (c : ι) (hdeleted : Disjoint A (B c)) :
    ∃ J : Finset ι, c ∉ J ∧ J.card < Fintype.card ι ∧
      A = ⋃ i ∈ J, B i := by
  let J : Finset ι := Finset.univ.filter (fun i => B i ⊆ A)
  have hmem : ∀ i, i ∈ J ↔ B i ⊆ A := by
    intro i
    simp [J]
  have hc : c ∉ J := by
    intro hc
    obtain ⟨x, hx⟩ := (hconnected c).nonempty
    exact disjoint_left.mp hdeleted ((hmem c).mp hc hx) hx
  have hstrict : J ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J, ?_⟩
    intro heq
    apply hc
    rw [heq]
    exact Finset.mem_univ c
  refine ⟨J, hc, by simpa using Finset.card_lt_card hstrict, ?_⟩
  apply Subset.antisymm
  · intro x hx
    have hxD := hsub hx
    rw [hcover] at hxD
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
    have hiA : B i ⊆ A :=
      branch_subset_of_meets_clopen B hcover hconnected hclopen i ⟨x, hxi, hx⟩
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨(hmem i).mpr hiA, hxi⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨hiJ, hxi⟩ := mem_iUnion.mp hi
    exact (hmem i).mp hiJ hxi

theorem isClosed_sdiff_branch_of_finite_partition
    {D : Set X} (B : ι → Set X) (hcover : D = ⋃ i, B i)
    (hclosed : ∀ i, IsClosed (B i))
    (hdisjoint : Pairwise (fun i j => Disjoint (B i) (B j))) (c : ι) :
    IsClosed (D \ B c) := by
  have heq : D \ B c = ⋃ i, if i = c then ∅ else B i := by
    ext x
    constructor
    · rintro ⟨hxD, hxc⟩
      rw [hcover] at hxD
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hxD
      have hic : i ≠ c := by rintro rfl; exact hxc hxi
      exact mem_iUnion.mpr ⟨i, by simpa [hic] using hxi⟩
    · intro hx
      obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
      by_cases hic : i = c
      · simp [hic] at hxi
      · have hxB : x ∈ B i := by simpa [hic] using hxi
        refine ⟨?_, ?_⟩
        · rw [hcover]
          exact mem_iUnion.mpr ⟨i, hxB⟩
        · exact fun hxC => disjoint_left.mp (hdisjoint hic) hxB hxC
  rw [heq]
  apply isClosed_iUnion_of_finite
  intro i
  by_cases hic : i = c
  · simpa [hic] using isClosed_empty
  · simpa [hic] using hclosed i

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] [T2Space X]

/-- A chosen whole double-circle branch is removed by the actual map;
the surviving double set is exactly a strictly smaller finite family of
the same old branches.  Their connectedness and closedness are retained
without constructing or assuming a new branch enumeration. -/
theorem exists_splice_finite_branch_descent
    (H : C(I × S, X)) (a b : I) (φ : S ≃ₜ S)
    (hpair : ∀ z, H (a, φ.symm z) = H (b, z))
    (ha : 0 < (a : ℝ)) (hab : (a : ℝ) < (b : ℝ)) (hb : (b : ℝ) < 1)
    (hloc : IsLocallyInjective H)
    (hcard : ∀ y, (univ ∩ H ⁻¹' {y}).encard ≤ 2)
    (hfiber : ∀ z, ∀ q : I × S, H q = H (b, z) →
      q = (a, φ.symm z) ∨ q = (b, z))
    (B : ι → Set X) (hcover : doublePointSet H univ = ⋃ i, B i)
    (hconnected : ∀ i, IsConnected (B i)) (hclosed : ∀ i, IsClosed (B i))
    (hdisjoint : Pairwise (fun i j => Disjoint (B i) (B j)))
    (c : ι) (hseam : Set.range (fun z => H (b, z)) = B c) :
    ∃ J : Finset ι, c ∉ J ∧ J.card < Fintype.card ι ∧
      doublePointSet (spliceMap H a b φ hpair) univ = ⋃ i ∈ J, B i := by
  have hrest : IsClosed (doublePointSet H univ \ Set.range (fun z => H (b, z))) := by
    rw [hseam]
    exact isClosed_sdiff_branch_of_finite_partition B hcover hclosed hdisjoint c
  have hclopen := isClopen_preimage_doublePointSet_splice
    H a b φ hpair ha hab hb hloc hcard hfiber hrest
  apply exists_strict_branch_subfamily B hcover hconnected
    (doublePointSet_splice_subset H a b φ hpair ha hab hb) hclopen c
  apply disjoint_left.mpr
  intro y hy hyc
  have hnot :=
    (doublePointSet_splice_subset_sdiff_seam H a b φ hpair ha hab hb hfiber hy).2
  exact hnot (hseam.symm ▸ hyc)

end RauzyN4.AnnulusBandSplice
