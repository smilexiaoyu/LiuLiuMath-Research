import RauzyN4.PinnedLoopCompatible

/-!
An actual boundary bicollar on the rim of a proper disk meets both
actual halves of a ball split along that disk.  Its two parameter
halves lie in the two different ball halves, with only a possible
global reversal.  The side choice is proved internally.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BoundaryBicollarSides

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2

/-- A bicollar in a closed surface cannot meet a disk only along
the disk's boundary, since its core is an intrinsic interior level. -/
theorem not_disjoint_disk_interior
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S)
    {D J W : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hJ : J = r '' Circle) (hDS : D ⊆ S.space)
    {ρ : E × ℝ → E} (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x) (hWS : W ⊆ S.space)
    (hmeet : W ∩ D = J) : False := by
  classical
  have hJcircle : IsPLSphere 1 J := hJ.symm ▸ hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨A, R, _, hRfin, _, _, hAspace, hRspace, _, _, hAR, hcover⟩ :=
    hS.exists_annulus_complement S hJcircle (by norm_num : (-1 : ℝ) < 1) hρ hWS
  letI : Finite R.faces := hRfin.to_subtype
  have htrace : W ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by rwa [hAspace] at hAR
  have hRspace' : R.space = closure (S.space \ W) := hRspace
  have hJavoid : Disjoint J R.space := by
    refine disjoint_left.mpr fun x hx hxR => ?_
    have hxW : x ∈ W := (hzero x hx) ▸ hρ.bijOn.mapsTo ⟨hx, by norm_num⟩
    obtain ⟨y, hy, hyx⟩ := htrace.subset ⟨hxW, hxR⟩
    have hyP : y ∈ J ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨hy.1, ?_⟩
      rcases hy.2 with ht | ht
      · rw [show y.2 = -1 from ht]
        norm_num
      · rw [show y.2 = 1 from ht]
        norm_num
    have heq := hρ.bijOn.injOn hyP ⟨hx, by norm_num⟩
      (hyx.trans (hzero x hx).symm)
    have ht : y.2 = 0 := congrArg Prod.snd heq
    have hbad : (0 : ℝ) ∈ ({-1, 1} : Set ℝ) := ht ▸ hy.2
    norm_num at hbad
  have hDR : D ⊆ R.space := by
    rw [hRspace', ← hr.closure_sdiff_image_stdSimplexBoundary]
    apply closure_mono
    intro x hx
    refine ⟨hDS hx.1, fun hxW => hx.2 ?_⟩
    exact hJ.subset (hmeet.subset ⟨hxW, hx.1⟩)
  obtain ⟨x, hx⟩ := hJcircle.nonempty
  have hxD : x ∈ D := by
    obtain ⟨z, hz, rfl⟩ := hJ.subset hx
    exact hr.bijOn.mapsTo hz.1
  exact disjoint_left.mp hJavoid hx (hDR hxD)

/-- The statement records which actual parameter half is on each
side; it retains the original bicollar map itself. -/
theorem closed_cover_half_images
    {J W A B : Set E} {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hJ : IsPLSphere 1 J) (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    (hA : IsClosed A) (hB : IsClosed B) (hcoverAB : W ⊆ A ∪ B)
    (hmeet : W ∩ (A ∩ B) = J)
    (ha : (W \ B).Nonempty) (hb : (W \ A).Nonempty) :
    (ρ '' (J ×ˢ Icc (0 : ℝ) 1) = W ∩ B ∧
      ρ '' (J ×ˢ Icc (-1 : ℝ) 0) = W ∩ A) ∨
    (ρ '' (J ×ˢ Icc (0 : ℝ) 1) = W ∩ A ∧
      ρ '' (J ×ˢ Icc (-1 : ℝ) 0) = W ∩ B) := by
  have hJA : J ⊆ A := hmeet.symm.subset.trans (inter_subset_right.trans inter_subset_left)
  have hJB : J ⊆ B := hmeet.symm.subset.trans (inter_subset_right.trans inter_subset_right)
  have hJW : J ⊆ W := hmeet.symm.subset.trans inter_subset_left
  have hcoord : ∀ z ∈ J ×ˢ Icc (-1 : ℝ) 1, ρ z ∈ J ↔ z.2 = 0 := by
    intro z hz
    constructor
    · intro hzJ
      exact congrArg Prod.snd (hρ.bijOn.injOn hz ⟨hzJ, by norm_num⟩ (hzero _ hzJ).symm)
    · intro hz0
      have he : z = (z.1, (0 : ℝ)) := Prod.ext rfl hz0
      rw [he, hzero _ hz.1]
      exact hz.1
  let P := ρ '' (J ×ˢ Ioc (0 : ℝ) 1)
  let N := ρ '' (J ×ˢ Ico (-1 : ℝ) 0)
  have hpos : J ×ˢ Ioc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
  have hneg : J ×ˢ Ico (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hPW : P ⊆ W := (image_mono hpos).trans hρ.image_eq.subset
  have hNW : N ⊆ W := (image_mono hneg).trans hρ.image_eq.subset
  have hPc : IsPreconnected P := (hJ.isConnected.isPreconnected.prod isPreconnected_Ioc).image
    ρ (hρ.isPiecewiseAffineOn.continuousOn.mono hpos)
  have hNc : IsPreconnected N := (hJ.isConnected.isPreconnected.prod isPreconnected_Ico).image
    ρ (hρ.isPiecewiseAffineOn.continuousOn.mono hneg)
  have hPJ : Disjoint P J := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hzJ
    exact (ne_of_gt hz.2.1) ((hcoord z (hpos hz)).mp hzJ)
  have hNJ : Disjoint N J := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨z, hz, rfl⟩ hzJ
    exact (ne_of_lt hz.2.2) ((hcoord z (hneg hz)).mp hzJ)
  have hside : ∀ Y : Set E, Y ⊆ W → IsPreconnected Y → Disjoint Y J → Y ⊆ A ∨ Y ⊆ B := by
    intro Y hYW hY hYJ
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hY A B hA hB (hYW.trans hcoverAB)
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro y ⟨hyY, hyAB⟩
    exact disjoint_left.mp hYJ hyY (hmeet.subset ⟨hYW hyY, hyAB⟩)
  have hcover : ∀ y ∈ W, y ∈ J ∨ y ∈ P ∨ y ∈ N := by
    intro y hy
    obtain ⟨⟨z, t⟩, hzt, rfl⟩ := hρ.image_eq.symm.subset hy
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact Or.inr (Or.inr ⟨(z, t), ⟨hzt.1, hzt.2.1, ht⟩, rfl⟩)
    · exact Or.inl ((hzero z hzt.1).symm ▸ hzt.1)
    · exact Or.inr (Or.inl ⟨(z, t), ⟨hzt.1, ht, hzt.2.2⟩, rfl⟩)
  have hcases : (P ⊆ B ∧ N ⊆ A) ∨ (P ⊆ A ∧ N ⊆ B) := by
    rcases hside P hPW hPc hPJ with hp | hp <;>
      rcases hside N hNW hNc hNJ with hn | hn
    · obtain ⟨y, hyW, hyA⟩ := hb
      rcases hcover y hyW with hy | hy | hy
      · exact (hyA (hJA hy)).elim
      · exact (hyA (hp hy)).elim
      · exact (hyA (hn hy)).elim
    · exact Or.inr ⟨hp, hn⟩
    · exact Or.inl ⟨hp, hn⟩
    · obtain ⟨y, hyW, hyB⟩ := ha
      rcases hcover y hyW with hy | hy | hy
      · exact (hyB (hJB hy)).elim
      · exact (hyB (hp hy)).elim
      · exact (hyB (hn hy)).elim
  have hposimage : ρ '' (J ×ˢ Icc (0 : ℝ) 1) = J ∪ P := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      rcases eq_or_lt_of_le ht.1 with ht0 | ht0
      · have ht' : t = 0 := ht0.symm
        subst t
        exact Or.inl ((hzero z hz).symm ▸ hz)
      · exact Or.inr ⟨(z, t), ⟨hz, ht0, ht.2⟩, rfl⟩
    · rintro y (hy | ⟨z, hz, rfl⟩)
      · exact ⟨(y, 0), ⟨hy, le_rfl, zero_le_one⟩, hzero y hy⟩
      · exact ⟨z, ⟨hz.1, hz.2.1.le, hz.2.2⟩, rfl⟩
  have hnegimage : ρ '' (J ×ˢ Icc (-1 : ℝ) 0) = J ∪ N := by
    apply Subset.antisymm
    · rintro _ ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      rcases lt_or_eq_of_le ht.2 with ht0 | ht0
      · exact Or.inr ⟨(z, t), ⟨hz, ht.1, ht0⟩, rfl⟩
      · have ht' : t = 0 := ht0
        subst t
        exact Or.inl ((hzero z hz).symm ▸ hz)
    · rintro y (hy | ⟨z, hz, rfl⟩)
      · exact ⟨(y, 0), ⟨hy, by norm_num⟩, hzero y hy⟩
      · exact ⟨z, ⟨hz.1, hz.2.1, hz.2.2.le⟩, rfl⟩
  have hclip (Y Z C D : Set E) (hYC : Y ⊆ C) (hZD : Z ⊆ D)
      (hZJ : Disjoint Z J) (hJC : J ⊆ C) (hYW : Y ⊆ W)
      (hcov : ∀ y ∈ W, y ∈ J ∨ y ∈ Y ∨ y ∈ Z)
      (hCD : W ∩ (C ∩ D) = J) : W ∩ C = J ∪ Y := by
    apply Subset.antisymm
    · rintro y ⟨hyW, hyC⟩
      rcases hcov y hyW with hy | hy | hy
      · exact Or.inl hy
      · exact Or.inr hy
      · exact (disjoint_left.mp hZJ hy (hCD.subset ⟨hyW, hyC, hZD hy⟩)).elim
    · rintro y (hy | hy)
      · exact ⟨hJW hy, hJC hy⟩
      · exact ⟨hYW hy, hYC hy⟩
  have hswap : ∀ y ∈ W, y ∈ J ∨ y ∈ N ∨ y ∈ P := by
    intro y hy
    exact (hcover y hy).imp_right Or.symm
  have hmeetBA : W ∩ (B ∩ A) = J := by
    rw [inter_comm B A]
    exact hmeet
  rcases hcases with ⟨hPB, hNA⟩ | ⟨hPA, hNB⟩
  · exact Or.inl ⟨hposimage.trans (hclip P N B A hPB hNA hNJ hJB hPW hcover hmeetBA).symm,
      hnegimage.trans (hclip N P A B hNA hPB hPJ hJA hNW hswap hmeet).symm⟩
  · exact Or.inr ⟨hposimage.trans (hclip P N A B hPA hNB hNJ hJA hPW hcover hmeet).symm,
      hnegimage.trans (hclip N P B A hNB hPA hPJ hJB hNW hswap hmeetBA).symm⟩

end RauzyN4.BoundaryBicollarSides
