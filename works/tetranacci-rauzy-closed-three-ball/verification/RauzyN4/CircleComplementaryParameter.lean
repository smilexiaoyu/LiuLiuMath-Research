import RauzyN4.PinnedLoopCompatible

/-!
A literal complementary arc in an actual PL circle has an actual
PL interval parameter with the prescribed two endpoints.  The
parameter is constructed using the paid planar cut-pair theorem.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CircleComplementaryParameter

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem exists_cut_pair_parameter {S A : Set E}
    (hS : IsPLSphere 1 S) {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) (hAS : A ⊆ S) :
    ∃ (B : Set E) (δ : ℝ → E), IsPLHomeomorphOn δ (Icc (0 : ℝ) 1) B ∧
      δ 0 = γ 0 ∧ δ 1 = γ 1 ∧ A ∪ B = S ∧ A ∩ B = {γ 0, γ 1} := by
  obtain ⟨C, f, hC, hf⟩ := exists_planar_isPLHomeomorphOn_of_isPLSphere_one hS
  have hA : IsPLBall 1 A := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  have hγf := hγ.trans (hf.restrict hA.isPolyhedron hAS)
  have harc : Schoenflies.IsArcBetween (f '' A) (f (γ 0)) (f (γ 1)) :=
    ⟨f ∘ γ, hγf.isPiecewiseAffineOn.continuousOn, hγf.bijOn.injOn,
      hγf.image_eq, rfl, rfl⟩
  have hAC : f '' A ⊆ C := (image_mono hAS).trans hf.image_eq.subset
  obtain ⟨R, hcut, -, hR⟩ := exists_isCutPair_of_isArcBetween_subset_isPLSphere hC harc hAC
  obtain ⟨δ, hδ, hδ0, hδ1⟩ := exists_isPLHomeomorphOn_Icc_of_isArcBetween hR hcut.snd
  let g := Function.invFunOn f S
  have hback : g '' (f '' A) = A := by
    rw [image_image]
    exact (show EqOn (g ∘ f) id A from fun x hx =>
      hf.bijOn.invOn_invFunOn.1 (hAS hx)).image_eq.trans (image_id _)
  have h0 : g (f (γ 0)) = γ 0 := hf.bijOn.invOn_invFunOn.1
    (hAS (hγ.bijOn.mapsTo (by norm_num)))
  have h1 : g (f (γ 1)) = γ 1 := hf.bijOn.invOn_invFunOn.1
    (hAS (hγ.bijOn.mapsTo (by norm_num)))
  have hδg := hδ.trans (hf.symm.restrict hR.isPolyhedron hcut.snd_subset)
  refine ⟨g '' R, g ∘ δ, hδg, ?_, ?_, ?_, ?_⟩
  · change g (δ 0) = γ 0
    rw [hδ0, h0]
  · change g (δ 1) = γ 1
    rw [hδ1, h1]
  · rw [← hback, ← image_union, hcut.union_eq]
    exact hf.symm.image_eq
  · rw [← hback, ← hf.symm.bijOn.injOn.image_inter hAC hcut.snd_subset,
      hcut.inter_eq, image_pair]
    change {g (f (γ 0)), g (f (γ 1))} = {γ 0, γ 1}
    rw [h0, h1]

/-- The target is the literal closure of the complement, not an
externally chosen arc with an unproved carrier identification. -/
theorem exists_complementary_parameter {S A : Set E}
    (hS : IsPLSphere 1 S) {γ : ℝ → E} {a b : ℝ} (hab : a < b)
    (hγ : IsPLHomeomorphOn γ (Icc a b) A) (hAS : A ⊆ S) :
    ∃ δ : ℝ → E, IsPLHomeomorphOn δ (Icc (0 : ℝ) 1) (closure (S \ A)) ∧
      δ 0 = γ a ∧ δ 1 = γ b ∧ A ∪ closure (S \ A) = S ∧
      A ∩ closure (S \ A) = {γ a, γ b} := by
  let η : ℝ → ℝ := fun t => (b - a) * t + a
  have hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) (Icc a b) :=
    isPLHomeomorphOn_mul_add_Icc (m := b - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := b) (sub_pos.mpr hab) (by ring) (by ring)
  have hη0 : η 0 = a := by dsimp only [η]; ring
  have hη1 : η 1 = b := by dsimp only [η]; ring
  obtain ⟨B, δ, hδ, hδ0, hδ1, hcover, hmeet⟩ :=
    exists_cut_pair_parameter hS (hη.trans hγ) hAS
  change δ 0 = γ (η 0) at hδ0
  change δ 1 = γ (η 1) at hδ1
  rw [hη0] at hδ0
  rw [hη1] at hδ1
  change A ∩ B = {γ (η 0), γ (η 1)} at hmeet
  rw [hη0, hη1] at hmeet
  have hdiff : S \ A = B \ {δ 0, δ 1} := by
    rw [hδ0, hδ1, ← hmeet, ← hcover]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  have hclosure : closure (S \ A) = B := by
    rw [hdiff, hδ.closure_sdiff_endpoints zero_lt_one]
  refine ⟨δ, hclosure.symm ▸ hδ, hδ0, hδ1, ?_, ?_⟩
  · rw [hclosure]
    exact hcover
  · rw [hclosure]
    exact hmeet

/-- Reverse an interval parameter without changing its actual image. -/
theorem reverse_parameter {A : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc (0 : ℝ) 1) A) :
    IsPLHomeomorphOn (fun t : ℝ => γ (1 - t)) (Icc (0 : ℝ) 1) A := by
  have hr : IsPLHomeomorphOn (fun t : ℝ => 1 - t)
      (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope
        (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) isHPolytope_Icc)
    refine ⟨?_, ?_, ?_⟩
    · intro t ht
      change 1 - t ∈ Icc (0 : ℝ) 1
      constructor <;> linarith [ht.1, ht.2]
    · intro t _ s _ he
      change 1 - t = 1 - s at he
      linarith
    · intro t ht
      refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
      change 1 - (1 - t) = t
      ring
  exact hr.trans hγ

end RauzyN4.CircleComplementaryParameter
