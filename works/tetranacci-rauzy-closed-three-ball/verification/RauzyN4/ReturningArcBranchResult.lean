import RauzyN4.ReturningAnnulusOuterModel
import RauzyN4.PLDoubleArcSplit

/-!
An actual target returning branch supplies its two source arcs, their
pairing, both crosscuts of the auxiliary source disk, and the complete
actual cross-reglued result.  None of those source objects is supplied
by the caller.  The only map used on the source is the original map on
the annulus.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningArcBranchResult

open RauzyN4.ReturningAnnulusSource RauzyN4.ReturningAnnulusOuterModel
open RauzyN4.ReturningArcAnnularMap

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4500000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- All the actual source and regluing data produced from a selected
old boundary branch. -/
structure Data {P : Set Plane} {κ : Source → Plane}
    (R : ReturningAnnulusOuterModel.Data P κ) (f : Plane → E) (Γ : Set E) where
  A : Set Plane
  C : Set Plane
  pairing : Plane → Plane
  a₀ : Plane
  a₁ : Plane
  c₀ : Plane
  c₁ : Plane
  left_ball : IsPLBall 1 A
  right_ball : IsPLBall 1 C
  disjoint : Disjoint A C
  left_subset : A ⊆ R.domain
  right_subset : C ⊆ R.domain
  preimage_eq : R.domain ∩ f ⁻¹' Γ = A ∪ C
  left_cut : Schoenflies.IsCrosscut (frontier R.full) A a₀ a₁
  right_cut : Schoenflies.IsCrosscut (frontier R.full) C c₀ c₁
  pairing_pl : IsPLHomeomorphOn pairing A C
  matching : EqOn f (f ∘ pairing) A
  result : Result R.full A C R.domain pairing R.σ f

private theorem crosscut_of_parameter
    {Full A : Set Plane} (hFull : IsPLBall 2 Full) (hA : IsPLBall 1 A)
    {α : ℝ → Plane} (hα : IsPLHomeomorphOn α (Icc 0 1) A)
    (hAFull : A ⊆ Full) (hends : A ∩ frontier Full = {α 0, α 1}) :
    Schoenflies.IsCrosscut (frontier Full) A (α 0) (α 1) := by
  have harc : Schoenflies.IsArcBetween A (α 0) (α 1) :=
    ⟨α, hα.isPiecewiseAffineOn.continuousOn, hα.bijOn.injOn, hα.image_eq, rfl, rfl⟩
  refine ⟨isJordanCurve_of_isPLSphere_one hFull.isPLSphere_frontier, harc,
    isPolygonal_of_isPLBall_one hA,
    (hends.symm.subset (Or.inl rfl)).2,
    (hends.symm.subset (Or.inr rfl)).2, ?_⟩
  intro x hx
  have hxi : x ∈ interior Full :=
    (mem_interior_iff_notMem_frontier (hAFull hx.1)).mpr
      (fun hxf => hx.2 (hends.subset ⟨hx.1, hxf⟩))
  rw [hFull.interior_eq_inside_frontier] at hxi
  exact hxi

theorem exists_data_of_actual_boundary_branch
    {P : Set Plane} {κ : Source → Plane} (R : ReturningAnnulusOuterModel.Data P κ)
    {f : Plane → E} (hf : IsPiecewiseAffineOn f R.domain)
    (hloc : IsLocallyInjective (R.domain.domRestrict f))
    (hcard : ∀ y, (R.domain ∩ f ⁻¹' {y}).encard ≤ 2)
    {Γ Bd : Set E} {γ : ℝ → E}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) Γ)
    (hΓ : Γ ⊆ doublePointSet f R.domain)
    (hends : Γ ∩ Bd = {γ 0, γ 1})
    (hproper : R.domain ∩ f ⁻¹' Bd = frontier R.domain)
    (hclean : ∀ x ∈ circle,
      R.domain ∩ f ⁻¹' {f (R.σ (x, 1))} = {R.σ (x, 1)}) :
    Nonempty (Data R f Γ) := by
  have hΓball : IsPLBall 1 Γ := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hγ
  obtain ⟨A, C, hA, hC, hAC, hAZ, hCZ, hpre, hfA, hfC⟩ :=
    PLDoubleArcSplit.two_actual_pl_arcs R.domainData.isPolyhedron hf hloc hcard hΓball hΓ
  let α := Function.invFunOn f A ∘ γ
  let β := Function.invFunOn f C ∘ γ
  have hα : IsPLHomeomorphOn α (Icc 0 1) A := hγ.trans hfA.symm
  have hβ : IsPLHomeomorphOn β (Icc 0 1) C := hγ.trans hfC.symm
  have hαval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (α t) = γ t :=
    hfA.bijOn.invOn_invFunOn.2 (hγ.bijOn.mapsTo ht)
  have hβval (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : f (β t) = γ t :=
    hfC.bijOn.invOn_invFunOn.2 (hγ.bijOn.mapsTo ht)
  have h0 : (0 : ℝ) ∈ Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc 0 1 := ⟨zero_le_one, le_rfl⟩
  have hfront : frontier R.domain = frontier R.full ∪ R.σ '' late := by
    rw [R.frontier_eq, image_union, R.early_outer]
  have hlateNoDouble : ∀ x ∈ R.σ '' late, f x ∉ doublePointSet f R.domain := by
    rintro x ⟨p, hp, rfl⟩ ⟨a, ha, b, hb, hab, haf, hbf⟩
    have hp1 : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp.2
    have ha' : a = R.σ (p.1, 1) := by
      apply mem_singleton_iff.mp
      apply (hclean p.1 hp.1).subset
      refine ⟨ha, ?_⟩
      change f a = f (R.σ (p.1, 1))
      rw [← hp1]
      exact haf
    have hb' : b = R.σ (p.1, 1) := by
      apply mem_singleton_iff.mp
      apply (hclean p.1 hp.1).subset
      refine ⟨hb, ?_⟩
      change f b = f (R.σ (p.1, 1))
      rw [← hp1]
      exact hbf
    exact hab (ha'.trans hb'.symm)
  have hcutNoLate : Disjoint (R.σ '' late) (A ∪ C) := by
    apply disjoint_left.mpr
    intro x hxl hxc
    exact hlateNoDouble x hxl (hΓ (hpre.symm.subset hxc).2)
  have houter_iff (x : Plane) (hx : x ∈ A ∪ C) :
      x ∈ frontier R.full ↔ f x ∈ Bd := by
    constructor
    · intro hxF
      exact (hproper.symm.subset (hfront.symm.subset (Or.inl hxF))).2
    · intro hxB
      have hxZ : x ∈ R.domain := (hpre.symm.subset hx).1
      rcases hfront.subset (hproper.subset ⟨hxZ, hxB⟩) with hxF | hxL
      · exact hxF
      · exact (disjoint_left.mp hcutNoLate hxL hx).elim
  have harc_ends (Q : Set Plane) (hQ : Q ⊆ A ∪ C)
      (η : ℝ → Plane) (hη : IsPLHomeomorphOn η (Icc 0 1) Q)
      (hfQ : IsPLHomeomorphOn f Q Γ)
      (hηval : ∀ t ∈ Icc (0 : ℝ) 1, f (η t) = γ t) :
      Q ∩ frontier R.full = {η 0, η 1} := by
    ext x
    constructor
    · rintro ⟨hxQ, hxF⟩
      have hxend := hends.subset ⟨hfQ.bijOn.mapsTo hxQ, (houter_iff x (hQ hxQ)).mp hxF⟩
      rcases hxend with hx0 | hx1
      · exact Or.inl (hfQ.bijOn.injOn hxQ (hη.bijOn.mapsTo h0)
          (hx0.trans (hηval 0 h0).symm))
      · exact Or.inr (hfQ.bijOn.injOn hxQ (hη.bijOn.mapsTo h1)
          (hx1.trans (hηval 1 h1).symm))
    · rintro (rfl | rfl)
      · refine ⟨hη.bijOn.mapsTo h0, (houter_iff _ (hQ (hη.bijOn.mapsTo h0))).mpr ?_⟩
        rw [hηval 0 h0]
        exact (hends.symm.subset (Or.inl rfl)).2
      · refine ⟨hη.bijOn.mapsTo h1, (houter_iff _ (hQ (hη.bijOn.mapsTo h1))).mpr ?_⟩
        rw [hηval 1 h1]
        exact (hends.symm.subset (Or.inr rfl)).2
  have hAends := harc_ends A subset_union_left α hα hfA hαval
  have hCends := harc_ends C subset_union_right β hβ hfC hβval
  have hcutA := crosscut_of_parameter R.full_ball hA hα (hAZ.trans R.subset_full) hAends
  have hcutC := crosscut_of_parameter R.full_ball hC hβ (hCZ.trans R.subset_full) hCends
  let g := Function.invFunOn f C ∘ f
  have hg : IsPLHomeomorphOn g A C := hfA.trans hfC.symm
  have hmatch : EqOn f (f ∘ g) A := fun x hx =>
    (hfC.bijOn.invOn_invFunOn.2 (hfA.bijOn.mapsTo hx)).symm
  have htop : IsPLBall 2 top :=
    (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
      ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ))
  have hσtop : IsPLHomeomorphOn R.σ top (R.σ '' top) :=
    R.capped_param.restrict htop.isPolyhedron subset_union_left
  have hcuts : Disjoint (R.σ '' top) (A ∪ C) := by
    apply disjoint_left.mpr
    intro x hxT hxAC
    have hxZ : x ∈ R.domain := (hpre.symm.subset hxAC).1
    have hxD := R.domain_eq_punctured.subset hxZ
    have hxLate : x ∈ R.σ '' late := by
      by_contra h
      exact hxD.2 ⟨hxT, h⟩
    exact disjoint_left.mp hcutNoLate hxLate hxAC
  have hex := exists_result_of_actual_crosscuts R.full_ball hA hC hAC
    hcutA hcutC hg hσtop R.top_interior hcuts
    (R.domain_eq_punctured ▸ hAZ) (R.domain_eq_punctured ▸ hCZ)
    (R.domain_eq_punctured ▸ hf) hmatch
  rw [← R.domain_eq_punctured] at hex
  obtain ⟨T⟩ := hex
  exact ⟨⟨A, C, g, α 0, α 1, β 0, β 1, hA, hC, hAC, hAZ, hCZ,
    hpre, hcutA, hcutC, hg, hmatch, T⟩⟩

end RauzyN4.ReturningArcBranchResult
