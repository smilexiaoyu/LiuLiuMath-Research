import RauzyN4.AnnularFiniteBranches

/-!
The actual arc parameter and both actual wall endpoints are constructed
from a finite normal double-locus branch.  In particular no endpoint
or properness data for a newly selected parameter is supplied.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularFiniteBranches.Data

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {S Bd : Set E}

private theorem interval_simplex_model :
    IsPLHomeomorphOn (AffineMap.lineMap (k := ℝ) (![1, 0] : Fin 2 → ℝ) ![0, 1])
      (Icc 0 1) (stdSimplex ℝ (Fin 2)) := by
  let L : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.lineMap ![1, 0] ![0, 1]
  have hL0 : ∀ t : ℝ, L t 0 = 1 - t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
    ring
  have hL1 : ∀ t : ℝ, L t 1 = t := by
    intro t
    simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    simp
  have hbij : BijOn L (Icc 0 1) (stdSimplex ℝ (Fin 2)) := by
    refine ⟨fun t ht => ⟨fun i => ?_, ?_⟩, fun s _ t _ hst => ?_, fun x hx => ?_⟩
    · fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, hL0]
        linarith [ht.2]
      · simp only [Fin.mk_one, Fin.isValue, hL1]
        exact ht.1
    · rw [Fin.sum_univ_two, hL0, hL1]
      ring
    · have h := congrFun hst 1
      rwa [hL1, hL1] at h
    · refine ⟨x 1, ⟨hx.1 1, ?_⟩, ?_⟩
      · have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
        linarith [hx.1 0]
      · funext j
        fin_cases j
        · simp only [Fin.zero_eta, Fin.isValue, hL0]
          have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
          linarith
        · simp only [Fin.mk_one, Fin.isValue, hL1]
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine L isOpen_univ).mono_of_isPolyhedron
      isHPolytope_Icc.isPolyhedron (subset_univ _)) hbij

/-- An actual nonclosed branch has a PL interval parametrization,
exactly its two endpoints on the original marked wall, and all strict
middle points off that wall. -/
theorem exists_actual_arc_parameter (T : Data S Bd) {c : T.Branch}
    (hc : (T.carrier c ∩ Bd).Nonempty) :
    ∃ γ : ℝ → E, IsPLHomeomorphOn γ (Icc 0 1) (T.carrier c) ∧
      T.carrier c ∩ Bd = {γ 0, γ 1} ∧ γ 0 ∈ Bd ∧ γ 1 ∈ Bd ∧
      ∀ t ∈ Ioo (0 : ℝ) 1, γ t ∉ Bd := by
  letI : Finite (T.branchComplex c).faces := (T.branch_finite c).to_subtype
  obtain ⟨g, hg⟩ := T.branch_isPLBall_of_meets_boundary hc
  let lam : ℝ →ᵃ[ℝ] (Fin 2 → ℝ) := AffineMap.lineMap ![1, 0] ![0, 1]
  let γ : ℝ → E := g ∘ lam
  have hγ : IsPLHomeomorphOn γ (Icc 0 1) (T.carrier c) :=
    interval_simplex_model.trans hg
  have hbd : (boundaryComplex 1 (T.branchComplex c)).space =
      g '' stdSimplexBoundary 1 := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex (n := 0)
      (T.branchComplex c) hg
    rwa [simplexBoundary_stdVertices_space] at h
  have hends : T.carrier c ∩ Bd = {γ 0, γ 1} := by
    rw [← T.branch_boundary, hbd, stdSimplexBoundary_one_eq_pair, image_pair]
    simp only [γ, lam, Function.comp_apply,
      AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one]
  have h0 : γ 0 ∈ Bd :=
    (hends.symm.subset (show γ 0 ∈ ({γ 0, γ 1} : Set E) from Or.inl rfl)).2
  have h1 : γ 1 ∈ Bd :=
    (hends.symm.subset (show γ 1 ∈ ({γ 0, γ 1} : Set E) from Or.inr rfl)).2
  refine ⟨γ, hγ, hends, h0, h1, ?_⟩
  intro t ht htBd
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
  have hmem : γ t ∈ ({γ 0, γ 1} : Set E) :=
    hends.subset ⟨hγ.bijOn.mapsTo htI, htBd⟩
  rcases hmem with hzero | hone
  · exact (ne_of_gt ht.1) (hγ.bijOn.injOn htI ⟨le_rfl, zero_le_one⟩ hzero)
  · exact (ne_of_lt ht.2) (hγ.bijOn.injOn htI ⟨zero_le_one, le_rfl⟩ hone)

end RauzyN4.AnnularFiniteBranches.Data
