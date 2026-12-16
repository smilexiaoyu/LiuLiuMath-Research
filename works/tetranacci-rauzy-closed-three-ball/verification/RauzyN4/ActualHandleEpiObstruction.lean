import RauzyN4.CoverCycleEpiObstruction
import RauzyN4.ActualTwoEndedOverlapGroups
import RauzyN4.FrozenHandleReconstructionGoal

/-! A genuinely nonseparating restored prism contributes an actual
detectable cycle.  The inclusion of its connected cut carrier cannot be
surjective on fundamental groups.  The detector is constructed from the
two explicit bands of that same prism. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualHandleEpiObstruction

open ExteriorHandlePi1 TwoEndedPrismRetraction TwoEndedPrismCover
open ActualTwoEndedOverlapGroups CoverCycleEpiObstruction
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

universe u

private theorem surjective_at_other_basepoint {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (r : Path x y)
    (h : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  intro g
  obtain ⟨v, hv⟩ := h (fundamentalGroupChangeBasepoint (r.map f.continuous) g)
  refine ⟨(fundamentalGroupChangeBasepoint r).symm v, ?_⟩
  apply (fundamentalGroupChangeBasepoint (r.map f.continuous)).injective
  rw [fundamentalGroupChangeBasepoint_map, MulEquiv.apply_symm_apply, hv]

theorem actual_carrier_not_surjective
    {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {C B N : Set Y} (e : HandlePrism ≃ₜ B)
    (hC : IsClosed C) (hB : IsClosed B) (hcover : C ∪ B = N)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1)
    [PathConnectedSpace C] (hCN : C ⊆ N) (b : C) :
    ¬ Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion hCN) b) := by
  let d := actualTwoEndedCover e hC hB hcover hends
  letI : PathConnectedSpace d.outer := pathConnectedSpace_of_homotopyEquiv d.outerEquiv
  let O : Set N := d.outer ∩ d.inner
  let B₀ : Set N := window N (prismBand e 0 (1/3))
  let B₁ : Set N := window N (prismBand e (2/3) 1)
  let A₀ : Set O := {z | z.val ∈ B₀}
  let A₁ : Set O := {z | z.val ∈ B₁}
  have hOB : ∀ z : O, (z.val : Y) ∈ B :=
    fun z => prismBand_subset e 0 1 z.property.2
  let f : C(O, B) := {
    toFun := fun z => ⟨(z.val : Y), hOB z⟩
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  have hA₀ : IsOpen A₀ := isOpen_prismBand_preimage e f 0 (1/3)
  have hA₁ : IsOpen A₁ := isOpen_prismBand_preimage e f (2/3) 1
  have hO : O = B₀ ∪ B₁ := overlap_eq_two_bands e hends
  have hdis : Disjoint A₀ A₁ := by
    apply Set.disjoint_left.mpr
    intro z hz₀ hz₁
    obtain ⟨p, hp, hpz⟩ := hz₀
    obtain ⟨q, hq, hqz⟩ := hz₁
    have hpq : p = q := e.injective (Subtype.ext (hpz.trans hqz.symm))
    subst q
    change (0 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1/3 at hp
    change (2/3 : ℝ) < (p.1 : ℝ) ∧ (p.1 : ℝ) < 1 at hq
    linarith [hp.2, hq.1]
  have hcompl : A₀ᶜ = A₁ := by
    ext z
    constructor
    · intro hz
      exact (hO.subset z.property).resolve_left hz
    · intro hz₁ hz₀
      exact Set.disjoint_left.mp hdis hz₀ hz₁
  have hcl₀ : IsClopen A₀ := by
    refine ⟨?_, hA₀⟩
    apply isOpen_compl_iff.mp
    rw [hcompl]
    exact hA₁
  let label : d.inner → Multiplicative ℤ := fun z =>
    if z.val ∈ B₀ then 1 else Multiplicative.ofAdd (1 : ℤ)
  have hlabel : ∀ (x y : O) (_ : Path x y),
      label ⟨x.val, x.property.2⟩ = label ⟨y.val, y.property.2⟩ := by
    intro x y q
    have hxy : x.val ∈ B₀ ↔ y.val ∈ B₀ := by
      constructor
      · intro hx
        have hq : Set.range q ⊆ A₀ :=
          (isConnected_range q.continuous).isPreconnected.subset_isClopen hcl₀
            ⟨x, ⟨0, q.source⟩, hx⟩
        exact hq ⟨1, q.target⟩
      · intro hy
        have hq : Set.range q.symm ⊆ A₀ :=
          (isConnected_range q.symm.continuous).isPreconnected.subset_isClopen hcl₀
            ⟨y, ⟨0, q.symm.source⟩, hy⟩
        exact hq ⟨1, q.symm.target⟩
    simp only [label, hxy]
  have hx₀ : d.x₀ ∈ B₀ :=
    ⟨(lowerAxisTime, zeroDisk), by constructor <;> norm_num [lowerAxisTime], rfl⟩
  have hx₁ : d.x₁ ∉ B₀ := by
    intro hx
    have h := (mem_prismBand_iff e 0 (1/3) (upperAxisTime, zeroDisk)).mp hx
    norm_num [upperAxisTime] at h
  have hne : label ⟨d.x₁, d.hx₁.2⟩ * (label ⟨d.x₀, d.hx₀.2⟩)⁻¹ ≠ 1 := by
    simp only [label, if_pos hx₀, if_neg hx₁, inv_one, mul_one]
    change (1 : ℤ) ≠ 0
    norm_num
  have hbad := not_surjective_left_of_cover_cycle
    d.outer d.inner d.outerOpen d.innerOpen d.cover
    d.x₀ d.x₁ d.hx₀.1 d.hx₁.1 d.hx₀.2 d.hx₁.2
    (PathConnectedSpace.somePath _ _) d.axis label hlabel hne
  intro hs
  let j : C(d.outer, N) := subsetToAmbient d.outer
  let i : C(C, N) := j.comp d.outerEquiv.toFun
  have hi : i = ContinuousMap.inclusion hCN := by
    ext x
    exact d.outerPoint x
  have hsi : Function.Surjective (FundamentalGroup.map i b) := by
    rwa [hi]
  have hso : Function.Surjective (FundamentalGroup.map j (d.outerEquiv b)) := by
    intro z
    obtain ⟨g, hg⟩ := hsi z
    refine ⟨FundamentalGroup.map d.outerEquiv.toFun b g, ?_⟩
    have htri : (FundamentalGroup.map j (d.outerEquiv b)).comp
        (FundamentalGroup.map d.outerEquiv.toFun b) = FundamentalGroup.map i b := by
      ext a
      induction a using Path.Homotopic.Quotient.ind with
      | mk p => rfl
    exact (DFunLike.congr_fun htri g).trans hg
  exact hbad (surjective_at_other_basepoint j
    (PathConnectedSpace.somePath (d.outerEquiv b) ⟨d.x₀, d.hx₀.1⟩) hso)

section ActualCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
  {D U : Set E} {r : (Fin 3 → ℝ) → E}

theorem cut_not_surjective_of_connected
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hc : IsConnected d.cut.space) (b : d.cut.space) :
    ¬ Function.Surjective
      (FundamentalGroup.map (HandleReconstructionGoal.cutInclusion d) b) := by
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  letI : PathConnectedSpace d.cut.space :=
    isPathConnected_iff_pathConnectedSpace.mp
      (SimplicialComplex.isPathConnected_geometricSpace d.cut hc)
  exact actual_carrier_not_surjective
    (simplexPrismHomeomorph d.prism_homeomorph)
    d.cut_compact.isClosed d.ball_isPLBall.isPolyhedron.isCompact.isClosed
    d.restoration
    (InteriorHandlePi1.simplexPrism_mem_cut_iff d.prism_homeomorph d.intersection_eq)
    d.cut_in_core b

end ActualCut
end RauzyN4.ActualHandleEpiObstruction
