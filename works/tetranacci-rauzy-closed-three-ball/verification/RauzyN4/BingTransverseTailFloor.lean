import RauzyN4.BingActualRimDiameterFloor
import RauzyN4.BingInheritedChartActual
import RauzyN4.BingInheritedChartSearch
import RauzyN4.BingPrepaidRayHistory

/-! A uniform inverse budget floor on the tail of the original inside history. -/

noncomputable section

open Set Metric Filter Topology
open scoped ContinuousMap

namespace RauzyN4.BingTransverseTailFloor

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart Node Candidate terminal)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The initial chart and actual history determine the inverse budget floor.
Each output chart that preserves the initial inverse on the original boundary
has a cutoff beyond which all actual endpoint pairs pay this floor.

For a first inside-supported candidate, the required boundary agreement is the
last field of its `next_spec`, restricted from the complement of the inside
to the original boundary. In particular the initial chart can be
`⟨(F 1).chart, (s 0).sphere_image⟩`, as in the original matched-rim selection.
A compact cell containing both endpoints must occur before the cutoff to fit
a budget at most the floor. So must any second candidate with that budget,
by evaluation at its actual output image of the model pole. -/
theorem actual_tail_floor {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    (hz : Tendsto b atTop (𝓝 0)) (H₀ : Chart (terminal s 0)) :
    ∃ γ > (0 : ℝ), ∀ (k : ℕ) (H₁ : Chart (terminal s k)),
      EqOn H₁.map.symm H₀.map.symm fixedWordBoundary →
      ∃ L > k,
        (∀ l ≥ L, ∀ x ∈ terminal s k, ∀ y ∈ terminal s l,
          γ ≤ dist (H₁.map.symm x) (H₁.map.symm y)) ∧
        (∀ (l : ℕ) {D : Set E}, IsCompact D →
          ∀ x ∈ terminal s k ∩ D, ∀ y ∈ terminal s l ∩ D,
          ∀ ε₁ ≤ γ, diam (H₁.map.symm '' D) < ε₁ → l < L) ∧
        ∀ {κ : Type} (u : Node (terminal s) κ), u.index = k → u.chart.map = H₁.map →
          ∀ ε₁ > (0 : ℝ), ε₁ ≤ γ →
          ∀ {B : Set E} (c₁ : Candidate u ε₁ B), c₁.next.index ∈ Ioo k L := by
  let T := terminal s
  let X := fixedWordBoundary
  let K := H₀.map.symm '' X
  have ordered := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  have hX : IsCompact X := by
    change IsCompact fixedWordBoundary
    rw [fixedWordBoundary_eq_embedding_range, boundaryEmbedding_range]
    exact euclideanBoundary_isCompact
  have hK : IsCompact K := hX.image H₀.map.symm.continuous
  have hguard : X ⊆ euclideanInsideᶜ := by
    change fixedWordBoundary ⊆ _
    rw [fixedWordBoundary_eq_embedding_range, boundaryEmbedding_range,
      ← euclideanOutside_union_boundary]
    exact subset_union_right
  have hAK : A ⊆ Kᶜ := by
    rintro q hq ⟨z,hz,hzq⟩
    have hzT : z ∈ T 0 := H₀.image.subset
      ⟨q,hq,by rw [← hzq,H₀.map.apply_symm_apply]⟩
    exact hguard hz (ordered.inside 0 hzT)
  have hA : IsCompact A := isCompact_sphere (0 : E) 1
  obtain ⟨γ,hγ,hγK⟩ := hA.exists_cthickening_subset_open hK.isClosed.isOpen_compl hAK
  refine ⟨γ,hγ,?_⟩
  intro k H₁ hfix
  let U := H₁.map.symm ⁻¹' (cthickening γ A)ᶜ
  have hU : IsOpen U := isClosed_cthickening.isOpen_compl.preimage H₁.map.symm.continuous
  have hXU : X ⊆ U := by
    intro z hz hzA
    exact (hγK hzA) ⟨z,hz,(hfix hz).symm⟩
  obtain ⟨r,hr,hrU⟩ := hX.exists_thickening_subset_open hU hXU
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hz.eventually_lt_const hr)
  let L := max (k+1) M
  have gap : ∀ l ≥ L, ∀ x ∈ T k, ∀ y ∈ T l,
      γ ≤ dist (H₁.map.symm x) (H₁.map.symm y) := by
    intro l hl x hx y hy
    obtain ⟨q,hq,rfl⟩ := H₁.image.symm.subset hx
    have hyThin : y ∈ thickening (b l) X := by
      change y ∈ thickening (b l) fixedWordBoundary
      rw [fixedWordBoundary_eq_embedding_range]
      exact ordered.thin l hy
    have hlr : b l ≤ r := (hM l ((le_max_right (k+1) M).trans hl)).le
    have hyU : y ∈ U := hrU (thickening_mono hlr X hyThin)
    rw [H₁.map.symm_apply_apply]
    exact le_of_lt (lt_of_not_ge fun hd =>
      hyU (mem_cthickening_of_dist_le _ _ _ _ hq ((dist_comm _ _).trans_le hd)))
  refine ⟨L,(Nat.lt_succ_self k).trans_le (le_max_left _ _),gap,?_,?_⟩
  · intro l D hD x hx y hy ε₁ hε₁ hdiam
    apply lt_of_not_ge
    intro hl
    have hdist := dist_le_diam_of_mem (hD.image H₁.map.symm.continuous).isBounded
      (mem_image_of_mem H₁.map.symm hx.2) (mem_image_of_mem H₁.map.symm hy.2)
    exact (hdist.trans_lt hdiam).not_ge (hε₁.trans (gap l hl x hx.1 y hy.1))
  · intro κ u huIndex huChart ε₁ hε₁ hle B c₁
    have step := c₁.next_spec hε₁
    refine ⟨by simpa only [huIndex] using step.1,?_⟩
    apply lt_of_not_ge
    intro hl
    let p := BingActualRimDiameterFloor.pole
    let x := H₁.map p
    let y := c₁.next.chart.map p
    have hp : p ∈ A := BingActualRimDiameterFloor.pole_mem
    have hx : x ∈ T k := H₁.image.subset (mem_image_of_mem H₁.map hp)
    have hy : y ∈ T c₁.next.index := c₁.next.chart.image.subset
      (mem_image_of_mem c₁.next.chart.map hp)
    have lower := gap c₁.next.index hl x hx y hy
    change γ ≤ dist (H₁.map.symm (H₁.map p)) (H₁.map.symm y) at lower
    rw [H₁.map.symm_apply_apply] at lower
    have move := step.2.2.1 y
    change dist (c₁.next.chart.map.symm (c₁.next.chart.map p)) (u.chart.map.symm y) < ε₁ at move
    rw [c₁.next.chart.map.symm_apply_apply,huChart] at move
    exact move.not_ge (hle.trans lower)

end RauzyN4.BingTransverseTailFloor
