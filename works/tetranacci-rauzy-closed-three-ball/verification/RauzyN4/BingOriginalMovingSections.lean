import RauzyN4.BingOriginalMatchedRimFloor
import RauzyN4.BingAnchoredFiberDetour
import RauzyN4.BingTransverseInsideClearance
import RauzyN4.BingTransverseTailFloor

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingOriginalMovingSections

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate terminal)
open BingSharedFaceCandidates (rimRoot firstBudget firstBudget_pos)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace)
open BingActualRimDiameterFloor (pole pole_mem)
open BingTransverseChannel (MarkedChart axis chamber Fits)
open BingPhysicalTransversePair (Sections)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-- In a specified marked chart, paying for the whole axis is exactly what
allows one common width to realize the two proper physical sections with
both diameter estimates. -/
theorem sections_with_budget_iff {S T : Set E} {x y : E} {g : E ≃ₜ E}
    (frame : MarkedChart g S T x y) (H : E ≃ₜ E) (ε : ℝ) :
    diam (axis g) < ε ∧ diam (H.symm '' axis g) < ε ↔
      ∃ r ∈ Ioo (0 : ℝ) (1/4), Fits H g ε r ∧
        ∃ f q : E → E, Sections S T x y (fun i => chamber g i r) f q := by
  rw [BingTransverseChannel.axis_budget_iff]
  constructor
  · rintro ⟨r,hr,pay⟩
    exact ⟨r,hr,pay,BingTransverseChannel.actual_sections frame hr⟩
  · rintro ⟨r,hr,pay,_⟩
    exact ⟨r,hr,pay⟩

/-- The original inside history, with its actual output chart and linked
pair of poles. The two half cells cut out entire proper disks at both
stages. The late-stage inverse obstruction is uniform in the first
choice. A marked chart with large inverse axis can still realize these
same cuts, through the very same prescribed endpoints. -/
theorem original_prepaid_transverse_sections (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∃ γ > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ cutoff : ℕ,
      ∃ (N l : ℕ) (C : Bool → Set E)
        (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
        (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        let k := c₀.next.index
        let H₁ := c₀.next.chart.map
        let H₂ := c₁.next.chart.map
        let x := H₁ pole
        let y := m₁.boundary false x
        cutoff < k ∧ k < l ∧ l ≤ N ∧ (∀ n ≥ k, b n < ε/8) ∧
        (∀ p ∈ fixedWordBoundary, (∃ u ∈ A, dist (H₁ u) p < ε/8) ∧
          ∃ v ∈ A, dist (H₂ v) p < ε/8) ∧ LinkedFace H₀ C c₀ m₀ m₁ c₁ (N+1) ∧
        x ∈ T k ∩ face C ∧ y ∈ T l ∩ face C ∧ H₂ pole = y ∧ dist y x < ρ/4 ∧
        (∃ L > k,
          (∀ m ≥ L, ∀ u ∈ T k, ∀ v ∈ T m, γ ≤ dist (H₁.symm u) (H₁.symm v)) ∧
          (∀ (g : E ≃ₜ E), MarkedChart g (T k) (T l) x y →
            ∀ r ∈ Ioo (0 : ℝ) (1/4), ε ≤ γ → Fits H₁ g ε r → l < L) ∧
          ∀ η > (0 : ℝ), η ≤ γ → ∀ {B : Set E} (c : Candidate c₀.next η B),
            c.next.index ∈ Ioo k L) ∧
        (∀ (g : E ≃ₜ E), MarkedChart g (T k) (T l) x y →
          (∀ r ∈ Ioo (0 : ℝ) (1/4), ∃ f q : E → E,
            Sections (T k) (T l) x y (fun i => chamber g i r) f q) ∧
          ∃ w > (0 : ℝ), ∃ d > (0 : ℝ), ∀ r > (0 : ℝ), r < w →
            cthickening d (⋃ i : Bool, chamber g i r) ⊆ euclideanInside) ∧
        (∀ (g : E ≃ₜ E), MarkedChart g (T k) (T l) x y →
          (diam (axis g) < ε ∧ diam (H₁.symm '' axis g) < ε ↔
            ∃ r ∈ Ioo (0 : ℝ) (1/4), Fits H₁ g ε r ∧ ∃ f q : E → E,
              Sections (T k) (T l) x y (fun i => chamber g i r) f q)) ∧
        ∃ g : E ≃ₜ E, MarkedChart g (T k) (T l) x y ∧
          2 < diam (H₁.symm '' axis g) ∧
          ∀ r ∈ Ioo (0 : ℝ) (1/4), (∃ f q : E → E,
            Sections (T k) (T l) x y (fun i => chamber g i r) f q) ∧
            ∀ i, 2 < diam (H₁.symm '' chamber g i r) := by
  classical
  obtain ⟨a,W,F,s,ha,hend,select⟩ :=
    BingOriginalMatchedRimFloor.original_prepaid_matched_rim_floor b hb hs
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  obtain ⟨γ,hγ,reserve⟩ := BingTransverseTailFloor.actual_tail_floor ha s hs.tendsto_atTop_zero H₀
  refine ⟨a,W,F,s,ha,hend,γ,hγ,?_⟩
  intro ε he ρ hr cutoff
  obtain ⟨N,l,C,c₀,m₀,m₁,c₁,late,hkl,hN,small,hits,link,labels,_⟩ := select ε he ρ hr cutoff
  let k := c₀.next.index
  let H₁ := c₀.next.chart.map
  let x := H₁ pole
  let y := m₁.boundary false x
  obtain ⟨_,hx,hy,same,close⟩ := labels false
  have old : x ∈ T k ∩ face C := hx
  have newMark : y ∈ T l ∩ face C := hy
  have guarded : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  have fixed : EqOn H₁.symm H₀.map.symm fixedWordBoundary :=
    (c₀.next_spec (firstBudget_pos H₀.map)).2.2.2.2.mono guarded
  obtain ⟨L,hL,gap,cellCut,candidateCut⟩ := reserve k c₀.next.chart fixed
  refine ⟨N,l,C,c₀,m₀,m₁,c₁,late,hkl,hN,small,hits,link,old,newMark,same,close,
    ⟨L,hL,gap,?_,?_⟩,?_,?_,?_⟩
  · intro g frame r hwidth hε fit
    obtain ⟨f,q,geometry⟩ := BingTransverseChannel.actual_sections frame hwidth
    exact cellCut l (BingTransverseChannel.chamber_compact g false r)
      x ⟨old.1,geometry.marks.1.2.1⟩ y ⟨newMark.1,geometry.marks.2.1.2.1⟩ ε hε (fit false).2
  · exact candidateCut c₀.next rfl rfl
  · intro g frame
    obtain ⟨_,_,_,_,axisD,Din⟩ := BingTransverseInsideClearance.actual_axis_in_filled_target ha s frame
    exact ⟨fun _ hrw => BingTransverseChannel.actual_sections frame hrw,
      BingTransverseInsideClearance.chamber_clearance euclideanInside_isOpen g (axisD.trans Din)⟩
  · intro g frame
    exact sections_with_budget_iff frame H₁ ε
  · obtain ⟨_,_,route⟩ := BingAnchoredFiberDetour.actual_detour ha s hkl c₀.next.chart pole_mem
    obtain ⟨g,t,pl,gk,gl,gx,gy,_,_,far⟩ := route y newMark.1
    have frame : MarkedChart g (T k) (T l) x y := ⟨pl,gk,gl,gx,gy⟩
    have gapAxis : 2 < diam (H₁.symm '' axis g) := by
      rw [BingTransverseChannel.axis_as_path]
      exact far
    refine ⟨g,frame,gapAxis,?_⟩
    intro r hwidth
    refine ⟨BingTransverseChannel.actual_sections frame hwidth,?_⟩
    intro i
    exact gapAxis.trans_le (BingTransverseFiberBudget.cell_diameter_floors H₁
      (BingTransverseChannel.axis_in_chamber g i hwidth.1)
      (BingTransverseChannel.chamber_compact g i r)).2

end RauzyN4.BingOriginalMovingSections
