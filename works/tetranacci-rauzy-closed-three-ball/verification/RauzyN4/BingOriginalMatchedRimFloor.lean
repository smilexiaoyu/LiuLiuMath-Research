import RauzyN4.BingCoherentMarkedSelection
import RauzyN4.BingActualMatchedEndpointFloor
import RauzyN4.BingAntipodalRimWindows
import RauzyN4.BingFullRimWitness
import RauzyN4.BingUnmarkedRimFloor

noncomputable section
open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalMatchedRimFloor

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart Candidate terminal)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace firstOnFace link_on_face)
open BingActualRimDiameterFloor (pole marked_rim_diameters joined_full_trace_floor)
open BingJoinedAdjacentPatches (Joined)
open BingAntipodalRimWindows (MarkedWindows marked_windows)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- Two parameters fixed on the unit sphere before choosing a physical face. -/
def signedPole : Bool → E
  | false => pole
  | true => -pole

private theorem signedPole_mem (t : Bool) : signedPole t ∈ A := by
  cases t
  · exact BingActualRimDiameterFloor.pole_mem
  · exact BingActualRimDiameterFloor.neg_pole_mem

/-- Both complete rims are carried by a single, actually realized map on
the common face. Its core and its two disks pay at least two inverse
diameter units, including when restricted to any two old rim edges. -/
theorem full_rim_witness_with_floor {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)} {l outer : ℕ}
    {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ}
    (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (pos : H₀.map pole ∈ face C) (neg : H₀.map (-pole) ∈ face C) :
    let J := T c₀.next.index ∩ face C
    let L := T l ∩ face C
    ∃ (K B₀ B₁ : Set E) (f : E → E), EqOn f (m₁.boundary false) J ∧
      f '' J = L ∧ J ∪ L ⊆ K ∧
      2 ≤ diam (c₀.next.chart.map.symm '' K) ∧
      2 ≤ diam (c₀.next.chart.map.symm '' B₀) ∧
      2 ≤ diam (c₀.next.chart.map.symm '' B₁) ∧
      ∀ X Y : Set E, X ⊆ J → Y ⊆ J →
        Joined c₀.next.chart.map (face C) (T outer ∩ face C) X Y K B₀ B₁ (m₁.boundary false) f := by
  let J := T c₀.next.index ∩ face C
  obtain ⟨K,B₀,B₁,f,agrees,inside,family⟩ :=
    BingFullRimWitness.full_rim_witness link.physical c₀.next.chart.map
  have joined := family J J Subset.rfl Subset.rfl
  have imageEq := agrees.image_eq.trans (link.physical.rim_image false)
  have hit := link.physical.source_circle.nonempty.mono (subset_inter Subset.rfl inside)
  have trace : MapsTo f (J ∩ (B₀ ∩ B₁)) (T l ∩ face C) := by
    intro x hx
    exact imageEq.subset (mem_image_of_mem f hx.1)
  obtain ⟨all,_⟩ := joined.full_overlap_trace link.physical hit trace
  obtain ⟨core,left,right,_⟩ := joined_full_trace_floor link pos neg joined hit trace
  exact ⟨K,B₀,B₁,f,agrees,imageEq,all,core,left,right,family⟩

/-- On the original fixed-word inside history the physical tolerances and
the cutoff are inputs to the same selection. The two specified parameters
are carried by both actual output charts. The full-trace supports and
the mesh tests use that first output chart throughout. -/
theorem original_prepaid_matched_rim_floor (b : ℕ → ℝ) (hb : ∀ n, 0 < b n) (hs : Summable b) :
    ∃ (a : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame a)
      (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))),
      a ∈ euclideanInside ∧ (∀ q, W (1,q) = boundaryEmbedding q) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∀ ε > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ cutoff : ℕ,
      ∃ (N l : ℕ) (C : Bool → Set E)
        (c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ)
        (m₀ : BoundaryMatching C (T 0) (T c₀.next.index))
        (m₁ : BoundaryMatching C (T c₀.next.index) (T l))
        (c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ),
        let k := c₀.next.index
        let H₁ := c₀.next.chart.map
        let H₂ := c₁.next.chart.map
        let J := T k ∩ face C
        let L := T l ∩ face C
        let φ := m₁.boundary false
        let x := fun t => H₁ (signedPole t)
        cutoff < k ∧ k < l ∧ l ≤ N ∧ (∀ n ≥ k, b n < ε/8) ∧
        (∀ p ∈ fixedWordBoundary, (∃ u ∈ A, dist (H₁ u) p < ε/8) ∧
          ∃ v ∈ A, dist (H₂ v) p < ε/8) ∧ LinkedFace H₀ C c₀ m₀ m₁ c₁ (N+1) ∧
        (∀ t, H₀.map (signedPole t) ∈ face C ∧ x t ∈ J ∧ φ (x t) ∈ L ∧
          H₂ (signedPole t) = φ (x t) ∧ dist (φ (x t)) (x t) < ρ/4) ∧
        hausdorffDist J L < ρ/2 ∧ (∀ i, hausdorffDist (T k ∩ C i) (T l ∩ C i) < ρ/2) ∧
        diam (H₁.symm '' J) = 2 ∧ diam (H₂.symm '' L) = 2 ∧
        (∀ η ≤ (2 : ℝ), ∀ (B : Set E) (c : Candidate c₀.next η B),
          (∀ i, ∃ u ∈ J, u ∉ c.cell i) ∧ ¬ BingSharedFaceCandidates.UsesCells c C) ∧
        (∃ d > (0 : ℝ), d < ρ/4 ∧ ∀ m > k, ∀ u ∈ T k, ∀ v ∈ T m,
          d ≤ dist v u ∧ d ≤ dist (H₁.symm v) (H₁.symm u)) ∧
        MarkedWindows H₁ (face C) (T (N+1) ∩ face C) J L φ x ε ∧
        ∃ (K B₀ B₁ : Set E) (f : E → E), EqOn f φ J ∧ f '' J = L ∧ J ∪ L ⊆ K ∧
          2 ≤ diam (H₁.symm '' K) ∧ 2 ≤ diam (H₁.symm '' B₀) ∧ 2 ≤ diam (H₁.symm '' B₁) ∧
          ∀ X Y : Set E, X ⊆ J → Y ⊆ J →
            Joined H₁ (face C) (T (N+1) ∩ face C) X Y K B₀ B₁ φ f := by
  classical
  obtain ⟨a,W,F,s,ha,hend,_⟩ := BingPrepaidRayHistory.exists_inside_prepaid_ray_history b hb
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  refine ⟨a,W,F,s,ha,hend,?_⟩
  intro _ _ ε he ρ hr cutoff
  have tiny : 0 < ε/8 := by positivity
  obtain ⟨M,hM⟩ := eventually_atTop.mp (hs.tendsto_atTop_zero.eventually_lt_const tiny)
  have initial (t : Bool) : H₀.map (signedPole t) ∈ T 0 :=
    H₀.image.subset (mem_image_of_mem H₀.map (signedPole_mem t))
  obtain ⟨N,k,l,C,m₀,m₁,late,hkl,hlN,phys,samples,rims,caps⟩ :=
    BingCoherentMarkedSelection.select_late_marked_traces ha s
      (fun t => H₀.map (signedPole t)) initial (max cutoff M) hr
  have hk : 0 < k := (Nat.zero_le _).trans_lt late
  have rate {n : ℕ} (hn : k ≤ n) : b n < ε/8 :=
    hM n ((le_max_right cutoff M).trans (late.le.trans hn))
  let c₀ := firstOnFace H₀ m₀ hk phys.cell_inside
  obtain ⟨c₁,link⟩ := link_on_face H₀ m₀ m₁ hk hkl (s k).selected.chosen.stage.isPLSphere phys
  let x (t : Bool) := c₀.next.chart.map (signedPole t)
  have labels (t : Bool) : H₀.map (signedPole t) ∈ face C ∧ x t ∈ T k ∩ face C ∧
      m₁.boundary false (x t) ∈ T l ∩ face C ∧ c₁.next.chart.map (signedPole t) = m₁.boundary false (x t) ∧
      dist (m₁.boundary false (x t)) (x t) < ρ/4 := by
    obtain ⟨start,old,new,close⟩ := samples t
    have occupied : x t ∈ T k ∩ face C := old
    have target := link.second_face (x t) occupied.2
    change c₁.next.chart.map (c₀.next.chart.map.symm (c₀.next.chart.map (signedPole t))) = _ at target
    rw [c₀.next.chart.map.symm_apply_apply] at target
    exact ⟨start,occupied,new,target,close⟩
  have hits (n) (hn : k ≤ n) (g : E ≃ₜ E) (hg : g '' A = T n) (p : E) (hp : p ∈ fixedWordBoundary) :
      ∃ u ∈ A, dist (g u) p < ε/8 := by
    obtain ⟨u,hu,near⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s n g hg p hp
    exact ⟨u,hu,near.trans (rate hn)⟩
  have finalImage : c₁.next.chart.map '' A = T l := c₁.next.chart.image.trans (congrArg T link.second_index)
  have pos : H₀.map pole ∈ face C := (labels false).1
  have neg : H₀.map (-pole) ∈ face C := (labels true).1
  obtain ⟨oldDiam,newDiam⟩ := marked_rim_diameters link pos neg
  have diameterTwo := (BingUnmarkedRimFloor.actual_rim_diameter link).2.1.symm.trans oldDiam
  obtain ⟨d,hd,gap⟩ := BingActualMatchedEndpointFloor.actual_terminal_floor ha s k c₀.next.chart.map
  obtain ⟨_,old,new,_,close⟩ := labels false
  have dsmall := ((gap l hkl _ old.1 _ new.1).1).trans_lt close
  exact ⟨N,l,C,c₀,m₀,m₁,c₁,(le_max_left cutoff M).trans_lt late,hkl,hlN,fun _ hn => rate hn,
    fun p hp => ⟨hits k le_rfl _ c₀.next.chart.image p hp,hits l hkl.le _ finalImage p hp⟩,
    link,labels,rims,caps,oldDiam,newDiam,
    fun _ hη _ c => BingUnmarkedRimFloor.candidate_must_split_rim link (hη.trans_eq diameterTwo.symm) c,
    ⟨d,hd,dsmall,gap⟩,marked_windows link pos neg (fun t => (labels t).2.1) he,
    full_rim_witness_with_floor link pos neg⟩

end RauzyN4.BingOriginalMatchedRimFloor
