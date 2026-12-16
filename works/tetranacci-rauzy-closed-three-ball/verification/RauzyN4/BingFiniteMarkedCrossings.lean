import RauzyN4.BingOriginalPaidCells
import RauzyN4.BingDisjointRetimings
import RauzyN4.BingPrescribedCrossingMarks

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteMarkedCrossings

open BingRadialSuccessor (E A S2)
open BingActualRimDiameterFloor (pole pole_mem)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingTransversePrismPair (Space)
open BingShortAffineSlices (Height)
open BingPaidCrossingCells (Paid)
open BingCrossBoundaryFirstStep (First)
open BingSharedFaceCandidates (firstBudget)
open BingPrescribedCrossingMarks (Sources SourceChoice)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- A positive common lower bound, also for the empty finite family. -/
theorem common_positive_width {ι : Type*} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 < a i)
    {cap : ℝ} (hc : 0 < cap) : ∃ r > (0:ℝ), r ≤ cap ∧ ∀ i, r ≤ a i := by
  classical
  let d := insert cap (Finset.univ.image a)
  have he : d.Nonempty := ⟨cap,Finset.mem_insert_self ..⟩
  let r := d.min' he
  have mem : r ∈ d := Finset.min'_mem d he
  have pos : 0 < r := by
    rcases Finset.mem_insert.mp mem with h | h
    · exact h.symm ▸ hc
    · obtain ⟨i,_,h⟩ := Finset.mem_image.mp h
      exact h ▸ ha i
  exact ⟨r,pos,Finset.min'_le _ _ (Finset.mem_insert_self ..),fun i =>
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

/-- Disjoint physical balls are chosen before the common stage. -/
theorem separated_radii (M : Finset E) {cap : ℝ} (hc : 0 < cap) :
    ∃ r > (0:ℝ), r ≤ cap ∧ Pairwise (fun i j : M => Disjoint (ball (i:E) r) (ball (j:E) r)) := by
  classical
  let rest := fun ij : ↥M × ↥M => if ij.1 = ij.2 then cap else dist (ij.1:E) (ij.2:E) / 3
  have positive (ij) : 0 < rest ij := by
    dsimp [rest]
    split_ifs with h
    · exact hc
    · exact div_pos (dist_pos.mpr (fun eq => h (Subtype.ext eq))) (by norm_num)
  obtain ⟨r,hr,rc,le⟩ := common_positive_width rest positive hc
  refine ⟨r,hr,rc,?_⟩
  intro i j hij
  have bound := le (i,j)
  change r ≤ (if i = j then cap else dist (i:E) (j:E) / 3) at bound
  rw [if_neg hij] at bound
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have first : dist (i:E) z < r := (dist_comm _ _).trans_lt (mem_ball.mp hz)
  have last := mem_ball.mp hz'
  linarith [dist_triangle (i:E) z (j:E)]

/-- One original chart, one first forward and inverse estimate, one pair of consecutive
stages, and one positive width work for every requested original boundary mark. The
individual source points are the actual preimages of the selected old endpoints. -/
theorem original_finite_crossings_with_sources (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (summable : Summable budget) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ euclideanTile ⊆ interior B ∧
        diam B < firstBudget H₀.map ∧ diam (H₀.map.symm '' B) < firstBudget H₀.map ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∀ tail > (0:ℝ), ∀ first ≥ firstBudget H₀.map, ∀ ε > (0:ℝ), ∀ cutoff : ℕ,
        ∀ M : Finset E, (∀ p ∈ M, p ∈ fixedWordBoundary) → ∀ labels : Option (Sources ↥M),
        ∃ δ > (0:ℝ), δ ≤ ε/16 ∧
          Pairwise (fun i j : M => Disjoint (ball (i:E) δ) (ball (j:E) δ)) ∧
          ∃ k > cutoff, (∀ j ≥ k, budget j < δ) ∧
          ∃ (g : E ≃ₜ E) (src x y : M → E) (U : M → Set E) (w : ℝ),
            let H₁ := H₀.map.trans g
            First (D 0) (D k) B H₀.map g first (tail/2) ∧ H₁ '' A = T k ∧
            (∀ q ∈ fixedWordBoundary, |‖H₁.symm q‖-1| < tail/2 ∧
              H₁.symm q ≠ H₀.map.symm q ∧ ∃ u ∈ A, dist (H₁ u) q < ε/16) ∧
            0 < w ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Function.Injective src ∧
            SourceChoice labels src ∧
            ∀ i : M, src i ∈ A ∧ H₁ (src i) = x i ∧ x i ∈ T k ∧ y i ∈ T (k+1) ∧
              x i ≠ y i ∧ IsPLBall 1 (segment ℝ (x i) (y i)) ∧
              segment ℝ (x i) (y i) ⊆ ball (i:E) δ ∩ D (k+1) ∧
              openSegment ℝ (x i) (y i) ⊆ interior (D (k+1)) \ D k ∧
              U i ⊆ ball (i:E) δ ∧ ∃ (Q : Space ≃ᵃ[ℝ] E) (a b : Height),
                Paid (T k) (T (k+1)) H₁ (x i) (y i) ε Q a b (U i) w := by
  classical
  obtain ⟨o,W,F,s,ho,last,_⟩ := BingPrepaidRayHistory.exists_inside_prepaid_ray_history budget hb
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  obtain ⟨B,work,inB,mesh,invMesh⟩ := BingPaidOuterWindow.exists_paid_outer_window H₀.map
  obtain ⟨D,balls,fr,inside,nested,select⟩ := BingShortPhysicalCrossing.actual_regular_short_crossing ho s
  refine ⟨o,W,F,s,ho,last,B,D,work,inB,mesh,invMesh,balls,fr,inside,nested,?_⟩
  intro tail ht first hfirst ε hε cutoff M marks labels
  obtain ⟨δ,hδ,small,apart⟩ := separated_radii M (show 0 < ε/16 by positivity)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (summable.tendsto_atTop_zero.eventually_lt_const hδ)
  let k := max (cutoff+1) n
  have later : cutoff < k := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have time (j : ℕ) (hj : k ≤ j) := hn j ((le_max_right _ _).trans hj)
  refine ⟨δ,hδ,small,apart,k,later,time,?_⟩
  have hit (i : M) := select i (marks i i.property) k (k+1) (Nat.lt_succ_self _) δ (time k le_rfl).le
  choose x hx y hy ne arc seg mid _ oldFlat newFlat using hit
  have oldFront (i : M) : x i ∈ frontier (D k) := (fr k).symm.subset (hx i)
  have chooseZ := (balls k).isPLSphere_frontier.nonempty
  let z := if m : Nonempty ↥M then x (Classical.choice m) else Classical.choose chooseZ
  have zFront : z ∈ frontier (D k) := by
    dsimp [z]
    split_ifs with m
    · exact oldFront _
    · exact Classical.choose_spec chooseZ
  have nestedKL := nested k (k+1) (Nat.lt_succ_self _)
  have budget₀ := mesh.trans_le hfirst
  have inv₀ := invMesh.trans_le hfirst
  obtain ⟨gBase,stepBase,baseAnchor⟩ := BingCrossBoundaryFirstStep.marked_crossing
    (balls 0) (balls k) (inside 0) (inside k) work inB H₀.map (H₀.image.trans (fr 0).symm)
    budget₀ inv₀ (half_pos ht) pole_mem zFront
  have xi (i : M) : x i ∈ ball (i:E) δ := (seg i (left_mem_segment ℝ _ _)).1
  have xInj : Function.Injective x := by
    intro i j he
    by_contra bad
    exact Set.disjoint_left.mp (apart bad) (xi i) (he.symm ▸ xi j)
  obtain ⟨g₀,step₀,anchor⟩ := BingPrescribedCrossingMarks.align_first labels stepBase
    (H₀.image.trans (fr 0).symm) (balls k) (inside k) work inB budget₀ inv₀ baseAnchor x xInj oldFront
  let Hbar := H₀.map.trans g₀
  let N := fun i : M => ball (i:E) δ ∩ euclideanInside
  have disj : Pairwise (fun i j => Disjoint (N i) (N j)) := fun i j hij =>
    (apart hij).mono inter_subset_left inter_subset_left
  have localSteps (i : M) := BingPaidCrossingCells.local_paid_retiming Hbar
    (balls k) nestedKL (isOpen_ball.inter euclideanInside_isOpen : IsOpen (N i)) inter_subset_right
    hε (oldFront i) ((fr (k+1)).symm.subset (hy i)) (ne i)
    (show segment ℝ (x i) (y i) ⊆ ball (i:E) (ε/16) ∩ N i from fun t tt =>
      ⟨ball_subset_ball small (seg i tt).1,(seg i tt).1,inside (k+1) (seg i tt).2⟩)
    (mid i) (oldFlat i) (newFlat i)
  choose h Q a b U w pl fixed window paid using localSteps
  obtain ⟨hAll,plAll,_,invOn,exterior,fixOld⟩ :=
    BingDisjointRetimings.disjoint_retimings disj h pl
      (fun i => (fixed i).mono subset_union_right) (fun i => (fixed i).mono subset_union_left)
  have fixOutside : EqOn hAll id euclideanInsideᶜ := by
    apply exterior.mono
    intro p hp hpin
    obtain ⟨i,hi⟩ := mem_iUnion.mp hpin
    exact hp hi.2
  let g := g₀.trans hAll
  let H₁ := H₀.map.trans g
  have firstStep : First (D 0) (D k) B H₀.map g first (tail/2) :=
    BingCrossBoundaryRetiming.retimed_first step₀ (balls k) work budget₀ inv₀ plAll fixOld fixOutside inB
  have image : H₁ '' A = T k := (firstStep.chart (H₀.image.trans (fr 0).symm)).trans (fr k)
  have money (i : M) : Paid (T k) (T (k+1)) H₁ (x i) (y i) ε (Q i) (a i) (b i) (U i) (w i) := by
    rw [show T k = frontier (D k) from (fr k).symm,
      show T (k+1) = frontier (D (k+1)) from (fr (k+1)).symm]
    apply (paid i).congr_inverse
    intro p hp
    exact congrArg Hbar.symm (invOn i (window i hp))
  obtain ⟨width,hwidth,_,narrow⟩ := common_positive_width w (fun i => (paid i).positive) (show (0:ℝ) < 1 by norm_num)
  let src := fun i : M => H₁.symm (x i)
  refine ⟨g,src,x,y,U,width,firstStep,image,?_,hwidth,
    fun i j hij => (disj hij).mono (window i) (window j),?_,?_,?_⟩
  · intro q hq
    obtain ⟨radius,moved⟩ := firstStep.on_boundary (inside k) q hq
    obtain ⟨u,hu,near⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k H₁ image q hq
    exact ⟨radius,moved,u,hu,near.trans ((time k le_rfl).trans_le small)⟩
  · exact H₁.symm.injective.comp xInj
  · cases labels with
    | none =>
      intro m
      let i : M := Classical.choice m
      have iz : z = x i := by simp [z,m,i]
      have dest : H₁ pole = x i :=
        (congrArg hAll (show Hbar pole = z from anchor)).trans ((fixOld zFront).trans iz)
      exact ⟨i,H₁.symm_apply_eq.mpr dest.symm⟩
    | some labels =>
      funext i
      have hit : Hbar (labels.point i) = x i := anchor i
      have dest : H₁ (labels.point i) = x i := (congrArg hAll hit).trans (fixOld (oldFront i))
      exact H₁.symm_apply_eq.mpr dest.symm
  · intro i
    obtain ⟨u,hu,he⟩ := image.symm.subset (hx i)
    have inA : H₁.symm (x i) ∈ A := by rw [← he,H₁.symm_apply_apply]; exact hu
    refine ⟨inA,H₁.apply_symm_apply _,hx i,hy i,ne i,arc i,seg i,mid i,
      (window i).trans inter_subset_left,Q i,a i,b i,?_⟩
    exact { money i with
      positive := hwidth
      uniform_width := fun r hr => (money i).uniform_width r ⟨hr.1,hr.2.trans_le (narrow i)⟩ }

/-- Without a prescribed list, one of the selected points can be anchored at the
specified pole, with all the same widths and estimates. -/
theorem original_finite_prepaid_crossings (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n)
    (summable : Summable budget) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ euclideanTile ⊆ interior B ∧
        diam B < firstBudget H₀.map ∧ diam (H₀.map.symm '' B) < firstBudget H₀.map ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∀ tail > (0:ℝ), ∀ first ≥ firstBudget H₀.map, ∀ ε > (0:ℝ), ∀ cutoff : ℕ,
        ∀ M : Finset E, (∀ p ∈ M, p ∈ fixedWordBoundary) →
        ∃ δ > (0:ℝ), δ ≤ ε/16 ∧
          Pairwise (fun i j : M => Disjoint (ball (i:E) δ) (ball (j:E) δ)) ∧
          ∃ k > cutoff, (∀ j ≥ k, budget j < δ) ∧
          ∃ (g : E ≃ₜ E) (src x y : M → E) (U : M → Set E) (w : ℝ),
            let H₁ := H₀.map.trans g
            First (D 0) (D k) B H₀.map g first (tail/2) ∧ H₁ '' A = T k ∧
            (∀ q ∈ fixedWordBoundary, |‖H₁.symm q‖-1| < tail/2 ∧
              H₁.symm q ≠ H₀.map.symm q ∧ ∃ u ∈ A, dist (H₁ u) q < ε/16) ∧
            0 < w ∧ Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Function.Injective src ∧
            (Nonempty ↥M → ∃ i, src i = pole) ∧
            ∀ i : M, src i ∈ A ∧ H₁ (src i) = x i ∧ x i ∈ T k ∧ y i ∈ T (k+1) ∧
              x i ≠ y i ∧ IsPLBall 1 (segment ℝ (x i) (y i)) ∧
              segment ℝ (x i) (y i) ⊆ ball (i:E) δ ∩ D (k+1) ∧
              openSegment ℝ (x i) (y i) ⊆ interior (D (k+1)) \ D k ∧
              U i ⊆ ball (i:E) δ ∧ ∃ (Q : Space ≃ᵃ[ℝ] E) (a b : Height),
                Paid (T k) (T (k+1)) H₁ (x i) (y i) ε Q a b (U i) w := by
  obtain ⟨o,W,F,s,ho,last,B,D,work,encl,cost,invCost,balls,fr,inside,nested,build⟩ :=
    original_finite_crossings_with_sources budget hb summable
  exact ⟨o,W,F,s,ho,last,B,D,work,encl,cost,invCost,balls,fr,inside,nested,
    fun tail ht first hfirst ε hε cutoff M marks => build tail ht first hfirst ε hε cutoff M marks none⟩

end RauzyN4.BingFiniteMarkedCrossings
