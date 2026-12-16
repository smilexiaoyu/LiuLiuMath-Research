import RauzyN4.BingFiniteSurfaceBatch
import RauzyN4.BingFiniteMarkedCrossings
import RauzyN4.BingLocalUpdateOutside

noncomputable section
open Set Filter Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalDenseCrossingBatch

open BingRadialSuccessor (E A S2)
open BingActualRimDiameterFloor (pole pole_mem)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingTransversePrismPair (Space)
open BingShortAffineSlices (Height)
open BingPaidCrossingCells (Paid physical)
open BingCrossBoundaryFirstStep (First)
open BingSharedFaceCandidates (firstBudget)
open BingOriginalDenseMarks (mark sphereParameter prefixMarks mem_prefixMarks)
open BingPrescribedCrossingMarks (Sources)
open BingFiniteSurfaceBatch (Batch)
open BingTwoLocalUpdates (drift)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4500000

def localAllowance (ε tail : ℝ) := min (min ε (tail/2)) 1

def totalDrift (H h k : E ≃ₜ E) : ℝ :=
  drift H (H.trans h) + drift H.symm (H.trans h).symm +
    drift (H.trans h) ((H.trans h).trans k) + drift (H.trans h).symm ((H.trans h).trans k).symm

/-- The actual two updates at one common width, including their final source-sphere
image, every moved marked point, and a surviving old-sphere point outside all windows. -/
structure Realized {N : ℕ} (S T : Set E) (H h k : E ≃ₜ E)
    (v x y : Fin N → E) (U : Fin N → Set E) (G : Fin N → Space ≃ₜ E)
    (r ε tail : ℝ) : Prop where
  batch : Batch S T H h k x y U G r (localAllowance ε tail)
  total_cost : totalDrift H h k < ε ∧ totalDrift H h k < tail/2
  final_image : ((H.trans h).trans k) '' A = (h.trans k) '' S
  boundary_inverse : ∀ p ∈ fixedWordBoundary,
    ((H.trans h).trans k).symm p = H.symm p ∧ |‖((H.trans h).trans k).symm p‖ - 1| < tail/2
  moved_marks : ∀ i, ((H.trans h).trans k) (v i) = y i ∧ ((H.trans h).trans k) (v i) ≠ H (v i)
  moves_old_point : ∃ p ∈ S, (h.trans k) p ≠ p
  final_net : ∀ p ∈ fixedWordBoundary, ∃ i, U i ⊆ ball p ε ∧
    y i ∈ ((H.trans h).trans k) '' A ∧ dist (((H.trans h).trans k) (v i)) p < ε
  surviving_old_point : ∃ z ∈ S \ T, z ∉ (⋃ i, U i) ∧
    (h.trans k) z = z ∧ (h.trans k) '' S ≠ T

private theorem realized_of_batch {N : ℕ} (posN : 0 < N)
    {S T : Set E} {H h k : E ≃ₜ E} {v x y : Fin N → E} {U : Fin N → Set E}
    {Q : Fin N → Space ≃ᵃ[ℝ] E} {a b : Fin N → Height} {ε tail w r : ℝ}
    (paid : ∀ i, Paid S T H (x i) (y i) (localAllowance ε tail) (Q i) (a i) (b i) (U i) w)
    (image : H '' A = S) (separate : Disjoint S T) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (source : ∀ i, v i ∈ A ∧ H (v i) = x i ∧ x i ≠ y i)
    (near : ∀ p ∈ fixedWordBoundary, ∃ i, U i ⊆ ball p ε)
    (radial : ∀ p ∈ fixedWordBoundary, |‖H.symm p‖ - 1| < tail/2)
    (step : Batch S T H h k x y U (fun i => physical (Q i) (a i) (b i)) r (localAllowance ε tail)) :
    Realized S T H h k v x y U (fun i => physical (Q i) (a i) (b i)) r ε tail := by
  let J := (H.trans h).trans k
  have le₁ : localAllowance ε tail ≤ min ε (tail/2) := min_le_left _ _
  have le₂ : localAllowance ε tail ≤ 1 := min_le_right _ _
  have move (i : Fin N) : (h.trans k) (x i) = y i := (step.sections i).marks.2.2.1
  have markFinal (i : Fin N) : J (v i) = y i :=
    (congrArg (h.trans k) (source i).2.1).trans (move i)
  refine ⟨step,⟨step.total.trans_le (le₁.trans (min_le_left _ _)),
    step.total.trans_le (le₁.trans (min_le_right _ _))⟩,?_,?_,?_,?_,?_,?_⟩
  · change ((h.trans k) ∘ H) '' A = _
    rw [Set.image_comp,image]
  · intro p hp
    have out : p ∉ ⋃ i, U i := by
      intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact BingCrossBoundaryFirstStep.boundary_outside_inside hp ((paid i).inside hi)
    have same : ((H.trans h).trans k).symm p = H.symm p := step.outside_inverse out
    exact ⟨same,by rw [same]; exact radial p hp⟩
  · intro i
    exact ⟨markFinal i,fun eq => (source i).2.2 (((source i).2.1).symm.trans (eq.symm.trans (markFinal i)))⟩
  · let i : Fin N := ⟨0,posN⟩
    exact ⟨x i,(source i).2.1 ▸ image.subset (mem_image_of_mem H (source i).1),
      fun eq => (source i).2.2 (eq.symm.trans (move i))⟩
  · intro p hp
    obtain ⟨i,ui⟩ := near p hp
    have yi : y i ∈ U i := (paid i).segment_in (right_mem_segment ℝ _ _)
    refine ⟨i,ui,⟨v i,(source i).1,markFinal i⟩,?_⟩
    change dist (J (v i)) p < ε
    rw [markFinal]
    exact mem_ball.mp (ui yi)
  · exact BingLocalUpdateOutside.paid_family_survives paid (le₂.trans (by norm_num)) pole_mem
      image separate apart step.fixed_outside.1 step.fixed_outside.2

/-- After fixing the original inside family, root and exterior ball, every requested
dense-mark prefix extends to a finite net. The same two ambient moves work across all
of its windows and realize all marked hits for the actual common pair of terminals. -/
theorem original_dense_crossing_batch (budget : ℕ → ℝ) (hb : ∀ n, 0 < budget n) (summable : Summable budget) :
    ∃ (o : E) (W : C(unitInterval × S2,E)) (F : ℕ → Frame o)
      (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1))),
      o ∈ euclideanInside ∧ (∀ z, W (1,z) = boundaryEmbedding z) ∧
      let T := terminal s
      let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
      ∃ (B : Set E) (D : ℕ → Set E), IsPLBall 3 B ∧ euclideanTile ⊆ interior B ∧
        diam B < firstBudget H₀.map ∧ diam (H₀.map.symm '' B) < firstBudget H₀.map ∧
        (∀ i, IsPLBall 3 (D i)) ∧ (∀ i, frontier (D i) = T i) ∧
        (∀ i, D i ⊆ euclideanInside) ∧ (∀ i j, i < j → D i ⊆ interior (D j)) ∧
        ∀ tail > (0:ℝ), ∀ first ≥ firstBudget H₀.map, ∀ ε > (0:ℝ), ∀ cutoff prefixSize : ℕ,
        ∃ N > prefixSize, ∃ k > cutoff, (∀ j ≥ k, budget j < localAllowance ε tail/16) ∧
          ∃ (g : E ≃ₜ E) (src x y : Fin N → E) (U : Fin N → Set E)
            (Q : Fin N → Space ≃ᵃ[ℝ] E) (a b : Fin N → Height) (w d : ℝ),
            let H₁ := H₀.map.trans g
            First (D 0) (D k) B H₀.map g first (tail/2) ∧ H₁ '' A = T k ∧
            (∀ p ∈ fixedWordBoundary, |‖H₁.symm p‖ - 1| < tail/2 ∧ H₁.symm p ≠ H₀.map.symm p) ∧
            Pairwise (fun i j => Disjoint (U i) (U j)) ∧ Function.Injective src ∧
            (∀ i, src i = (sphereParameter i.val : E)) ∧
            (∀ i, src i ∈ A ∧ H₁ (src i) = x i ∧ x i ∈ T k ∧ y i ∈ T (k+1) ∧ x i ≠ y i ∧
              IsPLBall 1 (segment ℝ (x i) (y i)) ∧ segment ℝ (x i) (y i) ⊆ D (k+1) ∧
              openSegment ℝ (x i) (y i) ⊆ interior (D (k+1)) \ D k ∧
              U i ⊆ ball (mark i.val : E) (localAllowance ε tail/16) ∧
              Paid (T k) (T (k+1)) H₁ (x i) (y i) (localAllowance ε tail) (Q i) (a i) (b i) (U i) w) ∧
            (∀ p ∈ fixedWordBoundary, ∃ i, U i ⊆ ball p ε) ∧ 0 < d ∧ d ≤ w ∧
            ∀ r ∈ Ioo (0:ℝ) d, ∃ h j : E ≃ₜ E,
              Realized (T k) (T (k+1)) H₁ h j src x y U (fun i => physical (Q i) (a i) (b i)) r ε tail := by
  classical
  obtain ⟨o,W,F,s,ho,last,B,D,work,encl,cost,invCost,balls,fr,inside,nested,build⟩ :=
    BingFiniteMarkedCrossings.original_finite_crossings_with_sources budget hb summable
  let T := terminal s
  let H₀ : Chart (T 0) := ⟨(F 1).chart,(s 0).sphere_image⟩
  refine ⟨o,W,F,s,ho,last,B,D,work,encl,cost,invCost,balls,fr,inside,nested,?_⟩
  intro tail ht first hfirst ε hε cutoff m
  let e := localAllowance ε tail
  have he : 0 < e := lt_min (lt_min hε (half_pos ht)) zero_lt_one
  have eε : e ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨n,net⟩ := BingOriginalDenseMarks.exists_prefix_net (ε/2) (half_pos hε)
  let N := max (m+1) n
  have mN : m < N := (Nat.lt_succ_self _).trans_le (le_max_left _ _)
  have nN : n ≤ N := le_max_right _ _
  let M := prefixMarks N
  have onBoundary : ∀ p ∈ M, p ∈ fixedWordBoundary := by
    intro p hp
    obtain ⟨i,_,eq⟩ := mem_prefixMarks.mp hp
    exact eq ▸ (mark i).property
  let idx : Fin N → M := fun i => ⟨mark i.val,mem_prefixMarks.mpr ⟨i.val,i.isLt,rfl⟩⟩
  have injIdx : Function.Injective idx := fun i j eq =>
    Fin.ext (BingOriginalDenseMarks.coe_mark_injective (congrArg (fun u : ↥M => (u:E)) eq))
  have onto : Function.Surjective idx := by
    intro p
    obtain ⟨j,hj,heq⟩ := mem_prefixMarks.mp p.property
    exact ⟨⟨j,hj⟩,Subtype.ext heq⟩
  let index := Equiv.ofBijective idx ⟨injIdx,onto⟩
  let labels : Sources ↥M := {
    point := fun p => (sphereParameter (index.symm p).val : E)
    in_sphere := fun p => (sphereParameter (index.symm p).val).property
    injective := fun p q eq =>
      index.symm.injective (Fin.ext (BingOriginalDenseMarks.sphereParameter_injective (Subtype.ext eq))) }
  obtain ⟨δ,hδ,small,_,k,hk,time,g,v,x,y,U,w,firstStep,image,radial,hw,apart,inj,prescribed,each⟩ :=
    build tail ht first hfirst e he cutoff M onBoundary (some labels)
  let H₁ := H₀.map.trans g
  have labelsEq (i : Fin N) : v (idx i) = (sphereParameter i.val : E) := by
    have eq : v = labels.point := prescribed
    rw [eq]
    change (sphereParameter (index.symm (index i)).val : E) = _
    rw [index.symm_apply_apply]
  have disj : Pairwise (fun i j : Fin N => Disjoint (U (idx i)) (U (idx j))) :=
    fun i j hij => apart (fun eq => hij (injIdx eq))
  have witnesses (i : Fin N) : ∃ (Q : Space ≃ᵃ[ℝ] E) (a b : Height),
      Paid (T k) (T (k+1)) H₁ (x (idx i)) (y (idx i)) e Q a b (U (idx i)) w := by
    obtain ⟨_,_,_,_,_,_,_,_,_,p⟩ := each (idx i)
    exact p
  choose Q a b paid using witnesses
  have radius (p : E) (hp : p ∈ fixedWordBoundary) := (radial p hp).1
  have near : ∀ p ∈ fixedWordBoundary, ∃ i : Fin N, U (idx i) ⊆ ball p ε := by
    intro p hp
    obtain ⟨j,hj,hpdist⟩ := net p hp
    let i : Fin N := ⟨j,hj.trans_le nN⟩
    refine ⟨i,?_⟩
    intro z hz
    obtain ⟨_,_,_,_,_,_,_,_,localBall,_⟩ := each (idx i)
    have hzdist : dist z (mark j : E) < δ := mem_ball.mp (localBall hz)
    have rev : dist (mark j : E) p < ε/2 := (dist_comm _ _).trans_lt hpdist
    exact mem_ball.mpr ((dist_triangle z (mark j : E) p).trans_lt (by linarith))
  obtain ⟨d,hd,dw,batch⟩ := BingFiniteSurfaceBatch.finite_surface_batch he hw disj paid
  refine ⟨N,mN,k,hk,fun j hj => (time j hj).trans_le small,g,v ∘ idx,x ∘ idx,y ∘ idx,U ∘ idx,Q,a,b,w,d,
    firstStep,image,fun p hp => ⟨radius p hp,(radial p hp).2.1⟩,disj,inj.comp injIdx,labelsEq,?_,near,hd,dw,?_⟩
  · intro i
    obtain ⟨vi,old,hx,hy,ne,arc,seg,mid,localBall,_⟩ := each (idx i)
    exact ⟨vi,old,hx,hy,ne,arc,seg.trans inter_subset_right,mid,localBall.trans (ball_subset_ball small),paid i⟩
  · intro r hr
    obtain ⟨h,j,cells⟩ := batch r hr
    refine ⟨h,j,realized_of_batch (Nat.zero_lt_of_lt mN) paid image
      (BingLocalUpdateOutside.actual_terminals_disjoint ho s (Nat.lt_succ_self k)) disj ?_ near radius cells⟩
    intro i
    obtain ⟨vi,old,_,_,ne,_⟩ := each (idx i)
    exact ⟨vi,old,ne⟩

end RauzyN4.BingOriginalDenseCrossingBatch
