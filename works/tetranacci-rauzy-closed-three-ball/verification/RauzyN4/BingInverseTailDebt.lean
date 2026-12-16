import RauzyN4.BingProtectedForwardScale
import RauzyN4.BingOuterMeshCriterion

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingInverseTailDebt
open BingOriginalSphereRetraction BingActualPairedStage BingOuterRoomChain BingOuterMeshCriterion
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- An arbitrarily late actual frontier point can be arbitrarily close to q. -/
def LateFrontier {a : E} (s : ℕ → Stage {a} univ) (q : E) : Prop :=
  ∀ N : ℕ, ∀ ρ > 0, ∃ n ≥ N, ∃ p : S2, dist ((s n).chart p.val) q < ρ

/-- No source sphere point is prescribed in advance. -/
def LateInverseSphere {a : E} (s : ℕ → Stage {a} univ) (q : E) : Prop :=
  ∀ N : ℕ, ∀ ε > 0, ∃ n ≥ N, infDist ((s n).chart.symm q) (sphere (0:E) 1) < ε

/-- Physical carrier hits and actual sphere-image hits are equivalent for
points of the original boundary. No nesting or motion estimates are used. -/
theorem lateFrontier_iff_carrier {a q : E} (s : ℕ → Stage {a} univ)
    (hq : q ∈ range e) :
    LateFrontier s q ↔ ∀ N : ℕ, ∀ ρ > 0, ∃ n ≥ N, infDist q (s n).carrier < ρ := by
  constructor
  · intro hs N ρ hρ
    obtain ⟨n,hn,p,hit⟩ := hs N ρ hρ
    have inD : (s n).chart p.val ∈ (s n).carrier :=
      (chart_solid (s n)).subset (mem_image_of_mem _ (sphere_subset_closedBall p.property))
    exact ⟨n,hn,(infDist_le_dist_of_mem inD).trans_lt ((dist_comm ..).trans_lt hit)⟩
  · intro hs N ρ hρ
    obtain ⟨n,hn,hit⟩ := hs N ρ hρ
    obtain ⟨p,hp⟩ := BingProtectedForwardScale.frontier_foot (s n) hq
    exact ⟨n,hn,p,hp.trans_lt hit⟩

/-- An arbitrarily late frontier visit forces a large displacement between
the old and new inverse maps, witnessed at the new actual frontier point
itself. Its physical position can be taken in any prescribed ball about q.
No control or convergence hypothesis on the intervening stages is needed. -/
theorem inverse_debt_on_late_frontier {a q : E} (s : ℕ → Stage {a} univ)
    (visits : LateFrontier s q) (N M : ℕ) {l ρ : ℝ}
    (hl : l < infDist ((s N).chart.symm q) (sphere (0:E) 1)) (hρ : 0 < ρ) :
    ∃ n ≥ max N M, ∃ (p : S2) (y : E), y = (s n).chart p.val ∧
      y ∈ frontier (s n).carrier ∧ dist y q < ρ ∧
      l < dist ((s N).chart.symm y) ((s n).chart.symm y) := by
  let d := infDist ((s N).chart.symm q) (sphere (0:E) 1)
  have hdiff : 0 < d-l := sub_pos.mpr hl
  obtain ⟨r,hr,mod⟩ := Metric.continuousAt_iff.mp ((s N).chart.symm.continuous.continuousAt (x := q))
    (d-l) hdiff
  obtain ⟨n,hn,p,hy⟩ := visits (max N M) (min ρ r) (lt_min hρ hr)
  let y := (s n).chart p.val
  have oldClose : dist ((s N).chart.symm y) ((s N).chart.symm q) < d-l :=
    mod (hy.trans_le (min_le_right ..))
  have oldFoot : d ≤ dist ((s N).chart.symm q) p.val := infDist_le_dist_of_mem p.property
  have tri := dist_triangle_left ((s N).chart.symm q) p.val ((s N).chart.symm y)
  refine ⟨n,hn,p,y,rfl,(s n).boundary.subset (mem_image_of_mem _ p.property),
    hy.trans_le (min_le_left ..),?_⟩
  change l < dist ((s N).chart.symm y) ((s n).chart.symm ((s n).chart p.val))
  rw [(s n).chart.symm_apply_apply]
  linarith only [oldClose,oldFoot,tri]

/-- The forced motion is charged to a finite interval of actual inverse
increments. This statement also applies to a nonsummable budget. -/
theorem finite_inverse_bill {a q : E} (s : ℕ → Stage {a} univ)
    (visits : LateFrontier s q) (β : ℕ → ℝ)
    (di : ∀ k y, dist ((s k).chart.symm y) ((s (k+1)).chart.symm y) ≤ β k)
    (N M : ℕ) {l ρ : ℝ}
    (hl : l < infDist ((s N).chart.symm q) (sphere (0:E) 1)) (hρ : 0 < ρ) :
    ∃ n ≥ max N M, ∃ y ∈ frontier (s n).carrier, dist y q < ρ ∧
      l < dist ((s N).chart.symm y) ((s n).chart.symm y) ∧
      dist ((s N).chart.symm y) ((s n).chart.symm y) ≤ ∑ k ∈ Finset.Ico N n, β k := by
  obtain ⟨n,hn,p,y,_,front,near,high⟩ := inverse_debt_on_late_frontier s visits N M hl hρ
  exact ⟨n,hn,y,front,near,high,
    dist_le_Ico_sum_of_dist_le (f := fun k => (s k).chart.symm y) ((le_max_left ..).trans hn)
      (fun _ _ => di _ y)⟩

/-- The full old inverse gap is a lower bound on every remaining inverse
tail. Only summable inverse increments enter this necessary inequality. -/
theorem inverse_gap_le_tail {a q : E} (s : ℕ → Stage {a} univ)
    (visits : LateFrontier s q) {β : ℕ → ℝ} (sb : Summable β)
    (di : ∀ k y, dist ((s k).chart.symm y) ((s (k+1)).chart.symm y) ≤ β k)
    (N : ℕ) :
    infDist ((s N).chart.symm q) (sphere (0:E) 1) ≤ ∑' k, β (N+k) := by
  by_contra! h
  obtain ⟨n,_,y,_,_,high,bound⟩ := finite_inverse_bill s visits β di N N h (ρ := 1) one_pos
  rw [Finset.sum_Ico_eq_sum_range] at bound
  have leTail : (∑ k ∈ Finset.range (n-N), β (N+k)) ≤ ∑' k, β (N+k) :=
    (sb.comp_injective (add_right_injective N)).sum_le_tsum _ (fun k _ =>
      dist_nonneg.trans (di (N+k) 0))
  exact (high.trans_le (bound.trans leTail)).false

/-- With summable inverse increments, every sufficiently late inverse
coordinate approaches the sphere whenever arbitrarily late frontiers
visit q. No direct inverse-label accuracy is assumed. -/
theorem inverse_gap_tendsTo_zero {a q : E} (s : ℕ → Stage {a} univ)
    (visits : LateFrontier s q) {β : ℕ → ℝ} (sb : Summable β)
    (di : ∀ k y, dist ((s k).chart.symm y) ((s (k+1)).chart.symm y) ≤ β k) :
    Tendsto (fun N => infDist ((s N).chart.symm q) (sphere (0:E) 1)) atTop (𝓝 0) := by
  have tail : Tendsto (fun N => ∑' k, β (N+k)) atTop (𝓝 0) := by
    simpa only [Nat.add_comm] using (tendsto_sum_nat_add β)
  exact squeeze_zero (fun _ => infDist_nonneg) (inverse_gap_le_tail s visits sb di) tail

/-- An original boundary point frozen permanently in the inverse chart
of one actual stage forces a nonsummable inverse budget, whenever the
same physical frontiers keep visiting it. Forward budgets and nesting
are unnecessary for this obstruction. -/
theorem not_summable_of_frozen_inverse {a q : E} (s : ℕ → Stage {a} univ)
    (hq : q ∈ range e) (visits : LateFrontier s q) (N : ℕ)
    (frozen : ∀ n ≥ N, (s n).chart.symm q = (s N).chart.symm q)
    (β : ℕ → ℝ) (di : ∀ k y, dist ((s k).chart.symm y) ((s (k+1)).chart.symm y) ≤ β k) :
    ¬ Summable β := by
  intro sb
  have out : q ∉ (s N).carrier := fun hx =>
    actualComplementPair.left_subset_compl ((s N).inside hx) (boundaryEmbedding_range.subset hq)
  have hs : (s N).chart.symm q ∉ sphere (0:E) 1 := fun hx =>
    out ((chart_solid _).subset ⟨_,sphere_subset_closedBall hx,(s N).chart.apply_symm_apply q⟩)
  obtain ⟨p,_⟩ := hq
  have hpos := ((isClosed_sphere (x := (0:E)) (ε := (1:ℝ))).notMem_iff_infDist_pos
    (show (sphere (0:E) 1).Nonempty from ⟨p.val,p.property⟩)).mp hs
  have hsmall := (inverse_gap_tendsTo_zero s visits sb di).eventually (gt_mem_nhds hpos)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hsmall
  let k := max M N
  have small := hM k (le_max_left ..)
  change infDist ((s k).chart.symm q) (sphere (0:E) 1) < _ at small
  rw [frozen k (le_max_right ..)] at small
  exact small.false

/-- Every physical-only tail fixes original boundary inverse coordinates.
If that same tail approximates one original boundary point physically,
no summable upper bound exists for its global inverse increments. -/
theorem not_summable_of_physical_moves {a q : E} (s : ℕ → Stage {a} univ)
    (hq : q ∈ range e) (visits : LateFrontier s q) (N : ℕ)
    {F : ℕ → Finset E} {κ : ℕ → ℝ}
    (moves : ∀ k ≥ N, Nonempty (BingProtectedPhysicalMoves.Move (s k) (s (k+1)) (F k) (κ k)))
    (β : ℕ → ℝ) (di : ∀ k y, dist ((s k).chart.symm y) ((s (k+1)).chart.symm y) ≤ β k) :
    ¬ Summable β := by
  apply not_summable_of_frozen_inverse s hq visits N _ β di
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    obtain ⟨m⟩ := moves k hk
    exact (m.inverse_boundary hq).trans ih

/-- Pointwise convergence of the inverse chart at the tested physical point
identifies its late inverse-sphere visits exactly. The witnesses in the
sphere may change on every visit. -/
theorem lateInverseSphere_iff_mem_of_tendsto {a q v : E} (s : ℕ → Stage {a} univ)
    (hi : Tendsto (fun n => (s n).chart.symm q) atTop (𝓝 v)) :
    LateInverseSphere s q ↔ v ∈ sphere (0:E) 1 := by
  let S := sphere (0:E) 1
  have ne : S.Nonempty := NormedSpace.sphere_nonempty.mpr (by norm_num)
  have cl : IsClosed S := isClosed_sphere
  have gap : Tendsto (fun n => infDist ((s n).chart.symm q) S) atTop (𝓝 (infDist v S)) :=
    (continuous_infDist_pt S).continuousAt.tendsto.comp hi
  constructor
  · intro late
    by_contra hv
    have pos : 0 < infDist v S := (cl.notMem_iff_infDist_pos ne).mp hv
    obtain ⟨b,hb,bl⟩ := exists_between pos
    obtain ⟨N,hN⟩ := eventually_atTop.mp (gap.eventually (lt_mem_nhds bl))
    obtain ⟨n,hn,small⟩ := late N b hb
    exact (lt_asymm (hN n hn) small)
  · intro hv N ε hε
    rw [infDist_zero_of_mem hv] at gap
    obtain ⟨K,hK⟩ := eventually_atTop.mp (gap.eventually (gt_mem_nhds hε))
    exact ⟨max K N,le_max_right ..,hK _ (le_max_left ..)⟩

/-- A countable original boundary test set is available in the prescribed
embedding. Its density involves only the original sphere and map. -/
theorem exists_dense_original_sequence :
    ∃ d : ℕ → E, (∀ n, d n ∈ range e) ∧ range e ⊆ closure (range d) := by
  have : Nonempty S2 := (NormedSpace.sphere_nonempty.mpr
    (show 0 ≤ (1:ℝ) by norm_num) : (sphere (0:E) 1).Nonempty).to_subtype
  obtain ⟨u,hu⟩ := TopologicalSpace.exists_dense_seq S2
  let d (n : ℕ) := e (u n)
  refine ⟨d,fun n => mem_range_self (u n),?_⟩
  rintro _ ⟨p,rfl⟩
  have incl : range u ⊆ e ⁻¹' closure (range d) := by
    rintro _ ⟨n,rfl⟩
    exact subset_closure (mem_range_self n)
  exact closure_minimal incl (isClosed_closure.preimage e.continuous) (hu p)

/-- A single actual nested chain with two summable bounds and arbitrarily
late inverse-sphere visits on a dense part of the original boundary has
the four required original images. The limiting homeomorphism and its
tail bounds belong to that same chain. No fixed source label, global
inverse-gain step, or independent boundary map is required. -/
theorem original_four_images_of_dense_inverse {a : E} {s : ℕ → Stage {a} univ}
    {α β : ℕ → ℝ} (sa : Summable α) (sb : Summable β)
    (nested : ∀ n, (s n).carrier ⊆ (s (n+1)).carrier)
    (df : ∀ n x, dist ((s n).chart x) ((s (n+1)).chart x) ≤ α n)
    (di : ∀ n y, dist ((s n).chart.symm y) ((s (n+1)).chart.symm y) ≤ β n)
    {D : Set E} (dense : range e ⊆ closure D)
    (visits : ∀ q ∈ D, LateInverseSphere s q) :
    ∃ H : E ≃ₜ E, TendstoUniformly (fun n => (s n).chart) H atTop ∧
      TendstoUniformly (fun n => (s n).chart.symm) H.symm atTop ∧
      (∀ n x, dist ((s n).chart x) (H x) ≤ ∑' k, α (n+k)) ∧
      (∀ n y, dist ((s n).chart.symm y) (H.symm y) ≤ ∑' k, β (n+k)) ∧
      H '' closedBall (0:E) 1 = euclideanTile ∧
      H '' sphere (0:E) 1 = range e ∧
      let Φ := planeEuclideanHomeomorph.trans H.symm
      Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  obtain ⟨H,hF,hI,fw,iv,solid,inside⟩ := limit_of_control sa sb nested df di
  have onD : D ⊆ H '' sphere (0:E) 1 := by
    intro q hq
    exact ⟨H.symm q,(lateInverseSphere_iff_mem_of_tendsto s (hI.tendsto_at q)).mp
      (visits q hq),H.apply_symm_apply q⟩
  have boundary : range e ⊆ H '' sphere (0:E) 1 :=
    dense.trans (closure_minimal onD (H.isClosedMap _ isClosed_sphere))
  have body := tile_of_boundary_covered H inside (boundary.trans (image_mono sphere_subset_closedBall))
  have shell : H '' sphere (0:E) 1 = range e := by
    calc
      H '' sphere (0:E) 1 = H '' frontier (closedBall (0:E) 1) :=
        congrArg (fun T : Set E => H '' T) (frontier_closedBall (0:E) one_ne_zero).symm
      _ = frontier (H '' closedBall (0:E) 1) := H.image_frontier _
      _ = range e := (congrArg frontier body).trans boundaryEmbedding_range_eq_frontier.symm
  have hb := @TopologicalSpace.isTopologicalBasis_opens E _
  exact ⟨H,hF,hI,fw,iv,body,shell,original_four_images hb H solid inside
    ((hits_iff_tile hb H solid inside).mpr body)⟩

end RauzyN4.BingInverseTailDebt
