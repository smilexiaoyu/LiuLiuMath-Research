import RauzyN4.BingInteriorCoreSchedule
import RauzyN4.BingOriginalCompactReduction
import RauzyN4.BingExteriorStability

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingInteriorCoreOriginal
open BingOriginalSphereRetraction BingActualPairedStage BingInteriorCoreSchedule BingOriginalCompactReduction
open BingProtectedPhysicalMoves BingHereditarySchedule BingForwardTileLimit BingStableLimitPatch
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Every successive pair of actual charts agrees on this closed source
core, whose radii exhaust the open unit ball. -/
def FixedInteriorCores (C : OriginalChain) : Prop :=
  ∀ n, EqOn (C.actual.stage (n+1)).chart (C.actual.stage n).chart
    (closedBall (0:E) (1-rate n))

/-- Construct a single original chain with both exterior protection and
the increasing interior source cores. All dense paired visits, whole-tile
gaps and forward tail estimates hold on this very chain. -/
theorem original_chain_with_fixed_cores : ∃ C : OriginalChain, FixedInteriorCores C := by
  classical
  obtain ⟨B⟩ := original_chain_exists
  let Q := sampleBatch B.sample
  let Z (n : ℕ) := ((ball (0:E) B.radius)ᶜ ∪ ∅) ∪ (thickening (rate n) (range e))ᶜ
  let S (n : ℕ) := closedBall (0:E) (1-rate n)
  let acc (n : ℕ) (_ : ↥(Q n)) := rate n
  have pos (n : ℕ) : 0 < rate n := by dsimp [rate]; positivity
  have summ : Summable rate := summable_geometric_two
  have lim : Tendsto rate atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have bd (n : ℕ) : (Q n : Set E) ⊆ range e := by
    intro q hq
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hq
    exact B.onBoundary j
  have sep (n : ℕ) : Disjoint (Q n : Set E) (Z n) := by
    apply disjoint_left.mpr
    intro q hq hz
    have orig := bd n hq
    obtain (ext | he) | far := hz
    · exact ext (B.encloses (euclideanTile_isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset orig)))
    · exact he
    · exact far (mem_thickening_iff.mpr ⟨q,orig,by simpa only [dist_self] using pos n⟩)
  obtain ⟨C,held⟩ := build_with_cores B.seed Q bd Z
    (fun _ => (isOpen_ball.isClosed_compl.union isClosed_empty).union isOpen_thickening.isClosed_compl)
    sep S (fun _ => isClosed_closedBall) (fun n => closedBall_subset_ball (sub_lt_self _ (pos n)))
    rate rate pos pos acc acc (fun n _ => pos n) (fun n _ => pos n)
  obtain ⟨F,hF,uniform,tail,body,surf,exhaus⟩ := continuous_tile_image C summ lim
  have paired (j n : ℕ) (hj : j ≤ n) : ∃ p : S2,
      dist (B.sample j) ((C.stage (n+1)).chart p.val) < rate n ∧
      dist ((C.stage (n+1)).chart.symm (B.sample j)) p.val < rate n := by
    let i : ↥(Q n) := ⟨B.sample j, Finset.mem_image_of_mem B.sample (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))⟩
    exact ⟨(C.step n).label i,(C.step n).meets i⟩
  have outer (n : ℕ) : EqOn (C.stage n).chart.symm (C.stage 0).chart.symm (closedBall (0:E) B.radius)ᶜ := by
    induction n with
    | zero => exact fun _ _ => rfl
    | succ n ih =>
      intro y hy
      have hyb : y ∉ ball (0:E) B.radius := fun hb => hy (ball_subset_closedBall hb)
      have outside : y ∉ euclideanInside := fun h =>
        hyb (B.encloses (interior_subset (euclideanInside_eq_interior ▸ h)))
      let b := C.step n
      have left := b.corrected.protectedInverse (Or.inl (Or.inl hyb) : y ∈ Z n)
      have phys : b.middle.chart.symm y = (C.stage n).chart.symm y := by
        rw [b.move.chart]
        change (C.stage n).chart.symm (b.move.physical.symm y) = _
        exact congrArg (C.stage n).chart.symm (b.move.physical.symm_apply_eq.mpr
          (show y = b.move.physical y from (b.move.exterior outside).symm))
      exact left.trans (phys.trans (ih hy))
  let O : OriginalChain := { B with
    actual := C
    limit := F
    continuous := hF
    uniform := uniform
    tail := tail
    body := body
    boundary := surf
    exhaustion := exhaus
    paired := paired
    fixedOutside := outer }
  exact ⟨O,held⟩

/-- Every specified point of the open unit ball has an open ball in which
the entire forward chart is eventually exactly equal to one finite chart. -/
theorem interior_patch (C : OriginalChain) (held : FixedInteriorCores C)
    {x : E} (hx : x ∈ ball (0:E) 1) :
    ∃ ρ : ℝ, dist x 0 < ρ ∧ ρ < 1 ∧ ∃ N : ℕ, ∀ n ≥ N,
      EqOn (C.actual.stage n).chart (C.actual.stage N).chart (ball (0:E) ρ) := by
  obtain ⟨ρ,hxρ,hρ⟩ := exists_between (mem_ball.mp hx)
  have lim : Tendsto rate atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := eventually_atTop.mp (lim.eventually (gt_mem_nhds (sub_pos.mpr hρ)))
  refine ⟨ρ,hxρ,hρ,N,?_⟩
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact fun _ _ => rfl
  | succ k hk ih =>
    have lecore : ball (0:E) ρ ⊆ closedBall (0:E) (1-rate k) := by
      apply ball_subset_closedBall.trans (closedBall_subset_closedBall ?_)
      linarith only [hN k hk]
    exact ((held k).mono lecore).trans ih

/-- No other point anywhere in ambient space shares the image of an
interior source point. -/
theorem interior_fiber (C : OriginalChain) (held : FixedInteriorCores C)
    {x : E} (hx : x ∈ ball (0:E) 1) : C.limit ⁻¹' {C.limit x} = {x} := by
  obtain ⟨ρ,hxρ,_,N,fix⟩ := interior_patch C held hx
  obtain ⟨_,equal,single⟩ := stable_forward_patch (fun n => (C.actual.stage n).chart) C.uniform
    (V := ball (0:E) ρ) isOpen_ball N fix
  have eq : C.limit x = (C.actual.stage N).chart x := equal (mem_ball.mpr hxρ)
  have h := single ((C.actual.stage N).chart x) (mem_image_of_mem _ (mem_ball.mpr hxρ))
  simpa only [eq,(C.actual.stage N).chart.symm_apply_apply] using h

/-- The restriction of the same limit map to the open source ball is an
open embedding. The proof uses actual local stabilization to show openness
of the image of every open subset. -/
theorem interior_open_embedding (C : OriginalChain) (held : FixedInteriorCores C) :
    Topology.IsOpenEmbedding (fun x : ball (0:E) 1 => C.limit x.val) := by
  have openImage (U : Set E) (hU : IsOpen U) (inU : U ⊆ ball (0:E) 1) :
      IsOpen (C.limit '' U) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨ρ,hxρ,_,N,fix⟩ := interior_patch C held (inU hx)
    obtain ⟨_,equal,_⟩ := stable_forward_patch (fun n => (C.actual.stage n).chart) C.uniform
      (V := ball (0:E) ρ) isOpen_ball N fix
    let W := U ∩ ball (0:E) ρ
    have eq : C.limit '' W = (C.actual.stage N).chart '' W := (equal.mono inter_subset_right).image_eq
    have op : IsOpen (C.limit '' W) := eq.symm ▸ (C.actual.stage N).chart.isOpenMap W (hU.inter isOpen_ball)
    exact mem_of_superset (op.mem_nhds (mem_image_of_mem _ ⟨hx,mem_ball.mpr hxρ⟩)) (image_mono inter_subset_left)
  apply Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (C.continuous.comp continuous_subtype_val)
  · intro x z eq
    have hz : z.val ∈ C.limit ⁻¹' ({C.limit x.val}:Set E) := eq.symm
    rw [interior_fiber C held x.property] at hz
    exact Subtype.ext (mem_singleton_iff.mp hz).symm
  · intro U hu
    rw [image_comp]
    exact openImage _ (isOpen_ball.isOpenEmbedding_subtypeVal.isOpenMap _ hu) (by
      rintro _ ⟨x,_,rfl⟩
      exact x.property)

/-- The open source ball gives a dense open subset of the original
interior. Its complement inside the tile is exactly the finite-stage
limit image of the source sphere. -/
theorem source_sphere_complement (C : OriginalChain) (held : FixedInteriorCores C) :
    IsOpen (C.limit '' ball (0:E) 1) ∧ C.limit '' ball (0:E) 1 ⊆ euclideanInside ∧
      closure (C.limit '' ball (0:E) 1) = euclideanTile ∧
      C.limit '' sphere (0:E) 1 = euclideanTile \ (C.limit '' ball (0:E) 1) := by
  let U := C.limit '' ball (0:E) 1
  have op : IsOpen U := by
    have e := (interior_open_embedding C held).isOpen_range
    change IsOpen (range (C.limit ∘ (Subtype.val : ball (0:E) 1 → E))) at e
    rwa [range_comp,Subtype.range_coe] at e
  have sub : U ⊆ euclideanTile := (image_mono ball_subset_closedBall).trans C.body.subset
  refine ⟨op,euclideanInside_eq_interior.symm ▸ interior_maximal sub op,?_,?_⟩
  · change closure U = euclideanTile
    apply Subset.antisymm (closure_minimal sub euclideanTile_isClosed)
    rw [← C.body,← closure_ball (0:E) one_ne_zero]
    exact image_closure_subset_closure_image C.continuous
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      refine ⟨C.body.subset (mem_image_of_mem _ (sphere_subset_closedBall hx)),?_⟩
      rintro ⟨z,hz,eq⟩
      have h : x ∈ C.limit ⁻¹' ({C.limit z}:Set E) := eq.symm
      rw [interior_fiber C held hz] at h
      exact disjoint_left.mp sphere_disjoint_ball hx ((mem_singleton_iff.mp h).symm ▸ hz)
    · rintro y ⟨hy,hu⟩
      obtain ⟨x,hx,rfl⟩ := C.body.symm.subset hy
      exact ⟨x,closedBall_sdiff_ball.subset ⟨hx,fun hb => hu (mem_image_of_mem _ hb)⟩,rfl⟩

/-- All possible identifications internal to the standard closed ball are
now among source sphere points. No two points, one of them in the open
ball, can be identified. -/
theorem intrinsic_injective_iff_sphere (C : OriginalChain) (held : FixedInteriorCores C) :
    InjOn C.limit (closedBall (0:E) 1) ↔ InjOn C.limit (sphere (0:E) 1) := by
  refine ⟨fun h => h.mono sphere_subset_closedBall,?_⟩
  intro hs x hx z hz eq
  by_cases xb : x ∈ ball (0:E) 1
  · have h : z ∈ C.limit ⁻¹' ({C.limit x}:Set E) := eq.symm
    rw [interior_fiber C held xb] at h
    exact (mem_singleton_iff.mp h).symm
  by_cases zb : z ∈ ball (0:E) 1
  · have h : x ∈ C.limit ⁻¹' ({C.limit z}:Set E) := eq
    rw [interior_fiber C held zb] at h
    exact mem_singleton_iff.mp h
  exact hs (closedBall_sdiff_ball.subset ⟨hx,xb⟩) (closedBall_sdiff_ball.subset ⟨hz,zb⟩) eq

/-- One actual original construction simultaneously has interior stable
charts, singleton fibers on the original exterior, a dense original
inner ball, and a residual sphere-only intrinsic injectivity obligation. -/
theorem original_with_interior_and_exterior :
    ∃ C : OriginalChain, FixedInteriorCores C ∧
      Topology.IsOpenEmbedding (fun x : ball (0:E) 1 => C.limit x.val) ∧
      (∀ x ∈ ball (0:E) 1, C.limit ⁻¹' {C.limit x} = {x}) ∧
      (∀ y ∈ euclideanOutside, ∃ x, C.limit ⁻¹' {y} = {x}) ∧
      closure (C.limit '' ball (0:E) 1) = euclideanTile ∧
      C.limit '' sphere (0:E) 1 = euclideanTile \ (C.limit '' ball (0:E) 1) ∧
      (InjOn C.limit (closedBall (0:E) 1) ↔ InjOn C.limit (sphere (0:E) 1)) := by
  obtain ⟨C,held⟩ := original_chain_with_fixed_cores
  obtain ⟨_,_,dense,shell⟩ := source_sphere_complement C held
  refine ⟨C,held,interior_open_embedding C held,fun _ hx => interior_fiber C held hx,?_,
    dense,shell,intrinsic_injective_iff_sphere C held⟩
  intro y hy
  obtain ⟨V,N,_,hv,_,_,_,_,single⟩ := BingExteriorStability.original_exterior_singleton C hy
  exact ⟨_,single y hv⟩

end RauzyN4.BingInteriorCoreOriginal
