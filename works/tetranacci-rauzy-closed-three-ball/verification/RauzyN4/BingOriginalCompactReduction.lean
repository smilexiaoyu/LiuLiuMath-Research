import RauzyN4.BingForwardTileLimit
import RauzyN4.BingCompactNoncollapse

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingOriginalCompactReduction
open BingOriginalSphereRetraction BingActualPairedStage BingHereditarySchedule
open BingForwardTileLimit BingInverseTailDebt BingCompactNoncollapse BingOuterMeshCriterion
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification TetranacciFixedWord

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

def rate (n : ℕ) : ℝ := (1/2:ℝ)^n

def sampleBatch (d : ℕ → E) (n : ℕ) : Finset E := (Finset.range (n+1)).image d

/-- A forward exhaustion of the literal original tile, with the two
coordinates of each dense test attached to the same actual sphere label. -/
structure OriginalChain where
  anchor : E
  seed : Stage {anchor} univ
  sample : ℕ → E
  onBoundary : ∀ j, sample j ∈ range e
  dense : range e ⊆ closure (range sample)
  canonical : ∀ j, sample j = (BingOriginalDenseMarks.mark j : E)
  radius : ℝ
  radius_pos : 0 < radius
  encloses : euclideanTile ⊆ ball (0:E) radius
  actual : Chain seed (sampleBatch sample) (fun n => ((ball (0:E) radius)ᶜ ∪ ∅) ∪ (thickening (rate n) (range e))ᶜ) rate rate
    (fun n _ => rate n) (fun n _ => rate n)
  limit : E → E
  continuous : Continuous limit
  uniform : TendstoUniformly (fun n => (actual.stage n).chart) limit atTop
  tail : ∀ n x, dist ((actual.stage n).chart x) (limit x) ≤ ∑' k, rate (n+k)
  body : limit '' closedBall (0:E) 1 = euclideanTile
  boundary : range e ⊆ limit '' sphere (0:E) 1
  exhaustion : closure (⋃ n, (actual.stage n).carrier) = euclideanTile
  paired : ∀ j n, j ≤ n → ∃ p : S2,
    dist (sample j) ((actual.stage (n+1)).chart p.val) < rate n ∧
    dist ((actual.stage (n+1)).chart.symm (sample j)) p.val < rate n
  fixedOutside : ∀ n, EqOn (actual.stage n).chart.symm (actual.stage 0).chart.symm (closedBall (0:E) radius)ᶜ

theorem original_chain_exists : Nonempty OriginalChain := by
  obtain ⟨a,ha⟩ := euclideanInside_isConnected.nonempty
  obtain ⟨f⟩ := BingRenewableFace.original_face_seed ha
  let d (j : ℕ) : E := BingOriginalDenseMarks.mark j
  have bd (j : ℕ) : d j ∈ range e := mem_range_self (BingOriginalDenseMarks.sphereParameter j)
  have dense : range e ⊆ closure (range d) :=
    BingActualFixedWordThreeColor.fixedWordBoundary_eq_embedding_range.symm.subset.trans
      BingOriginalDenseMarks.fixedWordBoundary_eq_closure_range_mark.subset
  obtain ⟨R,hR,cover⟩ := euclideanTile_isCompact.isBounded.subset_ball_lt 0 (0:E)
  have pos (n : ℕ) : 0 < rate n := by dsimp [rate]; positivity
  have summ : Summable rate := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have lim : Tendsto rate atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨C,F,cont,uniform,tail,body,surf,unionD,pair,_,fix,_⟩ :=
    dense_paired_tail f.s d bd (ball (0:E) R) isOpen_ball cover ∅ isClosed_empty
      (empty_subset _) (fun _ => notMem_empty _) rate rate pos pos summ lim
  refine ⟨⟨a,f.s,d,bd,dense,(fun _ => rfl),R,hR,cover,C,F,cont,uniform,tail,body,surf,unionD,pair,?_⟩⟩
  intro n y hy
  have out : y ∉ ball (0:E) R := fun hb => hy (ball_subset_closedBall hb)
  exact (fix n out).trans (fix 0 out).symm

theorem OriginalChain.proper_surjective (C : OriginalChain) : Function.Surjective C.limit ∧ IsProperMap C.limit :=
  (localized_forward_limit (fun n => (C.actual.stage n).chart)
    (isCompact_closedBall _ _) C.fixedOutside C.uniform).2.2

/-- Every fiber of this very map has neighborhoods bounded by genuine
ambient spheres coming from the actual stages. -/
theorem OriginalChain.fiber_basis (C : OriginalChain) (q : E) :
    (C.limit ⁻¹' {q}).Nonempty ∧ IsCompact (C.limit ⁻¹' {q}) ∧
      ∀ (U : Set E), IsOpen U → C.limit ⁻¹' {q} ⊆ U → ∀ σ > 0, ∃ r > 0, r < σ ∧
        ∀ᶠ n in atTop, C.limit ⁻¹' {q} ⊆ (C.actual.stage n).chart ⁻¹' ball q r ∧
          (C.actual.stage n).chart ⁻¹' closedBall q r ⊆ U ∧
          ∃ J : E ≃ₜ E, J '' ball (0:E) 1 = (C.actual.stage n).chart ⁻¹' ball q r ∧
            J '' closedBall (0:E) 1 = (C.actual.stage n).chart ⁻¹' closedBall q r :=
  compact_fiber_ball_basis _ (isCompact_closedBall _ _) C.fixedOutside C.uniform q

/-- A uniform finite cap on all inverse displacements follows already from
localization. Summability requires further geometry. -/
theorem OriginalChain.bounded_inverse_family (C : OriginalChain) :
    ∃ B > 0, ∀ n m y, dist ((C.actual.stage n).chart.symm y) ((C.actual.stage m).chart.symm y) < B := by
  let G := fun n => (C.actual.stage n).chart
  let K := closedBall (0:E) C.radius
  have hK : IsCompact K := isCompact_closedBall _ _
  have source := (G 0).isCompact_preimage.mpr hK
  obtain ⟨r,hr,ball⟩ := source.isBounded.subset_ball_lt 0 (0:E)
  obtain ⟨_,holds⟩ := finite_localization G K C.fixedOutside
  have bound (n : ℕ) (y : E) (hy : y ∈ K) : dist ((G n).symm y) 0 < r :=
    ball ((holds n _).mp (by simpa only [Homeomorph.apply_symm_apply] using hy))
  refine ⟨2*r,by positivity,?_⟩
  intro n m y
  by_cases hy : y ∈ K
  · exact (dist_triangle_right _ _ (0:E)).trans_lt (by linarith [bound n y hy,bound m y hy])
  · rw [C.fixedOutside n hy,C.fixedOutside m hy,dist_self]
    positivity

/-- For the intrinsic original ball, injectivity need only be proved on
the standard closed ball. The forward image and all domain identifications
are already supplied by the unconditional original construction. -/
theorem OriginalChain.intrinsic_ball_of_injOn (C : OriginalChain)
    (inj : InjOn C.limit (closedBall (0:E) 1)) :
    Nonempty (↥(closure (range projectedPrefix)) ≃ₜ ↥(closedBall (0:E) 1)) := by
  let B := closedBall (0:E) 1
  let f : B → euclideanTile := fun x => ⟨C.limit x, C.body.subset (mem_image_of_mem _ x.property)⟩
  have cf : Continuous f := (C.continuous.comp continuous_subtype_val).subtype_mk _
  have bij : Function.Bijective f := by
    constructor
    · intro x y eq
      exact Subtype.ext (inj x.property y.property (congrArg Subtype.val eq))
    · rintro ⟨y,hy⟩
      obtain ⟨x,hx,eq⟩ := C.body.symm.subset hy
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩
  let : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) 1)
  let H := IsHomeomorph.homeomorph f (isHomeomorph_iff_continuous_bijective.mpr ⟨cf,bij⟩)
  rw [closure_projectedPrefixes_eq_planeTile]
  exact ⟨(planeEuclideanHomeomorph.image (planeTranslate 0)).trans H.symm⟩

/-- The ambient obligation can equivalently be paid by two geometric
budgets on a common subsequence of the constructed charts. -/
theorem OriginalChain.injOn_iff_paid (C : OriginalChain) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    InjOn C.limit ((C.actual.stage 0).chart ⁻¹' closedBall (0:E) C.radius) ↔
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ k x, dist ((C.actual.stage (φ k)).chart x) ((C.actual.stage (φ (k+1))).chart x) < A*rate k) ∧
      ∀ k y, dist ((C.actual.stage (φ k)).chart.symm y) ((C.actual.stage (φ (k+1))).chart.symm y) < B*rate k :=
  compact_injective_iff_geometric_subsequence _ (isCompact_closedBall _ _) C.fixedOutside C.uniform hA hB

theorem OriginalChain.ambient_four_of_injOn (C : OriginalChain)
    (inj : InjOn C.limit ((C.actual.stage 0).chart ⁻¹' closedBall (0:E) C.radius)) :
    ∃ H : E ≃ₜ E, (H : E → E) = C.limit ∧
      TendstoUniformly (fun n => (C.actual.stage n).chart.symm) H.symm atTop ∧
      let Φ := planeEuclideanHomeomorph.trans H.symm
      Φ '' closure (range projectedPrefix) = closedBall (0:E) 1 ∧
      Φ '' frontier (closure (range projectedPrefix)) = sphere (0:E) 1 ∧
      Φ '' interior (closure (range projectedPrefix)) = ball (0:E) 1 ∧
      Φ '' (closure (range projectedPrefix))ᶜ = (closedBall (0:E) 1)ᶜ := by
  obtain ⟨H,eq,_,_,_,inv⟩ :=
    ambient_limit_of_compact_injective (fun n => (C.actual.stage n).chart) (isCompact_closedBall _ _)
      C.fixedOutside C.uniform inj
  have body : H '' closedBall (0:E) 1 = euclideanTile := eq.symm ▸ C.body
  have hd := body.trans C.exhaustion.symm
  have hb := @TopologicalSpace.isTopologicalBasis_opens E _
  exact ⟨H,eq,inv,original_four_images hb H hd body.subset ((hits_iff_tile hb H hd body.subset).mpr body)⟩

end RauzyN4.BingOriginalCompactReduction
