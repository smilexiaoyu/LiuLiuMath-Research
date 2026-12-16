import RauzyN4.R148ActualNormalizedLimit
import RauzyN4.BingPhysicalColouredTileTransport

/-! Actual Euclidean approximating bodies, anchors, and convergence for all
colours and integer placements, uniformly over both depth indices. -/

noncomputable section
open Set Filter Topology Metric

namespace RauzyN4.R148PhysicalNormalizedLimits

open R148NormalizedMacroRecursion R148NormalizedMacroLimit BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

private def rawCoordinates : R4 →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun x i := (P x) i.castSucc
  map_add' x y := by funext i; exact congrFun (P_add x y) i.castSucc
  map_smul' r x := by funext i; exact congrFun (P_smul r x) i.castSucc

/-- The given three-coordinate map extended to all four-coordinate vectors. -/
def euclideanProjection : R4 →L[ℝ] E3 :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    rawCoordinates.toContinuousLinearMap

theorem euclideanProjection_apply (x : R4) : euclideanProjection x = BingPhysicalColouredTileTransport.toEuclidean x := rfl

theorem euclideanProjection_lipschitz : LipschitzWith ‖euclideanProjection‖₊ BingPhysicalColouredTileTransport.toEuclidean :=
  euclideanProjection.lipschitz

def coordinateBound : ℝ := 1 + ‖euclideanProjection‖

theorem coordinateBound_pos : 0 < coordinateBound := by unfold coordinateBound; positivity

theorem euclidean_dist (x y : R4) :
    dist (BingPhysicalColouredTileTransport.toEuclidean x) (BingPhysicalColouredTileTransport.toEuclidean y) ≤ coordinateBound * dist x y := by
  refine (euclideanProjection_lipschitz.dist_le_mul x y).trans ?_
  apply mul_le_mul_of_nonneg_right _ dist_nonneg
  change ‖euclideanProjection‖ ≤ 1 + ‖euclideanProjection‖
  linarith

def physicalNormalized (s : MacroAddress) (n j : ℕ) : Set E3 :=
  BingPhysicalColouredTileTransport.toEuclidean '' ((H^[j]) '' normalized s n)

def physicalTarget (s : MacroAddress) (j : ℕ) : Set E3 :=
  BingPhysicalColouredTileTransport.toEuclidean '' ((H^[j]) '' target s)

def physicalAnchor (s : MacroAddress) (j : ℕ) : E3 :=
  BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) (P (latticeVec s.1)))

theorem target_on_plane (s : MacroAddress) : target s ⊆ stablePlane := by
  rintro _ ⟨w,hw,rfl⟩
  change total (P (latticeVec s.1) + w) = 0
  rw [total_add,total_P,zero_add]
  exact originalTile_subset_plane (Coloured.tile_subset _ hw)

theorem target_compact (s : MacroAddress) : IsCompact (target s) :=
  (Coloured.tile_compact s.2).image (continuous_const.add continuous_id)

theorem physicalNormalized_compact (s : MacroAddress) (n j : ℕ) : IsCompact (physicalNormalized s n j) :=
  ((normalized_compact s n).image (continuous_H.iterate j)).image euclideanProjection.continuous

theorem physicalTarget_compact (s : MacroAddress) (j : ℕ) : IsCompact (physicalTarget s j) :=
  ((target_compact s).image (continuous_H.iterate j)).image euclideanProjection.continuous

theorem physicalNormalized_nonempty (s : MacroAddress) (n j : ℕ) : (physicalNormalized s n j).Nonempty :=
  ((normalized_nonempty s n).image _).image _

theorem physicalTarget_zero_root (i : Fin 4) :
    physicalTarget (0,i) 0 = BingPhysicalColouredTileTransport.toEuclidean '' Coloured.tile i := by
  unfold physicalTarget
  rw [target_zeroRoot]
  change BingPhysicalColouredTileTransport.toEuclidean '' (id '' Coloured.tile i) = _
  rw [Set.image_id]

theorem physical_normalized_anchor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : MacroAddress) (j n : ℕ) (x : E3),
      x ∈ physicalNormalized s n j →
      dist x (physicalAnchor s j) ≤ coordinateBound * C * (1/9 : ℝ)^(j/16) := by
  obtain ⟨C,hC,bound⟩ := normalized_anchor_bound
  refine ⟨C,hC,?_⟩
  rintro s j n _ ⟨x,hx,rfl⟩
  calc
    dist (BingPhysicalColouredTileTransport.toEuclidean x) (physicalAnchor s j) ≤
        coordinateBound * dist x ((H^[j]) (P (latticeVec s.1))) := euclidean_dist _ _
    _ ≤ coordinateBound * ((1/9 : ℝ)^(j/16)*C) :=
      mul_le_mul_of_nonneg_left (bound s j n x hx) coordinateBound_pos.le
    _ = _ := by ring

theorem stable_euclidean_dist {x y : R4} (hx : x ∈ stablePlane) (hy : y ∈ stablePlane) (j : ℕ) :
    dist (BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) x)) (BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) y)) ≤
      coordinateBound * (1/9 : ℝ)^(j/16) * (residualBound * dist x y) := by
  have base : dist ((H^[j]) x) ((H^[j]) y) ≤
      (1/9 : ℝ)^(j/16) * (residualBound * dist x y) := by
    rw [dist_eq_norm,← iterate_sub,dist_eq_norm]
    exact iterate_stable_bound (stable_difference hx hy) j
  exact (euclidean_dist _ _).trans ((mul_le_mul_of_nonneg_left base coordinateBound_pos.le).trans_eq (by ring))

theorem physical_target_anchor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : MacroAddress) (j : ℕ) (x : E3), x ∈ physicalTarget s j →
      dist x (physicalAnchor s j) ≤ coordinateBound * C * (1/9 : ℝ)^(j/16) := by
  obtain ⟨R,hR,hbound⟩ := originalTile_isCompact.isBounded.exists_pos_norm_le
  refine ⟨residualBound*R,mul_pos residualBound_pos hR,?_⟩
  rintro s j _ ⟨_,⟨_,⟨v,hv,rfl⟩,rfl⟩,rfl⟩
  let a := P (latticeVec s.1)
  have pa : a ∈ stablePlane := total_P _
  have pav : a+v ∈ stablePlane := target_on_plane s ⟨v,hv,rfl⟩
  have dis : dist (a+v) a = ‖v‖ := by rw [dist_eq_norm]; congr 1; abel
  have pos : 0 ≤ coordinateBound * (1/9 : ℝ)^(j/16) := mul_nonneg coordinateBound_pos.le (by positivity)
  have ht := hbound v (Coloured.tile_subset _ hv)
  calc
    dist (BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) (a+v))) (physicalAnchor s j) ≤
        coordinateBound * (1/9 : ℝ)^(j/16) * (residualBound * dist (a+v) a) :=
      stable_euclidean_dist pav pa j
    _ ≤ coordinateBound * (1/9 : ℝ)^(j/16) * (residualBound * R) := by
      rw [dis]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht residualBound_pos.le) pos
    _ = _ := by ring

/-- One constant and two independent sixteen-step powers apply to every
translation, colour and depth in both directions of approximation. -/
theorem physical_block_error :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : MacroAddress) (j n : ℕ),
      (∀ x ∈ physicalNormalized s n j, ∃ y ∈ physicalTarget s j,
        dist x y ≤ (1/9 : ℝ)^(j/16) * ((1/9 : ℝ)^(n/16)*D)) ∧
      (∀ y ∈ physicalTarget s j, ∃ x ∈ physicalNormalized s n j,
        dist x y ≤ (1/9 : ℝ)^(j/16) * ((1/9 : ℝ)^(n/16)*D)) := by
  obtain ⟨D,hD,raw⟩ := normalized_block_error
  let E := coordinateBound * residualBound * D
  refine ⟨E,mul_pos (mul_pos coordinateBound_pos residualBound_pos) hD,?_⟩
  intro s j n
  have estimate (x y : R4) (hx : x ∈ normalized s n) (hy : y ∈ target s)
      (near : dist x y ≤ (1/9 : ℝ)^(n/16)*D) :
      dist (BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) x)) (BingPhysicalColouredTileTransport.toEuclidean ((H^[j]) y)) ≤
        (1/9 : ℝ)^(j/16) * ((1/9 : ℝ)^(n/16)*E) := by
    have pos : 0 ≤ coordinateBound * (1/9 : ℝ)^(j/16) := mul_nonneg coordinateBound_pos.le (by positivity)
    calc
      _ ≤ coordinateBound * (1/9 : ℝ)^(j/16) * (residualBound * dist x y) :=
        stable_euclidean_dist (normalized_subset_plane s n hx) (target_on_plane s hy) j
      _ ≤ coordinateBound * (1/9 : ℝ)^(j/16) * (residualBound * ((1/9 : ℝ)^(n/16)*D)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left near residualBound_pos.le) pos
      _ = _ := by dsimp [E]; ring
  constructor
  · rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
    obtain ⟨y,hy,hxy⟩ := (raw s n).1 x hx
    exact ⟨_,⟨_,⟨y,hy,rfl⟩,rfl⟩,estimate x y hx hy hxy⟩
  · rintro _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
    obtain ⟨x,hx,hxy⟩ := (raw s n).2 y hy
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,estimate x y hx hy hxy⟩

theorem physical_uniform_all_levels (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (s : MacroAddress) (j : ℕ),
      (∀ x ∈ physicalNormalized s n j, ∃ y ∈ physicalTarget s j, dist x y < ε) ∧
      (∀ y ∈ physicalTarget s j, ∃ x ∈ physicalNormalized s n j, dist x y < ε) := by
  obtain ⟨D,hD,h⟩ := physical_block_error
  have lim : Tendsto (fun k : ℕ => (1/9 : ℝ)^k * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/9) (by norm_num : (1/9:ℝ) < 1)).mul_const D
  obtain ⟨k,hk⟩ := eventually_atTop.mp
    (lim.eventually (show ∀ᶠ t : ℝ in 𝓝 0, t < ε from Iio_mem_nhds hε))
  refine ⟨16*k,?_⟩
  intro n hn s j
  have factor : (1/9 : ℝ)^(j/16) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have absorb : (1/9 : ℝ)^(j/16) * ((1/9 : ℝ)^(n/16)*D) < ε := by
    refine lt_of_le_of_lt ?_ (hk (n/16) (by omega))
    simpa only [one_mul] using mul_le_mul_of_nonneg_right factor
      (mul_nonneg (by positivity : 0 ≤ (1/9 : ℝ)^(n/16)) hD.le)
  constructor
  · intro x hx
    obtain ⟨y,hy,hd⟩ := (h s j n).1 x hx
    exact ⟨y,hy,hd.trans_lt absorb⟩
  · intro y hy
    obtain ⟨x,hx,hd⟩ := (h s j n).2 y hy
    exact ⟨x,hx,hd.trans_lt absorb⟩

end RauzyN4.R148PhysicalNormalizedLimits
