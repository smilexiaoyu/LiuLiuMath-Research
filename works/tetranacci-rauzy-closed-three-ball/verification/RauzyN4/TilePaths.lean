import RauzyN4.TileConnected
import RauzyN4.RootLocalPaths
import RauzyN4.ExclusiveObserver

/-! Every full original tile cylinder is path connected. These are actual
paths obtained through shrinking complete cylinders, not graph paths alone. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

def affineWord : PairWord → R4 → R4
  | [],x => x
  | a::w,x => digitMap a.2 (affineWord w x)

theorem continuous_affineWord (w : PairWord) : Continuous (affineWord w) := by
  induction w with
  | nil => exact continuous_id
  | cons a w ih =>
    have hd : Continuous (digitMap a.2) := continuous_const.add continuous_H
    exact hd.comp ih

theorem affineWord_code (w : PairWord) (d : Digits) : affineWord w (originalCode d)=originalCode (prefixRight w d) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [affineWord,prefixRight,code_cons,ih,digitMap]

theorem affineWord_mem {x : R4} (hx : x ∈ originalTile) (w : PairWord) : affineWord w x ∈ originalTile := by
  induction w with
  | nil => exact hx
  | cons a w ih => exact binary_step_mem a.2 ih

theorem affineWord_difference (w : PairWord) (x y : R4) : affineWord w x-affineWord w y=(H^[w.length]) (x-y) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [affineWord,affineWord,digitMap_difference,ih,List.length_cons,Function.iterate_succ_apply']

def doubleWord {n : ℕ} (d : Fin n → Bool) : PairWord := List.ofFn (fun k => (d k,d k))
def tileDepthPiece (n : ℕ) (d : Fin n → Bool) : Set R4 := affineWord (doubleWord d) '' originalTile

theorem doubleWord_length {n : ℕ} (d : Fin n → Bool) : (doubleWord d).length=n := List.length_ofFn

theorem doubleWord_succ {n : ℕ} (d : Fin (n+1) → Bool) :
    doubleWord d=(d 0,d 0)::doubleWord (fun k => d k.succ) := by
  simp [doubleWord,List.ofFn_succ]

theorem tileDepthPiece_cover (n : ℕ) {x : R4} (hx : x ∈ originalTile) :
    ∃ d : Fin n → Bool,x ∈ tileDepthPiece n d := by
  induction n generalizing x with
  | zero => exact ⟨Fin.elim0,x,hx,rfl⟩
  | succ n ih =>
    obtain ⟨b,y,hy,hxy⟩ := tileChildren_cover x hx
    obtain ⟨d,z,hz,hdz⟩ := ih hy
    refine ⟨Fin.cases b d,z,hz,?_⟩
    change affineWord (doubleWord (Fin.cases b d)) z=x
    rw [doubleWord_succ]
    change digitMap b (affineWord (doubleWord d) z)=x
    rw [hdz,hxy]

theorem tileDepthPiece_compact (n : ℕ) (d : Fin n → Bool) : IsCompact (tileDepthPiece n d) :=
  originalTile_isCompact.image (continuous_affineWord _)

theorem tileDepthPiece_connected (n : ℕ) (d : Fin n → Bool) : IsConnected (tileDepthPiece n d) :=
  originalTile_isConnected.image _ (continuous_affineWord _).continuousOn

theorem tileDepthPiece_diameter (n : ℕ) (d : Fin (16*n) → Bool) {x y : R4}
    (hx : x ∈ tileDepthPiece (16*n) d) (hy : y ∈ tileDepthPiece (16*n) d) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  obtain ⟨a,ha,rfl⟩ := hx
  obtain ⟨b,hb,rfl⟩ := hy
  rw [dist_eq_norm,affineWord_difference,doubleWord_length]
  exact (H_block_norm n (stable_difference (originalTile_subset_plane ha) (originalTile_subset_plane hb))).trans
    (mul_le_mul_of_nonneg_left (tile_difference_norm ha hb) (by positivity))

def tileRelativePiece (n : ℕ) (d : Fin (16*n) → Bool) : Set originalTile :=
  Subtype.val ⁻¹' tileDepthPiece (16*n) d

theorem tileRelativePiece_image (n : ℕ) (d : Fin (16*n) → Bool) :
    Subtype.val '' tileRelativePiece n d=tileDepthPiece (16*n) d := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · rintro ⟨y,hy,rfl⟩
    exact ⟨⟨affineWord (doubleWord d) y,affineWord_mem hy _⟩,⟨y,hy,rfl⟩,rfl⟩

theorem originalTile_locallyConnectedSpace : LocallyConnectedSpace originalTile := by
  apply locallyConnected_of_small_finite_covers (fun n => Fin (16*n) → Bool) tileRelativePiece
  · intro n d
    exact (tileDepthPiece_compact _ _).isClosed.preimage continuous_subtype_val
  · intro n d
    have h := tileDepthPiece_connected (16*n) d
    rw [← tileRelativePiece_image] at h
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp h.isPreconnected
  · intro n x
    exact tileDepthPiece_cover (16*n) x.property
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    exact ⟨n,fun d x hx y hy => lt_of_le_of_lt (tileDepthPiece_diameter n d hx hy) hn⟩

theorem originalTile_isPathConnected : IsPathConnected originalTile := by
  letI := originalTile_locallyConnectedSpace
  exact Continuum.isPathConnected_of_compact_locallyConnected originalTile_isCompact originalTile_isConnected

theorem affineWord_pathConnected (w : PairWord) : IsPathConnected (affineWord w '' originalTile) :=
  originalTile_isPathConnected.image (continuous_affineWord w)

end RauzyN4
