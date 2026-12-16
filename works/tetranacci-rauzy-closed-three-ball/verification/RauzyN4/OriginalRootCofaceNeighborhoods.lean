import RauzyN4.OriginalAllLoopData
import RauzyN4.CofaceAllScaleClosure
import RauzyN4.CofaceCover

/-! Positive original coloured-coface neighborhoods at arbitrarily small
scales. They include all original points and all complete carriers, not just
generic points, selected addresses, or finite approximations of a root. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1.RootCovers
open Cofaces Cofaces.Faces
set_option maxHeartbeats 5000000

abbrev Member (r : Fin 12) (n : ℕ) := {c : Cell // c ∈ level r n}

def piece (r : Fin 12) (n : ℕ) (c : Member r n) : Set (rootContact r) :=
  Subtype.val ⁻¹' ((H^[n]) '' placed c.val)

theorem piece_closed (r : Fin 12) (n : ℕ) (c : Member r n) : IsClosed (piece r n c) :=
  ((placed_compact c.val).image (continuous_H.iterate n)).isClosed.preimage continuous_subtype_val

theorem placed_scaled_subset_root (r : Fin 12) (n : ℕ) (c : Member r n) :
    (H^[n]) '' placed c.val ⊆ rootContact r := by
  rintro x ⟨y,hy,rfl⟩
  rw [original_root_all_level_cover]
  exact ⟨y,mem_iUnion₂.mpr ⟨c.val,c.property,hy⟩,rfl⟩

theorem piece_cover (r : Fin 12) (n : ℕ) (x : rootContact r) : ∃ c : Member r n,x ∈ piece r n c := by
  have hx : x.val ∈ (H^[n]) '' carrier (level r n) := by
    exact Eq.mp (congrArg (fun A : Set R4 => x.val ∈ A) (original_root_all_level_cover r n)) x.property
  obtain ⟨y,hy,hxy⟩ := hx
  obtain ⟨c,hc,hy⟩ := mem_iUnion₂.mp hy
  exact ⟨⟨c,hc⟩,y,hy,hxy⟩

theorem placed_difference_bound (c : Cell) {x y : R4} (hx : x ∈ placed c) (hy : y ∈ placed c) :
    ‖x-y‖ ≤ 18 := by
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  have he : x-y=a-b := by
    change proj c.2+a=x at hax
    change proj c.2+b=y at hby
    rw [← hax,← hby]
    abel
  rw [he]
  exact tile_difference_norm (Parents.K_subset_tile c.1 ha) (Parents.K_subset_tile c.1 hb)

theorem piece_diameter (r : Fin 12) (m : ℕ) (c : Member r (16*m))
    {x y : rootContact r} (hx : x ∈ piece r (16*m) c) (hy : y ∈ piece r (16*m) c) :
    dist x y ≤ (1/9:ℝ)^m*18 := by
  obtain ⟨a,ha,hax⟩ := hx
  obtain ⟨b,hb,hby⟩ := hy
  change dist x.val y.val ≤ _
  rw [dist_eq_norm,← hax,← hby,← iterate_sub]
  exact (H_block_norm m (stable_difference (placed_plane c.val ha) (placed_plane c.val hb))).trans
    (mul_le_mul_of_nonneg_left (placed_difference_bound c.val ha hb) (by positivity))

abbrev Label (r : Fin 12) (n : ℕ) := Coface.Label (piece r n)
def openLabel (r : Fin 12) (n : ℕ) (B : Label r n) : Set (rootContact r) := Coface.openSet (piece r n) B.val
def envelope (r : Fin 12) (n : ℕ) (B : Label r n) : Set (rootContact r) := Coface.carrier (piece r n) B.val

theorem open_in_envelope (r : Fin 12) (n : ℕ) (B : Label r n) :
    openLabel r n B ⊆ envelope r n B :=
  Coface.openSet_subset_carrier (piece r n) (piece_cover r n) B.val

theorem envelope_diameter (r : Fin 12) (m : ℕ) (B : Label r (16*m))
    {x y : rootContact r} (hx : x ∈ envelope r (16*m) B) (hy : y ∈ envelope r (16*m) B) :
    dist x y ≤ 36*(1/9:ℝ)^m := by
  have hh := Coface.carrier_diameter (piece r (16*m)) B
    (fun c x hx y hy => piece_diameter r m c hx hy) x hx y hy
  nlinarith only [hh]

def cells (r : Fin 12) (n : ℕ) (B : Label r n) : Cells := B.val.toList.map Subtype.val

theorem cells_mem (r : Fin 12) (n : ℕ) (B : Label r n) (c : Cell) :
    c ∈ cells r n B ↔ ∃ d : Member r n,d ∈ B.val ∧ d.val=c := by
  simp only [cells,List.mem_map,Finset.mem_toList]

theorem cells_nonempty (r : Fin 12) (n : ℕ) (B : Label r n) : cells r n B ≠ [] := by
  obtain ⟨c,hc⟩ := B.property.1
  have hm : c.val ∈ cells r n B := (cells_mem r n B _).mpr ⟨c,hc,rfl⟩
  intro hz
  rw [hz] at hm
  exact List.not_mem_nil hm

theorem cells_recognized (r : Fin 12) (n : ℕ) (B : Label r n) : Faces.Recognized (cells r n B) := by
  have hsub : ∀ c ∈ cells r n B,c ∈ level r n := by
    intro c hc
    obtain ⟨d,hd,rfl⟩ := (cells_mem r n B c).mp hc
    exact d.property
  have hp : (scaledJoint n (cells r n B)).Nonempty := by
    obtain ⟨x,hx⟩ := B.property.2
    refine ⟨x.val,originalTile_subset_plane x.property.1,?_⟩
    intro c hc
    obtain ⟨d,hd,rfl⟩ := (cells_mem r n B c).mp hc
    exact hx d hd
  have hpos : (joint (cells r n B)).Nonempty := by
    rw [scaled_joint_exact n _ (cells_nonempty r n B),image_nonempty] at hp
    exact hp
  exact all_level_cofaces r n _ (cells_nonempty r n B) hsub hpos

theorem envelope_image (r : Fin 12) (n : ℕ) (B : Label r n) :
    Subtype.val '' envelope r n B=(H^[n]) '' carrier (cells r n B) := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,hc,z,hz,hzy⟩ := mem_iUnion₂.mp hy
    exact ⟨z,mem_iUnion₂.mpr ⟨c.val,(cells_mem r n B c.val).mpr ⟨c,hc,rfl⟩,hz⟩,hzy⟩
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,hc,hy⟩ := mem_iUnion₂.mp hy
    obtain ⟨d,hd,rfl⟩ := (cells_mem r n B c).mp hc
    have hr : (H^[n]) y ∈ rootContact r := placed_scaled_subset_root r n d ⟨y,hy,rfl⟩
    exact ⟨⟨_,hr⟩,mem_iUnion₂.mpr ⟨d,hd,y,hy,rfl⟩,rfl⟩

/-- Compactness gives a uniform radius over ALL points of the original root. -/
theorem lebesgue (r : Fin 12) (n : ℕ) : ∃ δ>0,∀ x : rootContact r,
    ∃ B : Label r n,Metric.ball x δ ⊆ openLabel r n B := by
  letI : CompactSpace (rootContact r) := isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  exact Coface.lebesgue_labels (piece r n) (piece_closed r n) (piece_cover r n)

end RauzyN4.Coloured.Common.OriginalLC1.RootCovers
