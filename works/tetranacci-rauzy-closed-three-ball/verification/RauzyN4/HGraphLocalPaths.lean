import RauzyN4.HGraphConnected
import RauzyN4.UniformRootPaths

/-! Complete graph-directed cylinders provide local path connectedness and
uniform original-valued small paths. Only exact finite coverage is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.HConnected
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S)

def wordSet : (n : ℕ) → S → (Fin n → Fin 5) → Set R4
  | 0,s,_ => D.K s
  | n+1,s,w => branchAffine (D.label s (w 0)) ''
      wordSet n (D.target s (w 0)) (fun k => w k.succ)

theorem wordSet_subset (n : ℕ) (s : S) (w : Fin n → Fin 5) : wordSet D n s w ⊆ D.K s := by
  induction n generalizing s with
  | zero => exact subset_rfl
  | succ n ih =>
    rintro x ⟨y,hy,rfl⟩
    exact child_subset D s (w 0) ⟨y,ih _ _ hy,rfl⟩

theorem wordSet_cover (n : ℕ) (s : S) {x : R4} (hx : x ∈ D.K s) :
    ∃ w : Fin n → Fin 5,x ∈ wordSet D n s w := by
  induction n generalizing s x with
  | zero => exact ⟨Fin.elim0,hx⟩
  | succ n ih =>
    obtain ⟨j,y,hy,hxy⟩ := child_cover D s hx
    obtain ⟨w,hw⟩ := ih (D.target s j) hy
    refine ⟨(Fin.cases j w : Fin (n+1) → Fin 5),?_⟩
    change x ∈ branchAffine (D.label s j) '' wordSet D n (D.target s j) w
    exact ⟨y,hw,hxy⟩

theorem wordSet_compact (n : ℕ) (s : S) (w : Fin n → Fin 5) : IsCompact (wordSet D n s w) := by
  induction n generalizing s with
  | zero => exact D.compact s
  | succ n ih => exact (ih _ _).image (continuous_branchAffine _)

theorem wordSet_connected (n : ℕ) (s : S) (w : Fin n → Fin 5) : IsConnected (wordSet D n s w) := by
  induction n generalizing s with
  | zero => exact K_connected D s
  | succ n ih => exact (ih _ _).image _ (continuous_branchAffine _).continuousOn

theorem word_difference (n : ℕ) (s : S) (w : Fin n → Fin 5) {x y : R4}
    (hx : x ∈ wordSet D n s w) (hy : y ∈ wordSet D n s w) :
    ∃ z ∈ stablePlane,‖z‖ ≤ 18 ∧ x-y=(H^[n]) z := by
  induction n generalizing s x y with
  | zero => exact ⟨x-y,stable_difference (D.plane s hx) (D.plane s hy),D.bound s x hx y hy,rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    obtain ⟨z,hz,hbnd,he⟩ := ih _ _ ha hb
    exact ⟨z,hz,hbnd,by rw [branchAffine_difference,he,Function.iterate_succ_apply']⟩

theorem wordSet_diameter (n : ℕ) (s : S) (w : Fin (16*n) → Fin 5) {x y : R4}
    (hx : x ∈ wordSet D (16*n) s w) (hy : y ∈ wordSet D (16*n) s w) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  obtain ⟨z,hz,hb,he⟩ := word_difference D _ _ _ hx hy
  rw [dist_eq_norm,he]
  exact (H_block_norm n hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))

def relativePiece (s : S) (n : ℕ) (w : Fin (16*n) → Fin 5) : Set (D.K s) :=
  Subtype.val ⁻¹' wordSet D (16*n) s w

theorem relativePiece_image (s : S) (n : ℕ) (w : Fin (16*n) → Fin 5) :
    Subtype.val '' relativePiece D s n w=wordSet D (16*n) s w := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x,wordSet_subset D _ _ _ hx⟩,hx,rfl⟩

theorem K_locallyConnectedSpace (s : S) : LocallyConnectedSpace (D.K s) := by
  apply locallyConnected_of_small_finite_covers (fun n => Fin (16*n) → Fin 5) (relativePiece D s)
  · intro n w
    exact (wordSet_compact D _ _ _).isClosed.preimage continuous_subtype_val
  · intro n w
    have h := wordSet_connected D (16*n) s w
    rw [← relativePiece_image] at h
    exact Topology.IsInducing.subtypeVal.isPreconnected_image.mp h.isPreconnected
  · intro n x
    exact wordSet_cover D (16*n) s x.property
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    exact ⟨n,fun w x hx y hy => lt_of_le_of_lt (wordSet_diameter D n s w hx hy) hn⟩

theorem K_pathConnected (s : S) : IsPathConnected (D.K s) := by
  letI := K_locallyConnectedSpace D s
  exact Continuum.isPathConnected_of_compact_locallyConnected (D.compact s) (K_connected D s)

theorem wordSet_pathConnected (n : ℕ) (s : S) (w : Fin n → Fin 5) : IsPathConnected (wordSet D n s w) := by
  induction n generalizing s with
  | zero => exact K_pathConnected D s
  | succ n ih => exact (ih _ _).image (continuous_branchAffine _)

theorem K_small_path_neighborhoods (s : S) :
    ∀ x : D.K s,∀ U ∈ 𝓝 x,∃ V ∈ 𝓝 x,IsPathConnected V ∧ V ⊆ U := by
  apply small_path_neighborhoods_of_finite_covers (fun n => Fin (16*n) → Fin 5) (relativePiece D s)
  · intro n w
    exact (wordSet_compact D _ _ _).isClosed.preimage continuous_subtype_val
  · intro n w
    have h := wordSet_pathConnected D (16*n) s w
    rw [← relativePiece_image] at h
    exact Topology.IsEmbedding.subtypeVal.isPathConnected_iff.mpr h
  · intro n x
    exact wordSet_cover D (16*n) s x.property
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    exact ⟨n,fun w x hx y hy => lt_of_le_of_lt (wordSet_diameter D n s w hx hy) hn⟩

theorem K_locallyPathConnectedSpace (s : S) : LocallyPathConnectedSpace (D.K s) := by
  refine ⟨fun x => ⟨fun U => ?_⟩⟩
  constructor
  · intro hU
    obtain ⟨V,hV,hpath,hsub⟩ := K_small_path_neighborhoods D s x U hU
    exact ⟨V,⟨hV,hpath⟩,hsub⟩
  · rintro ⟨V,⟨hV,_⟩,hsub⟩
    exact Filter.mem_of_superset hV hsub

theorem K_uniform_small_paths (s : S) :
    ∀ ε>0,∃ δ>0,∀ x ∈ D.K s,∀ y ∈ D.K s,dist x y<δ →
      ∃ p : Path x y,∀ t,p t ∈ D.K s ∧ dist (p t) x<ε := by
  letI : CompactSpace (D.K s) := isCompact_iff_compactSpace.mp (D.compact s)
  letI := K_locallyPathConnectedSpace D s
  intro ε hε
  obtain ⟨δ,hδ,hpath⟩ := compact_locallyPathConnected_uniform_paths (X := D.K s) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  obtain ⟨p,hp⟩ := hpath ⟨x,hx⟩ ⟨y,hy⟩ hxy
  exact ⟨p.map continuous_subtype_val,fun t => ⟨(p t).property,hp t⟩⟩

end RauzyN4.HConnected
