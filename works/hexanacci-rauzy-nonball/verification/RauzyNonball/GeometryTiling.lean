import RauzyNonball.GeometryCoordinates
import RauzyNonball.GeometryTiles
import RauzyNonball.GeometryIncidence
import Mathlib.Topology.Baire.Lemmas

/-! The cover and the full incidence walk for the literal infinite-address tiles. -/

open scoped BigOperators Topology Pointwise

namespace RauzyNonball.Geometry
open Set Function Metric Filter

noncomputable section
variable {p n : ℕ}

def levelTile (n h : ℕ) (z : Fin n → ℤ) : Set (Plane n) :=
  (H n ^ h) '' pathTile n z

def meshMap (n h m : ℕ) : (Fin n → ℝ) →L[ℝ] Plane n :=
  (H n ^ h).comp ((H n ^ m).comp (project n))

theorem meshMap_norm_tendsto (hn : 0 < n) (h : ℕ) :
    Tendsto (fun m => ‖meshMap n h m‖) atTop (𝓝 0) := by
  have hs := ((summable_norm_H_pow hn).tendsto_atTop_zero.mul_const ‖project n‖).const_mul ‖H n ^ h‖
  apply squeeze_zero (f := fun m => ‖meshMap n h m‖)
    (g := fun m => ‖H n ^ h‖ * (‖H n ^ m‖ * ‖project n‖)) (fun m => (meshMap n h m).opNorm_nonneg)
    (fun m => ?_) (by simpa using hs)
  exact ((H n ^ h).opNorm_comp_le _).trans (mul_le_mul_of_nonneg_left
    ((H n ^ m).opNorm_comp_le _) (norm_nonneg _))

theorem pathTile_locallyFinite (p : ℕ) : LocallyFinite (pathTile (p+1)) := by
  have hn := Nat.succ_pos p
  apply locallyFinite_of_compact_displacements (isCompact_fullTile hn)
  rintro z _ ⟨a,ha,rfl⟩
  exact ⟨ha 0,address (p+1) a,⟨a,legal_of_admissible (rho_spec hn).1 (standard_root hn) ha,rfl⟩,rfl⟩

def HpowEquiv (n k : ℕ) : Plane n ≃L[ℝ] Plane n :=
  (LinearEquiv.ofBijective (H n ^ k).toLinearMap
    ⟨LinearMap.injective_iff_surjective.mpr (H_pow_surjective n k),H_pow_surjective n k⟩).toContinuousLinearEquiv

theorem levelTile_locallyFinite (p h : ℕ) : LocallyFinite (levelTile (p+1) h) := by
  let e := HpowEquiv (p+1) h
  have hh := (pathTile_locallyFinite p).preimage_continuous e.symm.continuous
  apply hh.subset
  intro i x hx
  obtain ⟨y,hy,he⟩ := hx
  change e y = x at he
  rw [← he]
  exact (show e.symm (e y) ∈ pathTile (p+1) i by simpa using hy)

theorem isCompact_levelTile (hn : 0 < n) (h : ℕ) (z : Fin n → ℤ) :
    IsCompact (levelTile n h z) := (isCompact_pathTile hn z).image (H n^h).continuous

theorem ancestor_pathState {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {z : Fin (p+1) → ℤ} {a : ℕ → Bool} (ha : AdmissibleFrom r z a) (m : ℕ) :
    (parent r)^[m] (pathState z a m) = z := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply,inversePath_step hr hroot ha,ih]

theorem projected_pathState (z : Fin n → ℤ) (a : ℕ → Bool) (m : ℕ) :
    (H n ^ m) (projectedCorner n (pathState z a m)) =
      projectedCorner n z + ∑ j ∈ Finset.range m, digitTerm n a j := by
  induction m with
  | zero => simp [pathState]
  | succ m ih =>
    rw [pathState,pow_succ,ContinuousLinearMap.mul_apply,projected_carryStep,map_add,map_smul,ih,
      Finset.sum_range_succ,add_assoc]
    cases h : a m <;> simp [bitInt,digitTerm,h]

theorem fine_endpoint_tendsto {n : ℕ} (hn : 0 < n) (z : Fin n → ℤ) (a : ℕ → Bool) (h : ℕ) :
    Tendsto (fun m => meshMap n h m (castCorner (pathState z a m))) atTop
      (𝓝 ((H n ^ h) (projectedCorner n z + address n a))) := by
  have ht := (hasSum_address hn a).tendsto_sum_nat.const_add (projectedCorner n z)
  have hc := (H n ^ h).continuous.continuousAt.tendsto.comp ht
  change Tendsto (fun m => (H n ^ h) ((H n ^ m) (projectedCorner n (pathState z a m)))) _ _
  simp_rw [projected_pathState]
  exact hc

theorem anchor_mem_level_parent (hp : 0 < p) (h m : ℕ) {w : Fin (p+1) → ℤ}
    (hw : InStrip (rho (p+1)) w) :
    meshMap (p+1) h m (castCorner w) ∈ levelTile (p+1) h ((parent (rho (p+1)))^[m] w) :=
  ⟨_,iterate_image_pathTile_parent hw m ⟨_,projectedCorner_mem_pathTile hp hw,rfl⟩,rfl⟩

/-- A point of any projected fine cubical cell is uniformly close to its
actual parent tile, with the very same bound at every corner and orientation. -/
theorem cubical_cell_parent_distance (hp : 0 < p) (h m : ℕ)
    {w : Fin (p+1) → ℤ} (hw : InStrip (rho (p+1)) w) {i : Fin (p+1)}
    {x : Fin (p+1) → ℝ} (hx : x ∈ lowerFace w i) :
    ∃ q ∈ levelTile (p+1) h ((parent (rho (p+1)))^[m] w),
      dist (meshMap (p+1) h m x) q ≤ ‖meshMap (p+1) h m‖ := by
  let L := meshMap (p+1) h m
  refine ⟨L (castCorner w),anchor_mem_level_parent hp h m hw,?_⟩
  have hh : ‖x-castCorner w‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro j
    change |x j-(w j:ℝ)| ≤ 1
    rw [abs_of_nonneg (sub_nonneg.mpr (hx j).1)]
    linarith [(hx j).2.1]
  change dist (L x) (L (castCorner w)) ≤ ‖L‖
  rw [dist_eq_norm,← map_sub]
  exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left hh (norm_nonneg L))

/-- The hinge graph on all actual tiles meeting a point in the full level tiling
is connected, with every intermediate vertex still containing that same point. -/
theorem full_level_incidenceWalk (hp : 0 < p) (h : ℕ) (y : Plane (p+1))
    {u v : Fin (p+1) → ℤ} (hu : y ∈ levelTile (p+1) h u) (hv : y ∈ levelTile (p+1) h v) :
    Topology.IncidenceWalk (levelTile (p+1) h) (fun z z' => nu (z-z') ≤ 1) y u v := by
  have hn := Nat.succ_pos p
  apply incidenceWalk_of_shrinking_strips (half_lt_rho hn) (standard_root hn) _
    (levelTile_locallyFinite p h) (fun z => (isCompact_levelTile hn h z).isClosed)
    (meshMap (p+1) h) (meshMap_norm_tendsto hn h) (fun m _ => anchor_mem_level_parent hp h m) _ y hu hv
  rintro _ z ⟨_,⟨a,ha,rfl⟩,rfl⟩
  exact ⟨pathState z a,fun m => ⟨ha m,ancestor_pathState (rho_spec hn).1 (standard_root hn) ha m⟩,
    fine_endpoint_tendsto hn z a h⟩

/-- The linear image of the integer strip is relatively dense, with a uniform
mesh error, at every scale. -/
theorem exists_near_anchor (p m : ℕ) (y : Plane (p+1)) :
    ∃ w : Fin (p+1) → ℤ, InStrip (rho (p+1)) w ∧
      dist (meshMap (p+1) 0 m (castCorner w)) y ≤ ‖meshMap (p+1) 0 m‖*((p:ℝ)+1) := by
  let n := p+1
  obtain ⟨y',hy'⟩ := H_pow_surjective n m y
  let x := (perronChart p).symm (y',0)
  have he := (perronChart p).apply_symm_apply (y',0)
  change (project n x,height (rho n) x) = (y',0) at he
  have hx := congrArg Prod.snd he
  have hpx := congrArg Prod.fst he
  change height (rho n) x = 0 at hx
  change project n x = y' at hpx
  let u (i : Fin p) := ⌊x i.succ⌋
  let w := stripLift (rho n) u
  have hl := lift_close_to_real_strip (rho_spec (Nat.succ_pos p)).1 (standard_root (Nat.succ_pos p))
    (x := x) (by rw [hx]; norm_num) (u := u) (fun i => by
      change |Int.fract (x i.succ)| < 1
      rw [abs_of_nonneg (Int.fract_nonneg _)]
      exact Int.fract_lt_one _)
  have hm : meshMap n 0 m x = y := by simp [meshMap,hpx,hy']
  refine ⟨w,stripLift_mem (standard_root (Nat.succ_pos p)) u,?_⟩
  rw [← hm,dist_eq_norm,← map_sub]
  exact ((meshMap n 0 m).le_opNorm _).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))

theorem iUnion_pathTile (hp : 0 < p) : (⋃ z, pathTile (p+1) z) = univ := by
  have hn := Nat.succ_pos p
  apply eq_univ_of_forall
  intro y
  have hclosed := (pathTile_locallyFinite p).isClosed_iUnion (fun z => (isCompact_pathTile hn z).isClosed)
  choose w hw hd using (fun m => exists_near_anchor p m y)
  have hs : Tendsto (fun m => meshMap (p+1) 0 m (castCorner (w m))) atTop (𝓝 y) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    apply squeeze_zero (fun _ => dist_nonneg) hd
    simpa using (meshMap_norm_tendsto hn 0).mul_const ((p:ℝ)+1)
  apply hclosed.mem_of_tendsto hs
  apply Filter.Eventually.of_forall
  intro m
  obtain ⟨x,hx,he⟩ := anchor_mem_level_parent hp 0 m (hw m)
  apply mem_iUnion.mpr
  have hxe : x = meshMap (p+1) 0 m (castCorner (w m)) := by simpa using he
  exact ⟨_,hxe ▸ hx⟩

theorem iUnion_levelTile (hp : 0 < p) (h : ℕ) : (⋃ z, levelTile (p+1) h z) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨x,hx⟩ := H_pow_surjective (p+1) h y
  have hx' : x ∈ ⋃ z, pathTile (p+1) z := by rw [iUnion_pathTile hp]; trivial
  obtain ⟨z,hz⟩ := mem_iUnion.mp hx'
  exact mem_iUnion.mpr ⟨z,x,hz,hx⟩

theorem finite_incident_levelTiles (p h : ℕ) (y : Plane (p+1)) :
    {z | y ∈ levelTile (p+1) h z}.Finite := (levelTile_locallyFinite p h).point_finite y

theorem interior_fullTile_nonempty (hp : 0 < p) : (interior (fullTile (p+1))).Nonempty := by
  have hn := Nat.succ_pos p
  obtain ⟨z,hz⟩ := nonempty_interior_of_iUnion_of_closed (fun z => (isCompact_pathTile hn z).isClosed)
    (iUnion_pathTile hp)
  let e := Homeomorph.addLeft (projectedCorner (p+1) z)
  have sub : pathTile (p+1) z ⊆ e '' fullTile (p+1) := by
    rintro _ ⟨a,ha,rfl⟩
    exact ⟨address _ a,⟨a,legal_of_admissible (rho_spec hn).1 (standard_root hn) ha,rfl⟩,rfl⟩
  have hs := hz.mono (interior_mono sub)
  rw [← e.image_interior] at hs
  exact hs.of_image

#print axioms pathTile_locallyFinite
#print axioms levelTile_locallyFinite
#print axioms isCompact_levelTile
#print axioms fine_endpoint_tendsto
#print axioms anchor_mem_level_parent
#print axioms cubical_cell_parent_distance
#print axioms full_level_incidenceWalk
#print axioms iUnion_pathTile
#print axioms iUnion_levelTile
#print axioms finite_incident_levelTiles
#print axioms meshMap_norm_tendsto
#print axioms interior_fullTile_nonempty
end
end RauzyNonball.Geometry
