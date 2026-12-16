import RauzyN4.ExclusiveDensity
import RauzyN4.RootComplementTopology

/-! Actual exterior passages near every point of a noncentral root face.

The accepted `rootExclusive_dense` supplies points of the entire original
root that avoid every third lattice tile.  Translation preserves this
statement for arbitrary actual neighboring lattice tiles.  A small open
neighborhood avoids the closed central tile; regular closure supplies an
interior seed on each side, and local path connectedness of the stable plane
joins the seeds inside the prescribed exterior target ball.

This is a local geometric edge theorem.  No disk, local homology profile,
finite incident graph, or M0 conclusion is assumed or asserted.
-/
noncomputable section
open Set Filter Topology
namespace RauzyN4.R148ExteriorFacePortals
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem planeLatticeShift_mem_tile_iff
    {q : Z4} (hq : IsA3 q) (p : Z4) (x : stablePlane) :
    planeLatticeShift q x ∈ planeTranslate p ↔ x ∈ planeTranslate (p-q) := by
  change proj q + (x : R4) - latticeVec p ∈ originalTile ↔
    (x : R4) - latticeVec (p-q) ∈ originalTile
  rw [proj_on_a3 hq, latticeVec_sub]
  have he : latticeVec q + (x : R4) - latticeVec p =
      (x : R4) - (latticeVec p-latticeVec q) := by abel
  rw [he]

theorem planeLatticeShift_mem_root_face_iff
    {q : Z4} (hq : IsA3 q) (r : Fin 12) (x : stablePlane) :
    planeLatticeShift q x ∈ planeTranslate q ∩ planeTranslate (q+rootAt r) ↔
      (x : R4) ∈ rootContact r := by
  have he : q+rootAt r-q = rootAt r := by abel
  rw [Set.mem_inter_iff, planeLatticeShift_mem_tile_iff hq,
    planeLatticeShift_mem_tile_iff hq, sub_self, he]
  change (x : R4) ∈ translatedTile 0 ∧
    (x : R4) ∈ translatedTile (rootAt r) ↔ (x : R4) ∈ rootContact r
  rw [translatedTile_zero]
  rfl

theorem planeLatticeShift_dist (q : Z4) (x y : stablePlane) :
    dist (planeLatticeShift q x) (planeLatticeShift q y) = dist x y := by
  change dist (proj q+(x : R4)) (proj q+(y : R4)) = dist (x : R4) (y : R4)
  rw [dist_eq_norm, dist_eq_norm]
  congr 1
  abel

/-- Every actual point of the shared face is approximated by face points
outside any prescribed third lattice tile. -/
theorem root_face_portal_near
    {central q : Z4} (hc : IsA3 central) (hq : IsA3 q)
    (r : Fin 12) (hcq : central ≠ q) (hcr : central ≠ q+rootAt r)
    (x : stablePlane)
    (hx : x ∈ planeTranslate q ∩ planeTranslate (q+rootAt r))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : stablePlane,
      p ∈ planeTranslate q ∩ planeTranslate (q+rootAt r) ∧
      dist p x < ε ∧ p ∉ planeTranslate central := by
  let x₀ : stablePlane := (planeLatticeShift q).symm x
  have hx₀ : (x₀ : R4) ∈ rootContact r := by
    apply (planeLatticeShift_mem_root_face_iff hq r x₀).mp
    simpa only [x₀, Homeomorph.apply_symm_apply] using hx
  have hxclosure : (x₀ : R4) ∈ closure (rootExclusive r) := by
    rw [rootExclusive_dense]
    exact hx₀
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hxclosure ε hε
  let y₀ : stablePlane := ⟨y, originalTile_subset_plane hy.1.1⟩
  let p : stablePlane := planeLatticeShift q y₀
  have hpface : p ∈ planeTranslate q ∩ planeTranslate (q+rootAt r) :=
    (planeLatticeShift_mem_root_face_iff hq r y₀).mpr hy.1
  have hpx : dist p x < ε := by
    calc
      dist p x = dist (planeLatticeShift q y₀) (planeLatticeShift q x₀) := by
        simp only [p, x₀, Homeomorph.apply_symm_apply]
      _ = dist y₀ x₀ := planeLatticeShift_dist q y₀ x₀
      _ < ε := by
        change dist y (x₀ : R4) < ε
        rwa [dist_comm]
  have hdiff : central-q ≠ rootAt r := by
    intro he
    apply hcr
    calc
      central = q+(central-q) := by abel
      _ = q+rootAt r := by rw [he]
  refine ⟨p, hpface, hpx, ?_⟩
  intro hpc
  exact root_noThird_avoids_lattice (r := r) hy (IsA3_sub hc hq)
    (sub_ne_zero.mpr hcq) hdiff
    ((planeLatticeShift_mem_tile_iff hq central y₀).mp hpc)

/-- Endpoint form of the same actual-face density statement. -/
theorem face_portal_near
    {central q s : Z4} (hc : IsA3 central) (hq : IsA3 q)
    (hroot : s-q ∈ twelveRoots) (hcq : central ≠ q) (hcs : central ≠ s)
    (x : stablePlane) (hx : x ∈ planeTranslate q ∩ planeTranslate s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : stablePlane, p ∈ planeTranslate q ∩ planeTranslate s ∧
      dist p x < ε ∧ p ∉ planeTranslate central := by
  rw [← rootAt_range] at hroot
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hroot
  have hs : s = q+rootAt r := by rw [hr]; abel
  subst s
  exact root_face_portal_near hc hq r hcq hcs x hx ε hε

theorem tile_interior_seed_near
    {q : Z4} (hq : IsA3 q) (p : stablePlane) (hp : p ∈ planeTranslate q)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ y : stablePlane, y ∈ interior (planeTranslate q) ∧ dist y p < ρ := by
  have hclosure : p ∈ closure (interior (planeTranslate q)) := by
    rwa [translate_regular_closed hq]
  obtain ⟨y, hy, hpy⟩ := Metric.mem_closure_iff.mp hclosure ρ hρ
  exact ⟨y, hy, by rwa [dist_comm]⟩

/-- A genuine exterior edge with a clear ball, two actual interior seeds,
and a path whose entire parameter lies outside the central tile and inside
the original target ball. -/
structure ExteriorFacePortal
    (central q s : Z4) (x : stablePlane) (ε : ℝ) where
  point : stablePlane
  face_mem : point ∈ planeTranslate q ∩ planeTranslate s
  near : dist point x < ε
  radius : ℝ
  radius_pos : 0 < radius
  ball_subset : Metric.ball point radius ⊆
    (planeTranslate central)ᶜ ∩ Metric.ball x ε
  left_seed : stablePlane
  right_seed : stablePlane
  left_mem : left_seed ∈ interior (planeTranslate q)
  right_mem : right_seed ∈ interior (planeTranslate s)
  left_near : dist left_seed point < radius
  right_near : dist right_seed point < radius
  joined : JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε)
    left_seed right_seed

theorem root_face_portal_with_seeds
    {central q : Z4} (hc : IsA3 central) (hq : IsA3 q)
    (r : Fin 12) (hcq : central ≠ q) (hcr : central ≠ q+rootAt r)
    (x : stablePlane)
    (hx : x ∈ planeTranslate q ∩ planeTranslate (q+rootAt r))
    (ε : ℝ) (hε : 0 < ε) :
    Nonempty (ExteriorFacePortal central q (q+rootAt r) x ε) := by
  obtain ⟨p, hpface, hpx, hpc⟩ := root_face_portal_near hc hq r hcq hcr x hx ε hε
  let U : Set stablePlane := (planeTranslate central)ᶜ ∩ Metric.ball x ε
  have hU : IsOpen U :=
    (planeTranslate_isClosed central).isOpen_compl.inter Metric.isOpen_ball
  have hpU : p ∈ U := ⟨hpc, hpx⟩
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨V, ⟨hV, hP⟩, hVU⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis p).mem_iff.mp (hU.mem_nhds hpU)
  obtain ⟨ρ, hρ, hρV⟩ := Metric.mem_nhds_iff.mp hV
  obtain ⟨a, ha, hap⟩ := tile_interior_seed_near hq p hpface.1 ρ hρ
  obtain ⟨b, hb, hbp⟩ := tile_interior_seed_near
    (a3_add hq (rootAt_a3 r)) p hpface.2 ρ hρ
  exact ⟨{
    point := p
    face_mem := hpface
    near := hpx
    radius := ρ
    radius_pos := hρ
    ball_subset := hρV.trans hVU
    left_seed := a
    right_seed := b
    left_mem := ha
    right_mem := hb
    left_near := hap
    right_near := hbp
    joined := (hP.joinedIn a (hρV hap) b (hρV hbp)).mono hVU
  }⟩

/-- This endpoint interface consumes an actual noncentral root edge of an
incident-tile graph.  Its output contains the full real geometric passage. -/
theorem face_portal_with_seeds
    {central q s : Z4} (hc : IsA3 central) (hq : IsA3 q)
    (hroot : s-q ∈ twelveRoots) (hcq : central ≠ q) (hcs : central ≠ s)
    (x : stablePlane) (hx : x ∈ planeTranslate q ∩ planeTranslate s)
    (ε : ℝ) (hε : 0 < ε) :
    Nonempty (ExteriorFacePortal central q s x ε) := by
  rw [← rootAt_range] at hroot
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hroot
  have hs : s = q+rootAt r := by rw [hr]; abel
  subst s
  exact root_face_portal_with_seeds hc hq r hcq hcs x hx ε hε

end RauzyN4.R148ExteriorFacePortals
