import RauzyN4.OriginalStoppingPortalMerging
import RauzyN4.R148ExteriorFacePortals

/-! Analytic gluing for the actual exterior of a lattice tile.

An original-interior M0 proof is transported to every actual A3 tile.
Finitely many incident tiles then receive a common source radius.  Every root
edge is realized by the full geometric `ExteriorFacePortal`, and induction
on the actual edge route joins arbitrary interior points near the center.
Finally, regular closure and a path-connected open neighborhood attach an
arbitrary exterior point of a closed incident tile to an interior seed.

The geometric inputs retained at the final boundary are a finite incident
tile family, its root-edge routes, and a finite-radius closed-tile cover of
the nearby exterior.  No portal or M0 conclusion is an input to that cover.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.R148ExteriorM0Gluing
open OriginalStopping R148ExteriorFacePortals
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

def InteriorMergeBound (q : Z4) (x : stablePlane) (ε δ : ℝ) : Prop :=
  ∀ y z : stablePlane,
    y ∈ interior (planeTranslate q) → z ∈ interior (planeTranslate q) →
    dist y x < δ → dist z x < δ →
    JoinedIn (interior (planeTranslate q) ∩ Metric.ball x ε) y z

theorem unshift_dist (q : Z4) (x y : stablePlane) :
    dist ((planeLatticeShift q).symm x) ((planeLatticeShift q).symm y) = dist x y := by
  have h := planeLatticeShift_dist q
    ((planeLatticeShift q).symm x) ((planeLatticeShift q).symm y)
  simpa only [Homeomorph.apply_symm_apply] using h.symm

/-- The accepted interior M0 property applies at every point of every
complete translated tile, including its boundary. -/
theorem translated_interiorM0
    (hM0 : originalInteriorM0) {q : Z4} (hq : IsA3 q)
    (x : stablePlane) (hx : x ∈ planeTranslate q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ InteriorMergeBound q x ε δ := by
  let e := planeLatticeShift q
  let x₀ : stablePlane := e.symm x
  have hximage : e x₀ ∈ planeTranslate q := by
    simpa only [x₀, Homeomorph.apply_symm_apply] using hx
  have hx₀ : x₀ ∈ planeTranslate 0 := by
    simpa only [sub_self] using
      (planeLatticeShift_mem_tile_iff hq q x₀).mp hximage
  obtain ⟨δ, hδ, hmerge⟩ := hM0 x₀ hx₀ ε hε
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hyd hzd
  have hpre (w : stablePlane) (hw : w ∈ interior (planeTranslate q)) :
      e.symm w ∈ interior (planeTranslate 0) := by
    rw [← planeLatticeShift_interior hq] at hw
    obtain ⟨v, hv, he⟩ := hw
    subst w
    simpa only [e, Homeomorph.symm_apply_apply] using hv
  let y₀ : stablePlane := e.symm y
  let z₀ : stablePlane := e.symm z
  have hyd₀ : dist y₀ x₀ < δ := by
    simpa only [y₀, x₀, e, unshift_dist] using hyd
  have hzd₀ : dist z₀ x₀ < δ := by
    simpa only [z₀, x₀, e, unshift_dist] using hzd
  have hp := hmerge y₀ z₀ (hpre y hy) (hpre z hz) hyd₀ hzd₀
  have hp' : JoinedIn (interior (planeTranslate q) ∩ Metric.ball x ε)
      (e y₀) (e z₀) := by
    apply (hp.map e.continuous).mono
    rintro w ⟨a, ha, rfl⟩
    constructor
    · rw [← planeLatticeShift_interior hq]
      exact ⟨a, ha.1, rfl⟩
    · have heq : dist (e a) x = dist a x₀ := by
        calc
          dist (e a) x = dist (e a) (e x₀) := by
            simp only [x₀, Homeomorph.apply_symm_apply]
          _ = dist a x₀ := planeLatticeShift_dist q a x₀
      change dist (e a) x < ε
      rw [heq]
      exact ha.2
  simpa only [y₀, z₀, Homeomorph.apply_symm_apply] using hp'

theorem InteriorMergeBound.mono_radius
    {q : Z4} {x : stablePlane} {ε δ δ' : ℝ}
    (h : InteriorMergeBound q x ε δ) (hle : δ' ≤ δ) :
    InteriorMergeBound q x ε δ' := by
  intro y z hy hz hyd hzd
  exact h y z hy hz (lt_of_lt_of_le hyd hle) (lt_of_lt_of_le hzd hle)

/-- A finite minimum is used only after each actual incident tile receives
its own translated M0 radius. -/
theorem finite_tile_merge_radius
    (hM0 : originalInteriorM0) (C : Finset Z4) (x : stablePlane)
    (hA : ∀ q ∈ C, IsA3 q) (hincident : ∀ q ∈ C, x ∈ planeTranslate q)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ q ∈ C, InteriorMergeBound q x ε δ := by
  revert hA hincident
  induction C using Finset.induction_on with
  | empty =>
      intro _ _
      exact ⟨1, zero_lt_one, by simp⟩
  | @insert q C hq ih =>
      intro hA hincident
      obtain ⟨δC, hδC, hC⟩ := ih
        (fun s hs => hA s (Finset.mem_insert_of_mem hs))
        (fun s hs => hincident s (Finset.mem_insert_of_mem hs))
      obtain ⟨δq, hδq, hqmerge⟩ := translated_interiorM0 hM0
        (hA q (Finset.mem_insert_self _ _)) x
        (hincident q (Finset.mem_insert_self _ _)) ε hε
      refine ⟨min δC δq, lt_min hδC hδq, ?_⟩
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact hqmerge.mono_radius (min_le_right _ _)
      · exact (hC s hs).mono_radius (min_le_left _ _)

def rootEdge (C : Finset Z4) (q s : Z4) : Prop :=
  q ∈ C ∧ s ∈ C ∧ s-q ∈ twelveRoots

theorem noncentral_interior_subset
    {central q : Z4} (hc : IsA3 central) (hq : IsA3 q) (hne : central ≠ q) :
    interior (planeTranslate q) ⊆ (planeTranslate central)ᶜ := by
  intro y hy hyc
  exact Set.disjoint_left.mp (original_translates_avoid_interior hc hq hne) hyc hy

/-- A finite root-edge route is consumed geometrically, with a real portal
and both actual interior seeds at every edge. -/
theorem root_edge_route_merges
    {central : Z4} (hc : IsA3 central) (C : Finset Z4) (x : stablePlane)
    (hA : ∀ q ∈ C, IsA3 q) (hincident : ∀ q ∈ C, x ∈ planeTranslate q)
    (hnoncentral : ∀ q ∈ C, central ≠ q)
    (ε δ : ℝ) (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hmerge : ∀ q ∈ C, InteriorMergeBound q x ε δ)
    {q s : Z4} (hq : q ∈ C)
    (hroute : Relation.ReflTransGen (rootEdge C) q s)
    (y z : stablePlane)
    (hy : y ∈ interior (planeTranslate q)) (hz : z ∈ interior (planeTranslate s))
    (hyd : dist y x < δ) (hzd : dist z x < δ) :
    JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε) y z := by
  have go : ∀ (a b : Z4), a ∈ C → Relation.ReflTransGen (rootEdge C) a b →
      ∀ u v : stablePlane,
        u ∈ interior (planeTranslate a) → v ∈ interior (planeTranslate b) →
        dist u x < δ → dist v x < δ →
        JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε) u v := by
    intro a b ha hab
    induction hab with
    | refl =>
        intro u v hu hv hud hvd
        exact (hmerge a ha u v hu hv hud hvd).mono (fun w hw =>
          ⟨noncentral_interior_subset hc (hA a ha) (hnoncentral a ha) hw.1, hw.2⟩)
    | @tail b c hab hbc ih =>
        intro u v hu hv hud hvd
        rcases hbc with ⟨hb, hcC, hroot⟩
        obtain ⟨P⟩ := face_portal_with_seeds hc (hA b hb) hroot
          (hnoncentral b hb) (hnoncentral c hcC) x
          ⟨hincident b hb, hincident c hcC⟩ δ hδ
        have hleft : dist P.left_seed x < δ := (P.ball_subset P.left_near).2
        have hright : dist P.right_seed x < δ := (P.ball_subset P.right_near).2
        have hpass : JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε)
            P.left_seed P.right_seed :=
          P.joined.mono (fun w hw => ⟨hw.1, lt_of_lt_of_le hw.2 hδε⟩)
        have hlast : JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε)
            P.right_seed v :=
          (hmerge c hcC P.right_seed v P.right_mem hv hright hvd).mono
            (fun w hw =>
              ⟨noncentral_interior_subset hc (hA c hcC) (hnoncentral c hcC) hw.1, hw.2⟩)
        exact (ih u P.left_seed hu P.left_mem hud hleft).trans (hpass.trans hlast)
  exact go q s hq hroute y z hy hz hyd hzd

/-- Uniform merging for arbitrary nearby interior points from any two
members of a finite actual incident family. -/
theorem finite_incident_interiors_merge
    (hM0 : originalInteriorM0) {central : Z4} (hc : IsA3 central)
    (C : Finset Z4) (x : stablePlane)
    (hA : ∀ q ∈ C, IsA3 q) (hincident : ∀ q ∈ C, x ∈ planeTranslate q)
    (hnoncentral : ∀ q ∈ C, central ≠ q)
    (hconnected : ∀ q ∈ C, ∀ s ∈ C, Relation.ReflTransGen (rootEdge C) q s)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ q ∈ C, ∀ s ∈ C, ∀ y z : stablePlane,
        y ∈ interior (planeTranslate q) → z ∈ interior (planeTranslate s) →
        dist y x < δ → dist z x < δ →
        JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε) y z := by
  obtain ⟨δ₀, hδ₀, hmerge⟩ := finite_tile_merge_radius hM0 C x hA hincident ε hε
  refine ⟨min δ₀ ε, lt_min hδ₀ hε, ?_⟩
  intro q hq s hs y z hy hz hyd hzd
  exact root_edge_route_merges hc C x hA hincident hnoncentral ε (min δ₀ ε)
    (lt_min hδ₀ hε) (min_le_right _ _)
    (fun a ha => (hmerge a ha).mono_radius (min_le_left _ _))
    hq (hconnected q hq s hs) y z hy hz hyd hzd

/-- An arbitrary exterior point in a closed tile can be attached to an
arbitrarily nearby genuine interior seed inside the exterior target ball.
The point itself is never assumed to be an interior point of a tile. -/
theorem exterior_point_to_interior_seed
    {central q : Z4} (hq : IsA3 q) (x p : stablePlane)
    (hp : p ∈ planeTranslate q) (hpc : p ∉ planeTranslate central)
    (ε δ : ℝ) (hpε : dist p x < ε) (hpδ : dist p x < δ) :
    ∃ a : stablePlane, a ∈ interior (planeTranslate q) ∧ dist a x < δ ∧
      JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε) p a := by
  let U : Set stablePlane :=
    ((planeTranslate central)ᶜ ∩ Metric.ball x ε) ∩ Metric.ball x δ
  have hU : IsOpen U :=
    ((planeTranslate_isClosed central).isOpen_compl.inter Metric.isOpen_ball).inter
      Metric.isOpen_ball
  have hpU : p ∈ U := ⟨⟨hpc, hpε⟩, hpδ⟩
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨V, ⟨hV, hP⟩, hVU⟩ :=
    (LocallyPathConnectedSpace.path_connected_basis p).mem_iff.mp (hU.mem_nhds hpU)
  have hpclosure : p ∈ closure (interior (planeTranslate q)) := by
    rwa [translate_regular_closed hq]
  obtain ⟨a, haV, ha⟩ := mem_closure_iff_nhds.mp hpclosure V hV
  exact ⟨a, ha, (hVU haV).2,
    (hP.joinedIn p (mem_of_mem_nhds hV) a haV).mono (fun w hw => (hVU hw).1)⟩

def exteriorM0At (central : Z4) (x : stablePlane) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ y z : stablePlane,
      y ∉ planeTranslate central → z ∉ planeTranslate central →
      dist y x < δ → dist z x < δ →
      JoinedIn ((planeTranslate central)ᶜ ∩ Metric.ball x ε) y z

/-- The remaining geometric boundary is exactly a finite actual incident
root graph and a neighborhood cover by its closed tiles.  The theorem proves
all-point exterior M0, including points lying on any neighboring seams. -/
theorem exteriorM0At_of_finite_incident_cover
    (hM0 : originalInteriorM0) {central : Z4} (hc : IsA3 central)
    (C : Finset Z4) (x : stablePlane)
    (hA : ∀ q ∈ C, IsA3 q) (hincident : ∀ q ∈ C, x ∈ planeTranslate q)
    (hnoncentral : ∀ q ∈ C, central ≠ q)
    (hconnected : ∀ q ∈ C, ∀ s ∈ C, Relation.ReflTransGen (rootEdge C) q s)
    (hcover : ∃ η : ℝ, 0 < η ∧
      ∀ y : stablePlane, y ∉ planeTranslate central → dist y x < η →
        ∃ q ∈ C, y ∈ planeTranslate q) :
    exteriorM0At central x := by
  intro ε hε
  obtain ⟨σ, hσ, hmerge⟩ :=
    finite_incident_interiors_merge hM0 hc C x hA hincident hnoncentral hconnected ε hε
  obtain ⟨η, hη, hcover⟩ := hcover
  let δ := min η (min σ ε)
  have hδ : 0 < δ := lt_min hη (lt_min hσ hε)
  have hδη : δ ≤ η := min_le_left _ _
  have hδσ : δ ≤ σ := (min_le_right _ _).trans (min_le_left _ _)
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ, hδ, ?_⟩
  intro y z hy hz hyd hzd
  obtain ⟨q, hq, hyq⟩ := hcover y hy (lt_of_lt_of_le hyd hδη)
  obtain ⟨s, hs, hzs⟩ := hcover z hz (lt_of_lt_of_le hzd hδη)
  obtain ⟨a, ha, had, hya⟩ := exterior_point_to_interior_seed (hA q hq) x y hyq hy ε σ
    (lt_of_lt_of_le hyd hδε) (lt_of_lt_of_le hyd hδσ)
  obtain ⟨b, hb, hbd, hzb⟩ := exterior_point_to_interior_seed (hA s hs) x z hzs hz ε σ
    (lt_of_lt_of_le hzd hδε) (lt_of_lt_of_le hzd hδσ)
  exact hya.trans ((hmerge q hq s hs a b ha hb had hbd).trans hzb.symm)

end RauzyN4.R148ExteriorM0Gluing
