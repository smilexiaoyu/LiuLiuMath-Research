import RauzyN4.BingActualBridgeAndInside
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingBridgeEndpointDisks

open BingOriginalGlobalSeam BingOriginalSphereRetraction BingWholeSeamSides
open BingOriginalTargetSeam BingCapFiberDetour BingCapDetourPLBridge
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

/-- A closed PL disk in the actual surface, with a specified relative interior point. -/
structure EndpointDisk (P : Set E) (x : E) where
  disk : Set E
  chart : (Fin 3 → ℝ) → E
  pl : IsPLHomeomorphOn chart (stdSimplex ℝ (Fin 3)) disk
  subset_surface : disk ⊆ P
  center_mem_surface : x ∈ P
  neighborhood : disk ∈ 𝓝[P] x

namespace EndpointDisk

variable {P : Set E} {x : E} (D : EndpointDisk P x)

def rim : Set E := D.chart '' stdSimplexBoundary 2

def relativeInterior : Set E := P \ closure (P \ D.disk)

theorem isPLBall : IsPLBall 2 D.disk := ⟨D.chart, D.pl⟩

theorem isPLSphere_rim : IsPLSphere 1 D.rim := D.pl.isPLSphere_image_stdSimplexBoundary

theorem rim_eq (hP : IsPLSphere 2 P) : D.rim = D.disk ∩ closure (P \ D.disk) :=
  (hP.inter_closure_sdiff_eq_image_stdSimplexBoundary D.pl D.subset_surface).symm

theorem relativeInterior_subset : D.relativeInterior ⊆ D.disk :=
  fun _ hz => by by_contra h; exact hz.2 (subset_closure ⟨hz.1, h⟩)

theorem relativeInterior_eq (hP : IsPLSphere 2 P) : D.relativeInterior = D.disk \ D.rim := by
  rw [D.rim_eq hP]
  ext z
  exact ⟨fun hz => ⟨D.relativeInterior_subset hz, fun h => hz.2 h.2⟩,
    fun hz => ⟨D.subset_surface hz.1, fun h => hz.2 ⟨hz.1, h⟩⟩⟩

theorem mem_relativeInterior_iff {z : E} (hz : z ∈ P) :
    z ∈ D.relativeInterior ↔ D.disk ∈ 𝓝[P] z := by
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  constructor
  · intro h
    refine ⟨(closure (P \ D.disk))ᶜ, isClosed_closure.isOpen_compl.mem_nhds h.2, ?_⟩
    intro y hy
    exact D.relativeInterior_subset ⟨hy.2, hy.1⟩
  · rintro ⟨V, hV, hVD⟩
    refine ⟨hz, ?_⟩
    intro hcl
    obtain ⟨y, hyV, hyP, hyD⟩ := mem_closure_iff_nhds.mp hcl V hV
    exact hyD (hVD ⟨hyV, hyP⟩)

theorem preimage_relativeInterior :
    ((↑) : P → E) ⁻¹' D.relativeInterior = interior (((↑) : P → E) ⁻¹' D.disk) := by
  ext z
  exact (D.mem_relativeInterior_iff z.property).trans
    (preimage_coe_mem_nhds_subtype.symm.trans mem_interior_iff_mem_nhds.symm)

theorem center_mem_relativeInterior : x ∈ D.relativeInterior :=
  (D.mem_relativeInterior_iff D.center_mem_surface).mpr D.neighborhood

end EndpointDisk

private theorem exists_disk_subset {P U : Set E} {x : E} (hP : IsPLSphere 2 P)
    (hx : x ∈ P) (hU : U ∈ 𝓝 x) : ∃ D : EndpointDisk P x, D.disk ⊆ U := by
  obtain ⟨K, hKfin, hKP⟩ := hP.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := IsPLSphere.isCombinatorialManifold (n := 1) (K := K) (hKP.symm ▸ hP)
  obtain ⟨D, hD, hsub, hnhds⟩ := hK.exists_isPLBall_subset_of_mem_nhds (hKP.symm ▸ hx) hU
  rw [hKP] at hsub hnhds
  obtain ⟨q, hq⟩ := hD
  exact ⟨⟨D, q, hq, hsub.trans inter_subset_left, hx, hnhds⟩, hsub.trans inter_subset_right⟩

variable {a p : E} {ε κ θ r : ℝ} {w : GlobalSeam a ε κ}
variable {W : SignedCollar w.D heightCoordinate w.T.t w.J θ}
variable (B : PLBridge w W p r)

/-- The specific compact arc supplied by the bridge. -/
def bridgeTrace : Set E := B.arc '' Icc 0 1

theorem bridgeTrace_isCompact : IsCompact (bridgeTrace B) :=
  isCompact_Icc.image_of_continuousOn B.pl.isPiecewiseAffineOn.continuousOn

theorem bridgeTrace_inter_surface : bridgeTrace B ∩ w.s.P.space = {B.u.val, B.v.val} := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t, ht, rfl⟩, htP⟩
    have hend : t = 0 ∨ t = 1 := by
      by_contra! h
      exact B.interior_off t ⟨lt_of_le_of_ne ht.1 h.1.symm, lt_of_le_of_ne ht.2 h.2⟩ htP
    rcases hend with rfl | rfl
    · exact Or.inl B.source
    · exact Or.inr B.target
  · rintro z (h | h)
    · change z = B.u.val at h
      exact ⟨⟨0, by simp, B.source.trans h.symm⟩, h ▸ B.u.property⟩
    · change z = B.v.val at h
      exact ⟨⟨1, by simp, B.target.trans h.symm⟩, h ▸ B.v.property⟩

private theorem exists_cap_disk {x : w.s.P.space} (hxJ : x.val ∉ w.J)
    {cap other U : Set E} (hx : x.val ∈ cap) (hother : IsClosed other)
    (hcover : cap ∪ other = w.s.P.space) (hmeet : cap ∩ other = w.J)
    (hU : U ∈ 𝓝 x.val) :
    ∃ D : EndpointDisk w.s.P.space x.val, D.disk ⊆ cap \ other ∧ D.disk ⊆ U := by
  have hxO : x.val ∉ other := fun h => hxJ (hmeet.subset ⟨hx, h⟩)
  obtain ⟨D, hD⟩ := exists_disk_subset w.s.pl_sphere x.property
    (Filter.inter_mem hU (hother.isOpen_compl.mem_nhds hxO))
  refine ⟨D, ?_, fun _ hz => (hD hz).1⟩
  intro z hz
  have hzo := (hD hz).2
  exact ⟨(hcover.symm.subset (D.subset_surface hz)).resolve_right hzo, hzo⟩

/-- Two opposite-cap feet of this bridge. Any prescribed endpoint neighborhoods and radius
are allowed. One positive scale controls the closed thickening of the actual arc at both feet. -/
theorem exists_endpoint_disks {ρ : ℝ} (hρ : 0 < ρ) {Gu Gv : Set E}
    (hu : Gu ∈ 𝓝 B.u.val) (hv : Gv ∈ 𝓝 B.v.val) :
    ∃ (Du : EndpointDisk w.s.P.space B.u.val) (Dv : EndpointDisk w.s.P.space B.v.val),
      Du.disk ⊆ (Gu ∩ ball B.u.val ρ) ∩ (euclideanInside ∩ ball p r) ∧
      Dv.disk ⊆ (Gv ∩ ball B.v.val ρ) ∩ (euclideanInside ∩ ball p r) ∧
      ((Du.disk ⊆ W.disks.lower \ W.disks.upper ∧ Dv.disk ⊆ W.disks.upper \ W.disks.lower) ∨
       (Du.disk ⊆ W.disks.upper \ W.disks.lower ∧ Dv.disk ⊆ W.disks.lower \ W.disks.upper)) ∧
      Disjoint Du.disk Dv.disk ∧ Disjoint (Du.disk ∪ Dv.disk) w.J ∧
      ∃ η ∈ Ioo (0 : ℝ) ρ,
        cthickening η (bridgeTrace B) ⊆ (euclideanInside ∩ ball p r) \ w.J ∧
        cthickening η (bridgeTrace B) ∩ w.s.P.space ⊆ Du.relativeInterior ∪ Dv.relativeInterior ∧
        Disjoint (cthickening η (bridgeTrace B)) (Du.rim ∪ Dv.rim) := by
  let O := euclideanInside ∩ ball p r
  have hO : IsOpen O := euclideanInside_isOpen.inter isOpen_ball
  have htraceO : bridgeTrace B ⊆ O \ w.J := by
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨B.inside t ht, mem_ball.mpr (B.small t ht)⟩, B.avoids t ht⟩
  have huO := htraceO ⟨0, by simp, B.source⟩
  have hvO := htraceO ⟨1, by simp, B.target⟩
  have hu' := Filter.inter_mem (Filter.inter_mem hu (isOpen_ball.mem_nhds (mem_ball_self hρ)))
    (hO.mem_nhds huO.1)
  have hv' := Filter.inter_mem (Filter.inter_mem hv (isOpen_ball.mem_nhds (mem_ball_self hρ)))
    (hO.mem_nhds hvO.1)
  have hLball : IsPLBall 2 W.disks.lower := ⟨_, W.disks.lower_disk⟩
  have hUball : IsPLBall 2 W.disks.upper := ⟨_, W.disks.upper_disk⟩
  have hL := hLball.isPolyhedron.isClosed
  have hU := hUball.isPolyhedron.isClosed
  have hc := W.disks.covers
  have hm := W.disks.meets
  have hc' := (union_comm _ _).trans hc
  have hm' := (inter_comm _ _).trans hm
  have hpair : ∃ (Du : EndpointDisk w.s.P.space B.u.val) (Dv : EndpointDisk w.s.P.space B.v.val),
      Du.disk ⊆ (Gu ∩ ball B.u.val ρ) ∩ O ∧ Dv.disk ⊆ (Gv ∩ ball B.v.val ρ) ∩ O ∧
      ((Du.disk ⊆ W.disks.lower \ W.disks.upper ∧ Dv.disk ⊆ W.disks.upper \ W.disks.lower) ∨
      (Du.disk ⊆ W.disks.upper \ W.disks.lower ∧ Dv.disk ⊆ W.disks.lower \ W.disks.upper)) := by
    rcases B.opposite with ⟨huL, hvU⟩ | ⟨huU, hvL⟩
    · obtain ⟨Du, huCap, huSub⟩ := exists_cap_disk (x := B.u) huO.2 huL hU hc hm hu'
      obtain ⟨Dv, hvCap, hvSub⟩ := exists_cap_disk (x := B.v) hvO.2 hvU hL hc' hm' hv'
      exact ⟨Du, Dv, huSub, hvSub, Or.inl ⟨huCap, hvCap⟩⟩
    · obtain ⟨Du, huCap, huSub⟩ := exists_cap_disk (x := B.u) huO.2 huU hL hc' hm' hu'
      obtain ⟨Dv, hvCap, hvSub⟩ := exists_cap_disk (x := B.v) hvO.2 hvL hU hc hm hv'
      exact ⟨Du, Dv, huSub, hvSub, Or.inr ⟨huCap, hvCap⟩⟩
  obtain ⟨Du, Dv, huSub, hvSub, hcaps⟩ := hpair
  have hdu := Du.center_mem_relativeInterior
  have hdv := Dv.center_mem_relativeInterior
  let F := (w.s.P.space ∩ closure (w.s.P.space \ Du.disk)) ∩ closure (w.s.P.space \ Dv.disk)
  have hF : IsClosed F := (w.s.pl_sphere.isPolyhedron.isClosed.inter isClosed_closure).inter isClosed_closure
  have hJ : IsClosed w.J := (w.circles w.J w.member).isPolyhedron.isClosed
  have htrace : bridgeTrace B ⊆ (O \ w.J) \ F := by
    intro z hz
    refine ⟨htraceO hz, ?_⟩
    intro hzF
    have hzends := (bridgeTrace_inter_surface B).subset ⟨hz, hzF.1.1⟩
    rcases hzends with h | h
    · exact hdu.2 (h ▸ hzF.1.2)
    · exact hdv.2 (h ▸ hzF.2)
  obtain ⟨δ, hδ, hδsub⟩ := (bridgeTrace_isCompact B).exists_cthickening_subset_open
    ((hO.sdiff hJ).sdiff hF) htrace
  let η := min δ (ρ / 2)
  have hthick : cthickening η (bridgeTrace B) ⊆ (O \ w.J) \ F :=
    (cthickening_mono (min_le_left _ _) _).trans hδsub
  have hcontact : cthickening η (bridgeTrace B) ∩ w.s.P.space ⊆
      Du.relativeInterior ∪ Dv.relativeInterior := by
    intro z hz
    by_cases hducl : z ∈ closure (w.s.P.space \ Du.disk)
    · exact Or.inr ⟨hz.2, fun hvcl => (hthick hz.1).2 ⟨⟨hz.2, hducl⟩, hvcl⟩⟩
    · exact Or.inl ⟨hz.2, hducl⟩
  have hdisj : Disjoint Du.disk Dv.disk := by
    refine disjoint_left.mpr fun z huz hvz => ?_
    rcases hcaps with ⟨huc, hvc⟩ | ⟨huc, hvc⟩
    · exact (huc huz).2 (hvc hvz).1
    · exact (huc huz).2 (hvc hvz).1
  have hsep : Disjoint (Du.disk ∪ Dv.disk) w.J := by
    refine disjoint_left.mpr fun _ hz hzJ => ?_
    have hzBoth := hm.symm.subset hzJ
    rcases hcaps with ⟨huc, hvc⟩ | ⟨huc, hvc⟩
    · exact hz.elim (fun huz => (huc huz).2 hzBoth.2) (fun hvz => (hvc hvz).2 hzBoth.1)
    · exact hz.elim (fun huz => (huc huz).2 hzBoth.1) (fun hvz => (hvc hvz).2 hzBoth.2)
  have rimu := Du.rim_eq w.s.pl_sphere
  have rimv := Dv.rim_eq w.s.pl_sphere
  have hrims : Disjoint (cthickening η (bridgeTrace B)) (Du.rim ∪ Dv.rim) := by
    refine disjoint_left.mpr ?_
    rintro z hz (hzu | hzv)
    · have hz' := rimu.subset hzu
      rcases hcontact ⟨hz, Du.subset_surface hz'.1⟩ with h | h
      · exact h.2 hz'.2
      · exact disjoint_left.mp hdisj hz'.1 (Dv.relativeInterior_subset h)
    · have hz' := rimv.subset hzv
      rcases hcontact ⟨hz, Dv.subset_surface hz'.1⟩ with h | h
      · exact disjoint_left.mp hdisj (Du.relativeInterior_subset h) hz'.1
      · exact h.2 hz'.2
  refine ⟨Du, Dv, huSub, hvSub, hcaps, hdisj, hsep, η, ?_,
    hthick.trans sdiff_subset, hcontact, hrims⟩
  exact ⟨lt_min hδ (half_pos hρ), (min_le_right _ _).trans_lt (half_lt_self hρ)⟩

end RauzyN4.BingBridgeEndpointDisks
