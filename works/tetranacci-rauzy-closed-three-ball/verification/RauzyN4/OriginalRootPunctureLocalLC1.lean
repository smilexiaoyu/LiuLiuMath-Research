import RauzyN4.OriginalRootLocalH2GeometricCertificates
import RauzyN4.OriginalRootLC1Final
import RauzyN4.OriginalRootANRFinal
import DifferentialGeometry.Topology.Covering.SemilocallySimplyConnected

/-! Actual deleted-point ANR and local one-connected geometry for every unchanged original root.
All extensions and homotopies remain in the SAME punctured original root: verified uniform root
fillings avoid the deleted point by a strict distance margin. This is local geometry only; it does
not prove global punctured H1=0, the local-H2 two-type profile, root disks, S2, or ClosedThreeBall. -/

noncomputable section
open Set Filter Topology Metric
open DifferentialGeometry.Geometry.Riemannian.Topology
namespace RauzyN4.PunctureGeometry
set_option maxHeartbeats 4000000

abbrev Puncture (r : Fin 12) (x : rootContact r) :=
  OriginalIntegralHomology.puncturedRoot r x

theorem puncture_center_distance_pos (r : Fin 12) (x : rootContact r)
    (y : Puncture r x) : 0 < dist y.val x := by
  exact dist_pos.mpr y.property

def liftAvoidingHomotopy {r : Fin 12} {x : rootContact r}
    {a : Puncture r x} {p q : Path a a}
    (H : (p.map continuous_subtype_val).Homotopy
      (q.map continuous_subtype_val))
    (havoid : ∀ z, H z ≠ x) : p.Homotopy q where
  toFun z := ⟨H z, havoid z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.map_zero_left t)
  map_one_left t := Subtype.ext (H.map_one_left t)
  prop' t z hz := Subtype.ext (H.prop t z hz)

def punctureInclusion (r : Fin 12) (x : rootContact r) :
    C(Puncture r x, rootContact r) :=
  ⟨Subtype.val,continuous_subtype_val⟩

theorem rootPuncture_metricANE (r : Fin 12) (x : rootContact r) :
    ANR.MetricANE (Puncture r x) := by
  intro Y _ A hA f
  let froot : C(A,rootContact r) := (punctureInclusion r x).comp f
  obtain ⟨F,hF⟩ := OriginalExtensor.original_root_absolute_extension r A hA froot
  let U : Set Y := F ⁻¹' ({x}ᶜ : Set (rootContact r))
  have hU : IsOpen U := isOpen_compl_singleton.preimage F.continuous
  have hAU : A ⊆ U := by
    intro a ha
    have he : F a = froot ⟨a,ha⟩ :=
      congrArg (fun q : C(A,rootContact r) => q ⟨a,ha⟩) hF
    change F a ≠ x
    rw [he]
    exact (f ⟨a,ha⟩).property
  let G : C(U,Puncture r x) :=
    ⟨fun y => ⟨F y.val,y.property⟩,
      (F.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨U,hU,hAU,G,?_⟩
  intro a
  apply Subtype.ext
  exact congrArg (fun q : C(A,rootContact r) => q a) hF

theorem rootPuncture_metricANR (r : Fin 12) (x : rootContact r) :
    ANR.MetricANR (Puncture r x) :=
  ANR.metricANE_implies_ANR (rootPuncture_metricANE r x)

theorem rootPuncture_locallyPathConnectedSpace
    (r : Fin 12) (x : rootContact r) :
    LocallyPathConnectedSpace (Puncture r x) := by
  letI : LocallyPathConnectedSpace (rootContact r) :=
    rootContact_locallyPathConnectedSpace r
  exact isOpen_compl_singleton.locallyPathConnectedSpace

theorem rootPuncture_pathConnectedSpace
    (r : Fin 12) (x : rootContact r) :
    PathConnectedSpace (Puncture r x) :=
  OriginalIntegralHomology.original_punctured_root_pathConnectedSpace r x

theorem rootPuncture_small_loops_contract
    (r : Fin 12) (x : rootContact r) (y : Puncture r x) :
    ∃ δ > 0, ∀ p : Path y y,
      (∀ t : unitInterval, dist (p t) y < δ) →
      Nonempty (p.Homotopy (Path.refl y)) := by
  let ε := dist y.val x / 2
  have hε : 0 < ε := div_pos (puncture_center_distance_pos r x y) (by norm_num)
  obtain ⟨δ,hδ,_,hfill⟩ := original_roots_uniform_LC1 ε hε
  refine ⟨δ,hδ,?_⟩
  intro p hp
  let q : Path y.val y.val := p.map continuous_subtype_val
  have hq : ∀ t : unitInterval, dist (q t) y.val < δ := by
    intro t
    exact hp t
  obtain ⟨H,hH⟩ := hfill r y.val y.val q hq
  have havoid : ∀ z, H z ≠ x := by
    intro z hz
    have hb := hH z
    rw [hz] at hb
    have hd := puncture_center_distance_pos r x y
    dsimp [ε] at hb
    rw [dist_comm] at hb
    linarith
  have hrmap : (Path.refl y).map continuous_subtype_val=Path.refl y.val := by
    apply Path.ext
    funext t
    rfl
  let Hroot : (p.map continuous_subtype_val).Homotopy
      ((Path.refl y).map continuous_subtype_val) :=
    H.cast rfl hrmap.symm
  have havoidRoot : ∀ z, Hroot z ≠ x := by
    intro z
    exact havoid z
  exact ⟨liftAvoidingHomotopy (p:=p) (q:=Path.refl y) Hroot havoidRoot⟩

theorem rootPuncture_small_circle_extensions
    (r : Fin 12) (x : rootContact r) (y : Puncture r x) :
    ∃ δ > 0, ∀ f : C(PathDisk.Sphere, Puncture r x),
      (∀ z : PathDisk.Sphere, dist (f z) y < δ) →
      ∃ F : C(PathDisk.Disk, Puncture r x),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f := by
  let ε := dist y.val x / 2
  have hε : 0 < ε := div_pos (puncture_center_distance_pos r x y) (by norm_num)
  obtain ⟨δ,hδ,_,hfill⟩ := original_roots_uniform_circle_extensions ε hε
  refine ⟨δ,hδ,?_⟩
  intro f hf
  let froot : C(PathDisk.Sphere, rootContact r) :=
    ⟨fun z => (f z).val, continuous_subtype_val.comp f.continuous⟩
  have hfroot : ∀ z : PathDisk.Sphere, dist (froot z) y.val < δ := by
    intro z
    exact hf z
  obtain ⟨F,hF,hbound⟩ := hfill r y.val froot hfroot
  have havoid : ∀ z, F z ≠ x := by
    intro z hz
    have hb := hbound z
    rw [hz] at hb
    have hd := puncture_center_distance_pos r x y
    dsimp [ε] at hb
    rw [dist_comm] at hb
    linarith
  let G : C(PathDisk.Disk, Puncture r x) :=
    ⟨fun z => ⟨F z,havoid z⟩,F.continuous.subtype_mk _⟩
  refine ⟨G,?_⟩
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  exact ContinuousMap.congr_fun hF z

theorem rootPuncture_semilocallySimplyConnectedSpace
    (r : Fin 12) (x : rootContact r) :
    SemilocallySimplyConnectedSpace (Puncture r x) := ⟨by
  intro y
  obtain ⟨δ,hδ,hcontract⟩ := rootPuncture_small_loops_contract r x y
  refine ⟨Metric.ball y δ, Metric.ball_mem_nhds y hδ,?_⟩
  intro γ hγ
  have hsmall : ∀ t : unitInterval, dist (γ t) y < δ := by
    intro t
    have ht : γ t ∈ Set.range γ.toContinuousMap := by
      exact ⟨t,by simp [Path.coe_toContinuousMap]⟩
    exact hγ ht
  obtain ⟨H⟩ := hcontract γ hsmall
  exact Quotient.sound ⟨H⟩
⟩

end RauzyN4.PunctureGeometry
