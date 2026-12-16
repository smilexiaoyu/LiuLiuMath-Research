import RauzyN4.FrozenLocalIntegerKernelGoal
import RauzyN4.ComponentIntegerFillingCertified

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.LocalIntegerHomologyControl
open R148ActualEuclideanBoundarySphere LocalIntegerKernelGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem zero_of_factor {X Y Z W : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W]
    (f : C(X,Y)) (g : C(Y,Z)) (h : C(Z,W))
    (hg : integralSingularHomologyMap 1 g = 0) :
    integralSingularHomologyMap 1 (h.comp (g.comp f)) = 0 := by
  rw [integralSingularHomologyMap_comp, integralSingularHomologyMap_comp,
    hg, LinearMap.zero_comp, LinearMap.comp_zero]

/-- The original local domain O is fixed. Restriction does not replace it
by a merely homeomorphic neighborhood, and all maps are literal inclusions. -/
theorem inter_open {U O : Set Space3} {p : Space3}
    (h : LocalIntegerH1At U p) (hO : IsOpen O) (hp : p ∈ O) :
    LocalIntegerH1At (U ∩ O) p := by
  intro s hs
  obtain ⟨b,hb,hbO⟩ := Metric.isOpen_iff.mp hO p hp
  obtain ⟨r,hr,hrt,hzero⟩ := h (min s b) (lt_min hs hb)
  have hrs : r ≤ s := hrt.trans (min_le_left _ _)
  let f : C(↥((U ∩ O) ∩ Metric.ball p r), ↥(U ∩ Metric.ball p r)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hx.1.1,hx.2⟩), continuous_inclusion _⟩
  let k : C(↥(U ∩ Metric.ball p (min s b)), ↥((U ∩ O) ∩ Metric.ball p s)) :=
    ⟨Set.inclusion (fun _ hx =>
      ⟨⟨hx.1,hbO (Metric.ball_subset_ball (min_le_right s b) hx.2)⟩,
        Metric.ball_subset_ball (min_le_left s b) hx.2⟩), continuous_inclusion _⟩
  have he : k.comp ((ballInclusion U p hrt).comp f) =
      ballInclusion (U ∩ O) p hrs := by ext x; rfl
  exact ⟨r,hr,hrs,he ▸ zero_of_factor f (ballInclusion U p hrt) k hzero⟩

/-- A single source radius precedes ALL centers on a compact image. The
proof factors actual inclusions through a Lebesgue-selected original center. -/
theorem compact_uniform (U C : Set Space3) (hC : IsCompact C)
    (h : ∀ p ∈ C, LocalIntegerH1At U p) (s : ℝ) (hs : 0 < s) :
    ∃ r : ℝ, 0 < r ∧ ∃ hrs : r ≤ s,
      ∀ p ∈ C, integralSingularHomologyMap 1 (ballInclusion U p hrs) = 0 := by
  have hs3 : 0 < s / 3 := by positivity
  choose r hr hrs3 hz using fun p : C => h p p.property (s/3) hs3
  obtain ⟨δ,hδ,hleb⟩ := lebesgue_number_lemma_of_metric (s := C)
    (c := fun p : C => Metric.ball p.val (r p)) hC (fun _ => Metric.isOpen_ball)
    (fun p hp => mem_iUnion.mpr ⟨⟨p,hp⟩,Metric.mem_ball_self (hr _)⟩)
  let η := min δ s
  have hη : 0 < η := lt_min hδ hs
  have hηs : η ≤ s := min_le_right _ _
  refine ⟨η,hη,hηs,?_⟩
  intro p hp
  obtain ⟨z,hzball⟩ := hleb p hp
  have hpz : dist p z.val < r z := hzball (Metric.mem_ball_self hδ)
  let f : C(↥(U ∩ Metric.ball p η), ↥(U ∩ Metric.ball z.val (r z))) :=
    ⟨Set.inclusion (fun _ hx =>
      ⟨hx.1,hzball (Metric.ball_subset_ball (min_le_left δ s) hx.2)⟩), continuous_inclusion _⟩
  have htarget : Metric.ball z.val (s/3) ⊆ Metric.ball p s := by
    intro y hy
    have hyz : dist y z.val < s/3 := hy
    have hzp : dist z.val p < s/3 := by
      simpa only [dist_comm] using hpz.trans_le (hrs3 z)
    exact (dist_triangle y z.val p).trans_lt (by linarith)
  let k : C(↥(U ∩ Metric.ball z.val (s/3)), ↥(U ∩ Metric.ball p s)) :=
    ⟨Set.inclusion (inter_subset_inter_right U htarget), continuous_inclusion _⟩
  have he : k.comp ((ballInclusion U z.val (hrs3 z)).comp f) =
      ballInclusion U p hηs := by ext x; rfl
  exact he ▸ zero_of_factor f (ballInclusion U z.val (hrs3 z)) k (hz z)

end RauzyN4.LocalIntegerHomologyControl
