import RauzyN4.CompletionInwardComposition

/-! Relative extension across the LITERAL interior. A compact prescribed
trace is fixed pointwise; an existing completion-valued extension is pushed
into the original open space without altering any boundary parameter. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.RelativeCompletionExtension
open CompletionGluing CompletionBoundaryCharts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem compact_trace_extension {X A Y : Type}
    [TopologicalSpace X] [TopologicalSpace A] [CompactSpace A] [TopologicalSpace Y]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (a : C(A,Y)) (u : C(A,X)) (F : C(Y,c.Carrier))
    (htrace : F.comp a = c.inclusion.comp u) :
    ∃ g : C(Y,X), g.comp a = u ∧
      ∃ H : F.Homotopy (c.inclusion.comp g),
        ∀ (t : unitInterval) (z : A), H (t,a z) = c.inclusion (u z) := by
  let K : Set c.Carrier := Set.range (c.inclusion.comp u)
  have hK : IsCompact K := isCompact_range (c.inclusion.comp u).continuous
  have hB : c.coreᶜ ⊆ Kᶜ := by
    intro x hx hxK
    obtain ⟨z,rfl⟩ := hxK
    exact hx ⟨u z,rfl⟩
  obtain ⟨P,hzero,hpos,hcore,hfixed,hstay⟩ :=
    CompletionInwardComposition.original_frozen_goal X c bc Kᶜ hK.isClosed.isOpen_compl hB
  let e : X ≃ₜ ↥c.core := c.open_embedding.isEmbedding.toHomeomorph
  let g : C(Y,X) := (e.symm : C(↥c.core,X)).comp
    ⟨fun y => ⟨P (1,F y),hpos 1 (F y) zero_lt_one⟩,
      (P.continuous.comp (continuous_const.prodMk F.continuous)).subtype_mk _⟩
  have hback (y : Y) : c.inclusion (g y) = P (1,F y) :=
    congrArg Subtype.val (e.apply_symm_apply _)
  have htz (z : A) : F (a z) = c.inclusion (u z) :=
    congrArg (fun f : C(A,c.Carrier) => f z) htrace
  have hfix (t : unitInterval) (z : A) : P (t,F (a z)) = c.inclusion (u z) := by
    rw [htz]
    exact hfixed t _ (fun hn => hn ⟨z,rfl⟩)
  have hg : g.comp a = u := by
    ext z
    apply c.open_embedding.injective
    exact (hback (a z)).trans (hfix 1 z)
  let H : F.Homotopy (c.inclusion.comp g) := {
    toFun := fun p => P (p.1,F p.2)
    continuous_toFun := P.continuous.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd))
    map_zero_left := fun y => hzero (F y)
    map_one_left := fun y => (hback y).symm }
  exact ⟨g,hg,H,hfix⟩

/-- Exact original circle parameter survives the completion-to-interior push. -/
theorem exact_disk_push {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (u : C(PathDisk.Sphere,X)) (F : C(PathDisk.Disk,c.Carrier))
    (hF : F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = c.inclusion.comp u) :
    ∃ g : C(PathDisk.Disk,X),
      g.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = u := by
  obtain ⟨g,hg,H,hfix⟩ := compact_trace_extension c bc
    (ContinuousMap.inclusion Metric.sphere_subset_closedBall) u F hF
  exact ⟨g,hg⟩

end RauzyN4.RelativeCompletionExtension
