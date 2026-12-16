import RauzyN4.FrozenCompletionSurfaceFactorGoal
import RauzyN4.CompletionBoundaryRetraction

/-! Actual component neighborhoods and retractions are produced from the
whole-boundary collapse. The target is the literal previously constructed
closed surface component, not an arbitrary topological space S. -/
noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
namespace RauzyN4.ActualSurfaceNeighborhood
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal CompletionSurfaceFactorGoal
open ActualCompletionBoundaryComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem exists_actual_surface_neighborhood {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c) (i : ComponentIndex c) :
    Nonempty (SurfaceNeighborhood c i) := by
  obtain ⟨W,hW,hBW,hWU,r,hr,H,hzero,hone,hfixed⟩ :=
    CompletionBoundaryRetraction.original_frozen_goal X c bc univ isOpen_univ (subset_univ _)
  let S : Set ↥W := r ⁻¹' componentSet c i
  have hS : IsOpen S := (componentSet_clopen c bc i).isOpen.preimage r.continuous
  let V : Set c.Carrier := Subtype.val '' S
  have hV : IsOpen V := hW.isOpenEmbedding_subtypeVal.isOpenMap _ hS
  have hVW : V ⊆ W := by
    rintro x ⟨w,hw,rfl⟩
    exact w.property
  let lift : C(↥V,↥W) := ContinuousMap.inclusion hVW
  have hlift (x : ↥V) : r (lift x) ∈ componentSet c i := by
    obtain ⟨w,hw,he⟩ := x.property
    have he' : lift x = w := Subtype.ext he.symm
    rw [he']
    exact hw
  let retr : C(↥V,↥(componentSet c i)) :=
    ⟨fun x => ⟨r (lift x),hlift x⟩,(r.continuous.comp lift.continuous).subtype_mk _⟩
  have hcontains : componentImage c i ⊆ V := by
    rintro x ⟨b,hbi,rfl⟩
    refine ⟨⟨b.val,hBW b.property⟩,?_,rfl⟩
    change r ⟨b.val,hBW b.property⟩ ∈ componentSet c i
    rw [hr b (hBW b.property)]
    exact hbi
  have htrace : V ∩ c.coreᶜ = componentImage c i := by
    ext y
    constructor
    · intro hy
      let b : ActualBoundary c := ⟨y,hy.2⟩
      have hi := hlift (⟨y,hy.1⟩ : ↥V)
      have he : r (lift ⟨y,hy.1⟩) = b := hr b (hVW hy.1)
      rw [he] at hi
      exact ⟨b,hi,rfl⟩
    · rintro hy
      obtain ⟨b,hbi,he⟩ := hy
      exact ⟨hcontains ⟨b,hbi,he⟩,he ▸ b.property⟩
  let hom : (⟨Subtype.val,continuous_subtype_val⟩ : C(↥V,c.Carrier)).Homotopy
      ((componentVal c i).comp retr) := {
    toFun := fun p => (H (p.1,lift p.2)).val
    continuous_toFun := continuous_subtype_val.comp
      (H.continuous.comp (continuous_fst.prodMk (lift.continuous.comp continuous_snd)))
    map_zero_left := fun x => hzero (lift x)
    map_one_left := fun x => hone (lift x) }
  refine ⟨⟨V,hV,hcontains,htrace,retr,?_,hom⟩⟩
  intro b hb
  apply Subtype.ext
  exact hr b.val (hVW hb)

end RauzyN4.ActualSurfaceNeighborhood
