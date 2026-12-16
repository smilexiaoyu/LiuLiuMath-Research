import RauzyN4.R148ConvexTraceRelativeHomotopy

/-! Reusable seam-fixed contraction for an actual disk cut onto one actual
retained arc. Strict arc parameters and the whole open disk are explicit
geometric premises; endpoints are kept precisely as retained, not chosen. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ArcTraceRelativeCollapse
open R148ConvexTraceRelativeHomotopy R148DiskTraceContractions
open R148ActualRecursiveOpenPortPieceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- A closed arc inside the actual disk trace retracts through real interval
coordinates. No assumption about which of its two endpoints survives. -/
theorem arc_trace_seam_fixed {X : Type} [MetricSpace X]
    (K U : Set X) (E : ↥ModelDisk ≃ₜ ↥K)
    (hE : modelOpenDisk ⊆ traceDomain E U)
    (j : C(unitInterval,X)) (hj : Function.Injective j)
    (hstrict : ∀ t : unitInterval, (0:ℝ) < t → (t:ℝ) < 1 → j t ∈ U)
    (hseam : range j ∩ U ⊆ K) :
    ∃ r : C(↥(K ∩ U),↥(K ∩ U)),
      ∃ H : (ContinuousMap.id ↥(K ∩ U)).Homotopy r,
        (∀ x, (r x:X) ∈ range j) ∧
        (∀ x : ↥(K ∩ U), (x:X) ∈ range j → ∀ t : unitInterval, H (t,x) = x) := by
  let P : Set unitInterval := j ⁻¹' U
  let T : Set ℝ := Subtype.val '' P
  have hlo : Ioo (0:ℝ) 1 ⊆ T := by
    intro t ht
    exact ⟨⟨t,ht.1.le,ht.2.le⟩,hstrict _ ht.1 ht.2,rfl⟩
  have hhi : T ⊆ Icc (0:ℝ) 1 := by
    rintro _ ⟨t,_,rfl⟩
    exact t.property
  have hT : OrdConnected T := interval_sandwich_ordConnected T hlo hhi
  have hn : T.Nonempty := ⟨1/2,hlo (by constructor <;> norm_num)⟩
  have hemb : IsClosedEmbedding j := j.continuous.isClosedEmbedding hj
  have him : j '' P = range j ∩ U := by
    change j '' (j ⁻¹' U) = _
    rw [image_preimage_eq_inter_range,inter_comm]
  let e0 : ↥T ≃ₜ ↥(range j ∩ U) :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage P).symm.trans
      ((hemb.isEmbedding.homeomorphImage P).trans (Homeomorph.setCongr him))
  let S : Set ↥(K ∩ U) := Subtype.val ⁻¹' range j
  have hS : IsClosed S := (isCompact_range j.continuous).isClosed.preimage continuous_subtype_val
  let e1 : ↥S ≃ₜ ↥(range j ∩ U) := {
    toFun := fun x => ⟨x.val.val,x.property,x.val.property.2⟩
    invFun := fun x => ⟨⟨x.val,hseam x.property,x.property.2⟩,x.property.1⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }
  obtain ⟨r,hr⟩ := interval_seam_retraction S hS T hT hn (e0.trans e1.symm)
  let R : C(↥(K ∩ U),↥(K ∩ U)) :=
    ⟨fun x => (r x).val,continuous_subtype_val.comp r.continuous⟩
  let D := flatDomain (traceDomain E U)
  have hD : Convex ℝ D := flatDomain_convex _ hE
  let e := flatTraceHomeomorph K U E
  refine ⟨R,coordinateHomotopy D hD e R,fun x => (r x).property,?_⟩
  intro x hx t
  exact coordinateHomotopy_fixed D hD e R x
    (congrArg (fun a : ↥S => a.val) (hr ⟨x,hx⟩)) t

end RauzyN4.R148ArcTraceRelativeCollapse
