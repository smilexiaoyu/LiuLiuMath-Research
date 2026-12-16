import RauzyN4.R148ActualRecursiveOpenPortPieceContractions

/-! Whole disk traces, with all retained rim points.  The complete model
open disk is retained as a proved hypothesis here; the actual macro
application proves it using the two literal whole cells.  No frontier
avoidance is inferred from a closed-disk model alone. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148DiskTraceContractions
open R148ActualRecursiveOpenPortPieceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {X : Type} [TopologicalSpace X] {K : Set X}

def traceDomain (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X) : Set ↥ModelDisk :=
  {u | (E u : X) ∈ U}

/-- Value-preserving coordinates for the ENTIRE intersection, not a smaller
open-disk substitute. -/
def traceHomeomorph (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X) :
    ↥(traceDomain E U) ≃ₜ ↥(K ∩ U) := by
  exact {
    toFun := fun u => ⟨(E (u : ↥ModelDisk) : X),
      ⟨(E (u : ↥ModelDisk)).property,u.property⟩⟩
    invFun := fun x => ⟨E.symm ⟨(x : X),x.property.1⟩, by
      change (E (E.symm ⟨(x : X),x.property.1⟩) : X) ∈ U
      simpa only [Homeomorph.apply_symm_apply] using x.property.2⟩
    left_inv := fun u => by
      apply Subtype.ext
      exact E.symm_apply_apply (u : ↥ModelDisk)
    right_inv := fun x => by
      apply Subtype.ext
      exact congrArg (fun y : ↥K => (y : X)) (E.apply_symm_apply ⟨(x : X),x.property.1⟩)
    continuous_toFun :=
      (continuous_subtype_val.comp (E.continuous.comp continuous_subtype_val)).subtype_mk _
    continuous_invFun :=
      (E.symm.continuous.comp
        (continuous_subtype_val.subtype_mk (fun x => x.property.1))).subtype_mk
          (fun x => by
            change (E (E.symm ⟨(x : X),x.property.1⟩) : X) ∈ U
            simpa only [Homeomorph.apply_symm_apply] using x.property.2) }

@[simp] theorem traceHomeomorph_value (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (u : ↥(traceDomain E U)) :
    (traceHomeomorph E U u : X) = (E (u : ↥ModelDisk) : X) := rfl

def traceCentre (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) : ↥(K ∩ U) :=
  traceHomeomorph E U (radialDomainCentre (traceDomain E U) h)

/-- A constructed homotopy whose target type is the same actual trace. -/
def traceContraction (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) :
    (ContinuousMap.id ↥(K ∩ U)).Homotopy
      (ContinuousMap.const ↥(K ∩ U) (traceCentre E U h)) := by
  let e := traceHomeomorph E U
  let H := radialDomainHomotopy (traceDomain E U) h
  refine {
    toFun := fun tx => e (H (tx.1,e.symm tx.2))
    continuous_toFun := e.continuous.comp
      (H.continuous.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))
    map_zero_left := ?_
    map_one_left := ?_ }
  · intro x
    exact (congrArg e (H.map_zero_left (e.symm x))).trans (e.apply_symm_apply x)
  · intro x
    exact congrArg e (H.map_one_left (e.symm x))

theorem traceContraction_fixed (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) (t : unitInterval) :
    traceContraction E U h (t,traceCentre E U h) = traceCentre E U h := by
  change traceHomeomorph E U
    (radialDomainHomotopy (traceDomain E U) h
      (t,(traceHomeomorph E U).symm
        (traceHomeomorph E U (radialDomainCentre (traceDomain E U) h)))) = _
  rw [Homeomorph.symm_apply_apply,radialDomainHomotopy_fixed]
  rfl

theorem traceContraction_positive (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) (t : unitInterval) (ht : 0 < (t : ℝ))
    (x : ↥(K ∩ U)) :
    (traceContraction E U h (t,x) : X) ∈
      (fun u : ↥ModelDisk => (E u : X)) '' modelOpenDisk := by
  let u := (traceHomeomorph E U).symm x
  exact ⟨radialModelPoint t (u : ↥ModelDisk),radialModelPoint_positive t ht _,rfl⟩

theorem trace_contractible (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) : ContractibleSpace ↥(K ∩ U) :=
  (contractible_iff_id_nullhomotopic ↥(K ∩ U)).mpr
    ⟨traceCentre E U h,⟨traceContraction E U h⟩⟩

theorem trace_simplyConnected (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U) : SimplyConnectedSpace ↥(K ∩ U) := by
  letI := trace_contractible E U h
  infer_instance

/-- Entire supplied circle trace, filled in the same complete relative
intersection. The whole-disk retention premise is essential. -/
theorem trace_circle_filling (E : ↥ModelDisk ≃ₜ ↥K) (U : Set X)
    (h : modelOpenDisk ⊆ traceDomain E U)
    (f : C(PathDisk.Sphere,X)) (hf : range f ⊆ K ∩ U) :
    ∃ F : C(PathDisk.Disk,X),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ K ∩ U := by
  let fc : C(PathDisk.Sphere,↥(K ∩ U)) :=
    ⟨fun z => ⟨f z,hf ⟨z,rfl⟩⟩,f.continuous.subtype_mk _⟩
  let H := traceContraction E U h
  let J : fc.Homotopy (ContinuousMap.const _ (traceCentre E U h)) := {
    toFun := fun tz => H (tz.1,fc tz.2)
    continuous_toFun := H.continuous.comp (continuous_fst.prodMk (fc.continuous.comp continuous_snd))
    map_zero_left := fun z => H.map_zero_left (fc z)
    map_one_left := fun z => H.map_one_left (fc z) }
  obtain ⟨g,hg⟩ := DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic
    (E := ℂ) (show fc.Nullhomotopic from ⟨traceCentre E U h,⟨J⟩⟩)
  let F : C(PathDisk.Disk,X) :=
    ⟨fun z => (g z : X),continuous_subtype_val.comp g.continuous⟩
  refine ⟨F,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    exact congrArg (fun k : C(PathDisk.Sphere,↥(K ∩ U)) => (k z : X)) hg
  · rintro x ⟨z,rfl⟩
    exact (g z).property

end RauzyN4.R148DiskTraceContractions
