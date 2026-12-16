import RauzyN4.HalfSpaceBoundaryCoordinates

/-! Restrict the actual completion half-space charts to the actual added
boundary. Both sides of the relative homeomorphism are produced explicitly. -/
noncomputable section
open Set Topology
open scoped Manifold
namespace RauzyN4.ActualCompletionBoundaryAtlas
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open HalfSpaceBoundaryCoordinates
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {X : Type} [TopologicalSpace X] (c : Completion X)

def sourceSet (e : OpenPartialHomeomorph c.Carrier Half3) : Set (ActualBoundary c) :=
  {z | z.val ∈ e.source}

def targetSet (e : OpenPartialHomeomorph c.Carrier Half3) : Set Plane2 :=
  {v | insertNormal v ∈ e.target}

theorem sourceSet_open (e : OpenPartialHomeomorph c.Carrier Half3) :
    IsOpen (sourceSet c e) := e.open_source.preimage continuous_subtype_val

theorem targetSet_open (e : OpenPartialHomeomorph c.Carrier Half3) :
    IsOpen (targetSet c e) := e.open_target.preimage continuous_insertNormal

theorem normal_zero (e : OpenPartialHomeomorph c.Carrier Half3)
    (h : ∀ z ∈ e.source, z ∈ c.core ↔ e z ∈ halfInterior)
    (z : ActualBoundary c) (hz : z.val ∈ e.source) : (e z.val).val 0 = 0 := by
  have hn : ¬ (0 : ℝ) < (e z.val).val 0 := fun hp => z.property ((h z.val hz).mpr hp)
  exact le_antisymm (le_of_not_gt hn) (e z.val).property

theorem inverse_not_core (e : OpenPartialHomeomorph c.Carrier Half3)
    (h : ∀ z ∈ e.source, z ∈ c.core ↔ e z ∈ halfInterior)
    (v : Plane2) (hv : insertNormal v ∈ e.target) :
    e.symm (insertNormal v) ∉ c.core := by
  intro hc
  have hh := (h _ (e.map_target hv)).mp hc
  rw [e.right_inv hv] at hh
  exact not_mem_interior v hh

def boundaryChartHomeomorph (e : OpenPartialHomeomorph c.Carrier Half3)
    (h : ∀ z ∈ e.source, z ∈ c.core ↔ e z ∈ halfInterior) :
    ↥(sourceSet c e) ≃ₜ ↥(targetSet c e) where
  toFun z := ⟨dropNormal (e z.val.val), by
    change insertNormal (dropNormal (e z.val.val)) ∈ e.target
    rw [insert_drop _ (normal_zero c e h z.val z.property)]
    exact e.map_source z.property⟩
  invFun v := ⟨⟨e.symm (insertNormal v.val),inverse_not_core c e h v.val v.property⟩,
    e.map_target v.property⟩
  left_inv z := by
    apply Subtype.ext
    apply Subtype.ext
    change e.symm (insertNormal (dropNormal (e z.val.val))) = z.val.val
    rw [insert_drop _ (normal_zero c e h z.val z.property)]
    exact e.left_inv z.property
  right_inv v := by
    apply Subtype.ext
    change dropNormal (e (e.symm (insertNormal v.val))) = v.val
    rw [e.right_inv v.property,drop_insert]
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_dropNormal.comp
      (e.continuousOn.comp_continuous
        (continuous_subtype_val.comp continuous_subtype_val) (fun z => z.property))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact e.continuousOn_symm.comp_continuous
      (continuous_insertNormal.comp continuous_subtype_val) (fun v => v.property)

/-- Local chart is made from two open subtype inclusions and the actual
boundary restriction homeomorphism. No boundary atlas is an input. -/
def boundaryChart (bc : BoundaryCharts halfInterior c) (z : ActualBoundary c) :
    OpenPartialHomeomorph (ActualBoundary c) Plane2 := by
  let e := (bc z.val z.property).choose
  have hz : z ∈ sourceSet c e := (bc z.val z.property).choose_spec.1
  letI : Nonempty ↥(sourceSet c e) := ⟨⟨z,hz⟩⟩
  let he := (bc z.val z.property).choose_spec.2
  let h := boundaryChartHomeomorph c e he
  letI : Nonempty ↥(targetSet c e) := ⟨h ⟨z,hz⟩⟩
  let a := (sourceSet_open c e).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ↥(sourceSet c e) → ActualBoundary c)
  let b := (targetSet_open c e).isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph
    (Subtype.val : ↥(targetSet c e) → Plane2)
  exact a.symm.trans (h.toOpenPartialHomeomorph.trans b)

theorem mem_boundaryChart_source (bc : BoundaryCharts halfInterior c)
    (z : ActualBoundary c) : z ∈ (boundaryChart c bc z).source := by
  dsimp only [boundaryChart]
  refine ⟨?_, ?_⟩
  · exact ⟨⟨z,(bc z.val z.property).choose_spec.1⟩,Set.mem_univ _,rfl⟩
  · exact ⟨Set.mem_univ _,Set.mem_univ _⟩

def boundaryAtlas (bc : BoundaryCharts halfInterior c) :
    ChartedSpace Plane2 (ActualBoundary c) where
  atlas := Set.range (boundaryChart c bc)
  chartAt := boundaryChart c bc
  mem_chart_source := mem_boundaryChart_source c bc
  chart_mem_atlas z := ⟨z,rfl⟩

end RauzyN4.ActualCompletionBoundaryAtlas
