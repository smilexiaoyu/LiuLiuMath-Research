import RauzyN4.OrdinaryBasedImage
import RauzyN4.MixedTraceComponentSources

/-! One fixed anchor and one fixed ambient connector for every actual component.

Finite disjoint connected polyhedral covers are reindexed by the actual
connected components, preserving the exact ordinary subgroup ranges. No
arbitrary ambient change of connector or normal closure is used.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OrdinaryComponentMarking

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceComponentSources
open ActualBoundaryComplexity OrdinaryBasedImage
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- A single actual source point and a single actual ambient connector. -/
structure MarkedSubset (b : U) (S : Set E) (hSU : S ⊆ U) where
  point : S
  connector : Path b (ContinuousMap.inclusion hSU point)

def MarkedSubset.image {b : U} {S : Set E} {hSU : S ⊆ U}
    (m : MarkedSubset b S hSU) : Subgroup (FundamentalGroup U b) :=
  (transportedMap (ContinuousMap.inclusion hSU) m.point m.connector).range

/-- Changing only the equal carrier retains the same point and path. -/
def MarkedSubset.cast {b : U} {S T : Set E} {hSU : S ⊆ U}
    (m : MarkedSubset b S hSU) (hST : S = T) (hTU : T ⊆ U) :
    MarkedSubset b T hTU := by
  subst T
  exact m

@[simp] theorem MarkedSubset.image_cast {b : U} {S T : Set E} {hSU : S ⊆ U}
    (m : MarkedSubset b S hSU) (hST : S = T) (hTU : T ⊆ U) :
    (m.cast hST hTU).image = m.image := by
  subst T
  rfl

abbrev componentSet (C : MultiCoreIn U) (c : ConnectedComponents C.carrier) : Set E :=
  (connectedComponentComplex C.complex c).space

def componentInside (C : MultiCoreIn U) (c : ConnectedComponents C.carrier) :
    componentSet C c ⊆ U :=
  (ActualCoreComponents.component_subset C.complex c).trans C.inside

/-- Exactly one marked source for each of the actual whole-core components. -/
def ComponentMarking (C : MultiCoreIn U) (b : U) :=
  ∀ c : ConnectedComponents C.carrier,
    MarkedSubset b (componentSet C c) (componentInside C c)

def familyLoops {b : U} {ι : Type} {P : ι → Set E} {hPU : ∀ i, P i ⊆ U}
    (m : ∀ i, MarkedSubset b (P i) (hPU i)) : Set (FundamentalGroup U b) :=
  {g | ∃ i, g ∈ (m i).image}

def ComponentMarking.loops {C : MultiCoreIn U} {b : U}
    (m : ComponentMarking C b) : Set (FundamentalGroup U b) := familyLoops m

def ComponentMarking.group {C : MultiCoreIn U} {b : U}
    (m : ComponentMarking C b) : Subgroup (FundamentalGroup U b) :=
  Subgroup.closure m.loops

def remainderLoops {C : MultiCoreIn U} {b : U}
    (m : ComponentMarking C b) (a : ConnectedComponents C.carrier) :
    Set (FundamentalGroup U b) := {g | ∃ c, c ≠ a ∧ g ∈ (m c).image}

theorem ComponentMarking.loops_eq_selected_union {C : MultiCoreIn U} {b : U}
    (m : ComponentMarking C b) (a : ConnectedComponents C.carrier) :
    m.loops = ((m a).image : Set (FundamentalGroup U b)) ∪ remainderLoops m a := by
  ext g
  constructor
  · rintro ⟨c, hc⟩
    by_cases hca : c = a
    · subst c
      exact Or.inl hc
    · exact Or.inr ⟨c, hca, hc⟩
  · rintro (ha | ⟨c, hca, hc⟩)
    · exact ⟨a, ha⟩
    · exact ⟨c, hc⟩

/-- A finite exact component cover yields one fixed marking on every actual
component. Equality of the union of ordinary ranges is retained literally. -/
theorem exists_marking_of_cover
    (C : MultiCoreIn U) (b : U) {ι : Type} [Fintype ι]
    (P : ι → Set E) (hPU : ∀ i, P i ⊆ U)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hcover : (⋃ i, P i) = C.carrier)
    (m : ∀ i, MarkedSubset b (P i) (hPU i)) :
    ∃ M : ComponentMarking C b, M.loops = familyLoops m := by
  obtain ⟨e, he⟩ := exists_component_equiv_of_disjoint_connected_cover
    C.complex P hpoly hconn hdis hcover
  have hset (c : ConnectedComponents C.carrier) :
      P (e.symm c) = componentSet C c := by
    simpa only [e.apply_symm_apply] using (he (e.symm c)).symm
  let M : ComponentMarking C b := fun c =>
    (m (e.symm c)).cast (hset c) (componentInside C c)
  refine ⟨M, ?_⟩
  ext g
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨e.symm c, ?_⟩
    simpa only [M, MarkedSubset.image_cast] using hc
  · rintro ⟨i, hi⟩
    refine ⟨e i, ?_⟩
    change g ∈ ((m (e.symm (e i))).cast (hset (e i)) (componentInside C (e i))).image
    rw [MarkedSubset.image_cast]
    have hidx : e.symm (e i) = i := e.symm_apply_apply i
    rw [hidx]
    exact hi

/-- A connected initial source supplies the marking, keeping its prescribed
original point and original connector at its unique actual component. -/
theorem exists_marking_of_connected
    (C : MultiCoreIn U) (b : U) (hC : IsConnected C.carrier)
    (x : C.carrier) (p : Path b (ContinuousMap.inclusion C.inside x)) :
    ∃ M : ComponentMarking C b,
      M.group = (transportedMap (ContinuousMap.inclusion C.inside) x p).range := by
  let m : MarkedSubset b C.carrier C.inside := ⟨x, p⟩
  let M : ComponentMarking C b := fun c =>
    m.cast (ActualCoreComponents.component_space_eq_of_connected C.complex hC c).symm
      (componentInside C c)
  have hloop : M.loops = (m.image : Set (FundamentalGroup U b)) := by
    ext g
    constructor
    · rintro ⟨c, hc⟩
      change g ∈ m.image
      change g ∈ (m.cast
        (ActualCoreComponents.component_space_eq_of_connected C.complex hC c).symm
          (componentInside C c)).image at hc
      rw [MarkedSubset.image_cast] at hc
      exact hc
    · intro hg
      change g ∈ m.image at hg
      refine ⟨ConnectedComponents.mk x, ?_⟩
      change g ∈ (m.cast
        (ActualCoreComponents.component_space_eq_of_connected C.complex hC
          (ConnectedComponents.mk x)).symm
          (componentInside C (ConnectedComponents.mk x))).image
      rw [MarkedSubset.image_cast]
      exact hg
  refine ⟨M, ?_⟩
  change Subgroup.closure M.loops = m.image
  rw [hloop, OrdinaryBasedImage.closure_subgroup]

end RauzyN4.OrdinaryComponentMarking
