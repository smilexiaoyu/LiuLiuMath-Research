import RauzyN4.FrozenRetractiveCompressionGoal

/-! Component retractions compose across actual finite carriers. The final
connected component chooses its actual owner in the intermediate carrier;
no retraction onto a disconnected full cut is asserted. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ComponentRetractionComposition
open MixedCoreGoal RetractiveCompressionGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem reflexive (A:MultiCoreIn U):ComponentRetractions A A:=by
  refine ⟨Subset.rfl,?_⟩
  intro c
  obtain ⟨x,hx⟩:=(isConnected_connectedComponentComplex_space A.complex c).nonempty
  exact InteriorHandlePi1.exists_retraction_of_clopen_subcarrier
    (ActualCoreComponents.component_subset A.complex c)
    (InteriorHandlePi1.isClopen_component_in_carrier A.complex c) ⟨x,hx⟩

theorem transitive {A B T:MultiCoreIn U}(hAB:ComponentRetractions A B)
    (hBT:ComponentRetractions B T):ComponentRetractions A T:=by
  refine ⟨hBT.subset.trans hAB.subset,?_⟩
  intro c
  let P: Set E:=(connectedComponentComplex T.complex c).space
  have hPT:P⊆T.carrier:=ActualCoreComponents.component_subset T.complex c
  obtain ⟨x,hx⟩:=(isConnected_connectedComponentComplex_space T.complex c).nonempty
  obtain ⟨a,hxa⟩:=mem_iUnion.mp ((iUnion_connectedComponentComplex_space B.complex).symm.subset
    (hBT.subset (hPT hx)))
  have hPa:P⊆(connectedComponentComplex B.complex a).space:=
    MixedCoreDiskGeometry.connected_subset_component_of_meets B.complex a
      (isConnected_connectedComponentComplex_space T.complex c) (hPT.trans hBT.subset) ⟨x,hx,hxa⟩
  obtain ⟨r,hr⟩:=hAB.retract a
  obtain ⟨s,hs⟩:=hBT.retract c
  let j:C((connectedComponentComplex B.complex a).space,B.carrier):=
    ContinuousMap.inclusion (ActualCoreComponents.component_subset B.complex a)
  refine ⟨s.comp (j.comp r),?_⟩
  intro y
  have he:Set.inclusion ((ActualCoreComponents.component_subset T.complex c).trans
      (hBT.subset.trans hAB.subset)) y=
    Set.inclusion ((ActualCoreComponents.component_subset B.complex a).trans hAB.subset)
      (⟨y.val,hPa y.property⟩:(connectedComponentComplex B.complex a).space):=rfl
  change s (j (r _))=y
  rw [he,hr]
  exact hs y

theorem component_injective {A T:MultiCoreIn U}(h:ComponentRetractions A T)
    (c:ConnectedComponents T.carrier)(x:(connectedComponentComplex T.complex c).space):
    Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion
      ((ActualCoreComponents.component_subset T.complex c).trans h.subset)) x):=by
  obtain ⟨r,hr⟩:=h.retract c
  exact injective_fundamentalGroup_map_of_leftInverse _ r hr x

theorem component_loops_reflected {A T:MultiCoreIn U}(h:ComponentRetractions A T)
    (c:ConnectedComponents T.carrier)(x:(connectedComponentComplex T.complex c).space)(a b:Path x x):
    (a.map (continuous_inclusion ((ActualCoreComponents.component_subset T.complex c).trans h.subset))).Homotopic
      (b.map (continuous_inclusion ((ActualCoreComponents.component_subset T.complex c).trans h.subset))) ↔ a.Homotopic b:=by
  constructor
  · intro hab
    apply Path.Homotopic.Quotient.eq.mp
    apply component_injective h c x
    exact Path.Homotopic.Quotient.eq.mpr hab
  · intro hab
    exact hab.map (ContinuousMap.inclusion ((ActualCoreComponents.component_subset T.complex c).trans h.subset))

end RauzyN4.ComponentRetractionComposition
