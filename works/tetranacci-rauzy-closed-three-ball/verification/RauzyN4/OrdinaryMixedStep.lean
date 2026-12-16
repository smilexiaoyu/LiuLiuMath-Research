import RauzyN4.OrdinaryComponentReplacement
import RauzyN4.ActualOrdinarySurgery

/-! Exact ordinary marked images for every actual whole-core mixed step.

The changed component is reconstructed with coordinated source paths. All
unselected components keep their old markings. The exact finite cover is
reindexed onto every actual next component, and each extra loop retains
the existing actual geometric origin record.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OrdinaryMixedStep

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open OrdinaryBasedImage OrdinaryComponentMarking OrdinaryComponentReplacement
open ActualAmbientHandleImage ActualOrdinarySurgery HandleReconstructionGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

theorem familyLoops_singleton {b : U} {S : Set E} {hSU : S ⊆ U}
    (m : MarkedSubset b S hSU) :
    familyLoops (fun _ : PUnit => m) = (m.image : Set (FundamentalGroup U b)) := by
  ext g
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨PUnit.unit, h⟩⟩

theorem familyLoops_bool {b : U} {P : Bool → Set E} {hPU : ∀ i, P i ⊆ U}
    (m : ∀ i, MarkedSubset b (P i) (hPU i)) :
    familyLoops m = ((m false).image : Set (FundamentalGroup U b)) ∪
      ((m true).image : Set (FundamentalGroup U b)) := by
  ext g
  constructor
  · rintro ⟨i, hi⟩
    cases i
    · exact Or.inl hi
    · exact Or.inr hi
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩

/-- The actual step supplies the next marking, at most one actual extra
loop, and exact ordinary subgroup reconstruction for the entire old core. -/
theorem actual_step_supplement {next current : MultiCoreIn U}
    (h : ActualComponentMixedStep next current) (b : U)
    (M : ComponentMarking current b) :
    ∃ (N : ComponentMarking next b) (L : List (FundamentalGroup U b)),
      L.length ≤ 1 ∧ (∀ g ∈ L, ActualStepLoop next current b g) ∧
      M.group = Subgroup.closure (N.loops ∪ loopSet L) := by
  obtain ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon, hcases⟩ := h
  let A := connectedComponentComplex current.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
  have hAconn : IsConnected A.space :=
    isConnected_connectedComponentComplex_space current.complex a
  have hAB : Disjoint A.space B.space := by
    apply disjoint_left.mpr
    intro x hxA hxB
    exact (hBspace.subset hxB).2 hxA
  rcases hcases with hinner | houter
  · obtain ⟨hDA, hDfront, d, hsep, hnsep, hnext⟩ := hinner
    letI : Finite d.cut.faces := d.finite_faces.to_subtype
    have hcutB : Disjoint d.cut.space B.space := hAB.mono d.cut_in_core Subset.rfl
    rcases actual_cut_connected_or_separating hAconn d with hconnected | hseparating
    · obtain ⟨y, q, L, hlen, horigin, himage⟩ :=
        nonseparating_based_image_list hAconn d hconnected
          (coreToAmbient d) (M a).point (M a).connector
      let β : Path b (coreToAmbient d (cutInclusion d y)) :=
        (M a).connector.trans (q.map (coreToAmbient d).continuous)
      let P : PUnit → Set E := fun _ => d.cut.space
      let hPU : ∀ i, P i ⊆ U := fun _ => d.cut_in_open
      let marks : ∀ i, MarkedSubset b (P i) (hPU i) := fun _ => ⟨y, β⟩
      have hp : ∀ i, IsPolyhedron (P i) := fun _ => isPolyhedron_space d.cut
      have hc : ∀ i, IsConnected (P i) := fun _ => hconnected
      have hd : Pairwise fun i j => Disjoint (P i) (P j) := by
        intro i j hij
        exact (hij (Subsingleton.elim i j)).elim
      have hcover : next.carrier = (⋃ i, P i) ∪ B.space := by
        simpa only [P, iUnion_const] using hnext
      have hlocal : (M a).image = Subgroup.closure (familyLoops marks ∪ loopSet L) := by
        rw [show familyLoops marks = ((marks PUnit.unit).image : Set (FundamentalGroup U b))
          from familyLoops_singleton (marks PUnit.unit)]
        exact himage.symm
      obtain ⟨N, hN⟩ := exists_replacement_image current next b M a B.space hBspace
        P hPU hp hc hd (fun _ => hcutB) hcover marks L hlocal
      refine ⟨N, L, by omega, ?_, hN⟩
      intro g hg
      exact ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon,
        hDA, hDfront, d, hsep, hnsep, hnext,
        coordinated_origin_forget d (M a).point (M a).connector (horigin g hg)⟩
    · obtain ⟨c₀, c₁, hne, h₀, h₁⟩ := hseparating
      obtain ⟨hcutcover, y₀, y₁, q₀, q, hsource, himage⟩ :=
        separating_based_image hAconn d c₀ c₁ hne h₀ h₁
          (coreToAmbient d) (M a).point (M a).connector
      let β₀ : Path b (coreToAmbient d (componentInclusion d c₀ y₀)) :=
        (M a).connector.trans (q₀.map (coreToAmbient d).continuous)
      let β₁ : Path b (coreToAmbient d (componentInclusion d c₁ y₁)) :=
        β₀.trans (q.map (coreToAmbient d).continuous)
      let P : Bool → Set E
        | false => (connectedComponentComplex d.cut c₀).space
        | true => (connectedComponentComplex d.cut c₁).space
      let hPcut : ∀ i, P i ⊆ d.cut.space := fun i => match i with
        | false => ActualCutComponentPair.component_subset_cut d c₀
        | true => ActualCutComponentPair.component_subset_cut d c₁
      let hPU : ∀ i, P i ⊆ U := fun i => (hPcut i).trans d.cut_in_open
      let marks : ∀ i, MarkedSubset b (P i) (hPU i) := fun i => match i with
        | false => ⟨y₀, β₀⟩
        | true => ⟨y₁, β₁⟩
      have hp : ∀ i, IsPolyhedron (P i) := by
        intro i
        cases i
        · letI : Finite (connectedComponentComplex d.cut c₀).faces :=
            (connectedComponentComplex_faces_finite d.cut c₀).to_subtype
          exact isPolyhedron_space _
        · letI : Finite (connectedComponentComplex d.cut c₁).faces :=
            (connectedComponentComplex_faces_finite d.cut c₁).to_subtype
          exact isPolyhedron_space _
      have hc : ∀ i, IsConnected (P i) := by
        intro i
        cases i
        · exact isConnected_connectedComponentComplex_space d.cut c₀
        · exact isConnected_connectedComponentComplex_space d.cut c₁
      have hd : Pairwise fun i j => Disjoint (P i) (P j) := by
        intro i j hij
        cases i <;> cases j
        · exact (hij rfl).elim
        · exact pairwise_disjoint_connectedComponentComplex_space d.cut hne
        · exact (pairwise_disjoint_connectedComponentComplex_space d.cut hne).symm
        · exact (hij rfl).elim
      have hPcover : (⋃ i, P i) = d.cut.space := by
        apply Subset.antisymm
        · intro x hx
          obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
          exact hPcut i hxi
        · intro x hx
          rcases hcutcover.subset hx with hx | hx
          · exact mem_iUnion.mpr ⟨false, hx⟩
          · exact mem_iUnion.mpr ⟨true, hx⟩
      have hcover : next.carrier = (⋃ i, P i) ∪ B.space := by
        rw [hPcover]
        exact hnext
      have hlocal : (M a).image =
          Subgroup.closure (familyLoops marks ∪ loopSet ([] : List (FundamentalGroup U b))) := by
        rw [loopSet_nil, union_empty, familyLoops_bool]
        exact himage.symm
      obtain ⟨N, hN⟩ := exists_replacement_image current next b M a B.space hBspace
        P hPU hp hc hd (fun i => hcutB.mono (hPcut i) Subset.rfl)
        hcover marks [] hlocal
      exact ⟨N, [], by simp, by simp, hN⟩
  · obtain ⟨hDC, hDU, d, hnext⟩ := houter
    letI : Finite d.complex.faces := d.finite_faces.to_subtype
    have hSU : d.complex.space ⊆ U := by
      intro x hx
      exact (d.union_inside (d.union_eq.subset hx)).1
    have hSB : Disjoint d.complex.space B.space := by
      apply disjoint_left.mpr
      intro x hx hxB
      exact (d.union_inside (d.union_eq.subset hx)).2 hxB
    have hSconn : IsConnected d.complex.space := by
      rw [d.union_eq]
      exact d.connected
    let f : C(d.complex.space, U) := ContinuousMap.inclusion hSU
    let P : PUnit → Set E := fun _ => d.complex.space
    let hPU : ∀ i, P i ⊆ U := fun _ => hSU
    let marks : ∀ i, MarkedSubset b (P i) (hPU i) :=
      fun _ => ⟨exteriorInclusion d (M a).point, (M a).connector⟩
    have hp : ∀ i, IsPolyhedron (P i) := fun _ => isPolyhedron_space d.complex
    have hc : ∀ i, IsConnected (P i) := fun _ => hSconn
    have hd : Pairwise fun i j => Disjoint (P i) (P j) := by
      intro i j hij
      exact (hij (Subsingleton.elim i j)).elim
    have hcover : next.carrier = (⋃ i, P i) ∪ B.space := by
      simpa only [P, iUnion_const] using hnext
    have himage := outer_based_image_no_extra d f (M a).point (M a).connector
    have hlocal : (M a).image =
        Subgroup.closure (familyLoops marks ∪ loopSet ([] : List (FundamentalGroup U b))) := by
      rw [show familyLoops marks = ((marks PUnit.unit).image : Set (FundamentalGroup U b))
        from familyLoops_singleton (marks PUnit.unit)]
      exact himage.symm
    obtain ⟨N, hN⟩ := exists_replacement_image current next b M a B.space hBspace
      P hPU hp hc hd (fun _ => hSB) hcover marks [] hlocal
    exact ⟨N, [], by simp, by simp, hN⟩

end RauzyN4.OrdinaryMixedStep
