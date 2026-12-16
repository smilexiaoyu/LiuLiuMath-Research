import RauzyN4.OrdinaryComponentMarking

/-! Replace one marked actual component and retain the entire marked remainder.

The replacement pieces are a finite disjoint connected polyhedral cover of
the changed part. They and all unselected old components form the exact
next core; the actual component reindexing preserves ordinary source ranges.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OrdinaryComponentReplacement

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open OrdinaryBasedImage OrdinaryComponentMarking
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- Every old unselected actual component is retained as the identical set. -/
theorem other_component_subset_remainder
    (C : MultiCoreIn U) (a : ConnectedComponents C.carrier)
    (B : Set E) (hB : B = C.carrier \ componentSet C a)
    (c : ConnectedComponents C.carrier) (hca : c ≠ a) :
    componentSet C c ⊆ B := by
  intro x hx
  apply hB.symm.subset
  exact ⟨ActualCoreComponents.component_subset C.complex c hx,
    fun hxa => disjoint_left.mp
      (pairwise_disjoint_connectedComponentComplex_space C.complex hca) hx hxa⟩

/-- Local replacement markings and all old remainder markings give the
fixed marking on every actual next component, without any connector change. -/
theorem exists_marking_replacement
    (C T : MultiCoreIn U) (b : U) (M : ComponentMarking C b)
    (a : ConnectedComponents C.carrier)
    (B : Set E) (hB : B = C.carrier \ componentSet C a)
    {ι : Type} [Fintype ι] (P : ι → Set E) (hPU : ∀ i, P i ⊆ U)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hdisB : ∀ i, Disjoint (P i) B)
    (hcover : T.carrier = (⋃ i, P i) ∪ B)
    (m : ∀ i, MarkedSubset b (P i) (hPU i)) :
    ∃ N : ComponentMarking T b,
      N.loops = familyLoops m ∪ remainderLoops M a := by
  letI : Finite (ConnectedComponents C.carrier) := finite_connectedComponents_space C.complex
  letI : Fintype (ConnectedComponents C.carrier) := Fintype.ofFinite _
  let J := {c : ConnectedComponents C.carrier // c ≠ a}
  let Q : ι ⊕ J → Set E := Sum.elim P (fun c => componentSet C c.val)
  let hQU : ∀ j, Q j ⊆ U := fun j => match j with
    | Sum.inl i => hPU i
    | Sum.inr c => componentInside C c.val
  let q : ∀ j, MarkedSubset b (Q j) (hQU j) := fun j => match j with
    | Sum.inl i => m i
    | Sum.inr c => M c.val
  have hp : ∀ j, IsPolyhedron (Q j) := by
    intro j
    rcases j with i | c
    · exact hpoly i
    · letI : Finite (connectedComponentComplex C.complex c.val).faces :=
        (connectedComponentComplex_faces_finite C.complex c.val).to_subtype
      exact isPolyhedron_space _
  have hc : ∀ j, IsConnected (Q j) := by
    intro j
    rcases j with i | c
    · exact hconn i
    · exact isConnected_connectedComponentComplex_space C.complex c.val
  have hd : Pairwise fun i j => Disjoint (Q i) (Q j) := by
    intro i j hij
    rcases i with i | i <;> rcases j with j | j
    · exact hdis (fun h => hij (congrArg Sum.inl h))
    · exact (hdisB i).mono Subset.rfl
        (other_component_subset_remainder C a B hB j.val j.property)
    · exact ((hdisB j).mono Subset.rfl
        (other_component_subset_remainder C a B hB i.val i.property)).symm
    · apply pairwise_disjoint_connectedComponentComplex_space C.complex
      intro h
      exact hij (congrArg Sum.inr (Subtype.ext h))
  have hu : (⋃ j, Q j) = T.carrier := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨j, hxj⟩ := mem_iUnion.mp hx
      apply hcover.symm.subset
      rcases j with i | c
      · exact Or.inl (mem_iUnion.mpr ⟨i, hxj⟩)
      · exact Or.inr
          (other_component_subset_remainder C a B hB c.val c.property hxj)
    · intro x hx
      rcases hcover.subset hx with hxP | hxB
      · obtain ⟨i, hxi⟩ := mem_iUnion.mp hxP
        exact mem_iUnion.mpr ⟨Sum.inl i, hxi⟩
      · obtain ⟨c, hxc⟩ := mem_iUnion.mp
          ((iUnion_connectedComponentComplex_space C.complex).symm.subset
            (hB.subset hxB).1)
        have hca : c ≠ a := by
          intro hca
          exact (hB.subset hxB).2 (hca ▸ hxc)
        exact mem_iUnion.mpr ⟨Sum.inr (⟨c, hca⟩ : J), hxc⟩
  obtain ⟨N, hN⟩ := exists_marking_of_cover T b Q hQU hp hc hd hu q
  refine ⟨N, hN.trans ?_⟩
  ext g
  constructor
  · rintro ⟨j, hg⟩
    rcases j with i | c
    · exact Or.inl ⟨i, hg⟩
    · exact Or.inr ⟨c.val, c.property, hg⟩
  · rintro (⟨i, hg⟩ | ⟨c, hca, hg⟩)
    · exact ⟨Sum.inl i, hg⟩
    · exact ⟨Sum.inr (⟨c, hca⟩ : J), hg⟩

/-- The exact local ordinary image equality extends to the whole core,
retaining every remainder subgroup with its already fixed connector. -/
theorem exists_replacement_image
    (C T : MultiCoreIn U) (b : U) (M : ComponentMarking C b)
    (a : ConnectedComponents C.carrier)
    (B : Set E) (hB : B = C.carrier \ componentSet C a)
    {ι : Type} [Fintype ι] (P : ι → Set E) (hPU : ∀ i, P i ⊆ U)
    (hpoly : ∀ i, IsPolyhedron (P i)) (hconn : ∀ i, IsConnected (P i))
    (hdis : Pairwise fun i j => Disjoint (P i) (P j))
    (hdisB : ∀ i, Disjoint (P i) B)
    (hcover : T.carrier = (⋃ i, P i) ∪ B)
    (m : ∀ i, MarkedSubset b (P i) (hPU i))
    (L : List (FundamentalGroup U b))
    (himage : (M a).image = Subgroup.closure (familyLoops m ∪ loopSet L)) :
    ∃ N : ComponentMarking T b,
      M.group = Subgroup.closure (N.loops ∪ loopSet L) := by
  obtain ⟨N, hN⟩ := exists_marking_replacement C T b M a B hB
    P hPU hpoly hconn hdis hdisB hcover m
  refine ⟨N, ?_⟩
  have hlocal : Subgroup.closure ((M a).image : Set (FundamentalGroup U b)) =
      Subgroup.closure (familyLoops m ∪ loopSet L) := by
    rw [OrdinaryBasedImage.closure_subgroup]
    exact himage
  calc
    M.group = Subgroup.closure
        (((M a).image : Set (FundamentalGroup U b)) ∪ remainderLoops M a) := by
      change Subgroup.closure M.loops = _
      rw [M.loops_eq_selected_union a]
    _ = Subgroup.closure ((familyLoops m ∪ loopSet L) ∪ remainderLoops M a) :=
      OrdinaryBasedImage.closure_union_congr_right hlocal (remainderLoops M a)
    _ = Subgroup.closure ((familyLoops m ∪ remainderLoops M a) ∪ loopSet L) := by
      congr 1
      ext g
      simp only [mem_union]
      tauto
    _ = Subgroup.closure (N.loops ∪ loopSet L) := by rw [hN]

end RauzyN4.OrdinaryComponentReplacement
