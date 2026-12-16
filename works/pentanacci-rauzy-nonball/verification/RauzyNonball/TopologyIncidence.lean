import RauzyNonball.TopologyCoordinates
import Mathlib.Logic.Relation

/-! Disconnected original source groups obstruct an intrinsic ball whenever the
incidences in the ambient interior are connected by admissible facet steps. -/

open Set Metric
open scoped Topology

namespace RauzyNonball.Topology

variable {E : Type*}

/-- An incidence walk retains the membership of both endpoints of each step. -/
def IncidenceWalk {ι : Type*} (C : ι → Set E) (R : ι → ι → Prop)
    (y : E) (i j : ι) : Prop :=
  Relation.ReflTransGen (fun a b => y ∈ C a ∧ y ∈ C b ∧ R a b) i j

/-- Formal grouped-source obstruction. The relation may be the symmetric
integer predicate saying that the hinge of two parent states is at most one. -/
theorem exists_local_separation_of_disconnected_sources [TopologicalSpace E]
    {ι : Type*} [Finite ι] (C : ι → Set E) (R : ι → ι → Prop)
    {K : Set E} {x : E} (color : ι → Bool)
    (hclosed : ∀ i, IsClosed (C i)) (hsub : ∀ i, C i ⊆ K)
    (hcover : ∀ y ∈ K, ∃ i, y ∈ C i)
    (hregular : ∀ i, C i ⊆ closure (interior (C i)))
    (hcharts : ∀ y ∈ interior K, ∀ i j, y ∈ C i → y ∈ C j → IncidenceWalk C R y i j)
    (hcut : ∀ i j, x ∈ C i → x ∈ C j → R i j → color i = color j)
    (hboth : ∀ b : Bool, ∃ i, x ∈ C i ∧ color i = b) :
    x ∈ K ∧ ∃ N A B : Set E, IsOpen N ∧ x ∈ N ∧ IsClosed A ∧ IsClosed B ∧
      A ⊆ K ∧ B ⊆ K ∧ K ∩ N ⊆ A ∪ B ∧ Disjoint (interior K ∩ N) (A ∩ B) ∧
      x ∈ closure (interior A) ∧ x ∈ closure (interior B) := by
  classical
  let side := fun b : Bool => ⋃ i : {i // x ∈ C i ∧ color i = b}, C i.val
  have side_iff {y : E} {b : Bool} :
      y ∈ side b ↔ ∃ i, x ∈ C i ∧ color i = b ∧ y ∈ C i := by
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact ⟨i.val,i.property.1,i.property.2,hi⟩
    · rintro ⟨i,hxi,hb,hyi⟩
      exact mem_iUnion.mpr ⟨⟨i,hxi,hb⟩,hyi⟩
  have hsclosed (b : Bool) : IsClosed (side b) :=
    isClosed_iUnion_of_finite fun i => hclosed i.val
  have hssub (b : Bool) : side b ⊆ K := by
    intro y hy
    obtain ⟨i,_,_,hy⟩ := side_iff.mp hy
    exact hsub i hy
  have hsreg (b : Bool) : x ∈ closure (interior (side b)) := by
    obtain ⟨i,hxi,hci⟩ := hboth b
    have hi : C i ⊆ side b := fun _ hy => side_iff.mpr ⟨i,hxi,hci,hy⟩
    exact closure_mono (interior_mono hi) (hregular i hxi)
  let bad := ⋃ i : {i // x ∉ C i}, C i.val
  let N := badᶜ
  have hN : IsOpen N := (isClosed_iUnion_of_finite fun i : {i // x ∉ C i} => hclosed i.val).isOpen_compl
  have hxN : x ∈ N := by
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property hi
  have hthrough {y : E} (hy : y ∈ N) (i : ι) (hi : y ∈ C i) : x ∈ C i := by
    by_contra hxi
    exact hy (mem_iUnion.mpr ⟨⟨i,hxi⟩,hi⟩)
  have hscover : K ∩ N ⊆ side false ∪ side true := by
    rintro y ⟨hyK,hyN⟩
    obtain ⟨i,hi⟩ := hcover y hyK
    have hxi := hthrough hyN i hi
    cases he : color i with
    | false => exact Or.inl (side_iff.mpr ⟨i,hxi,he,hi⟩)
    | true => exact Or.inr (side_iff.mpr ⟨i,hxi,he,hi⟩)
  have hsep : Disjoint (interior K ∩ N) (side false ∩ side true) := by
    refine Set.disjoint_left.mpr ?_
    rintro y ⟨hyK,hyN⟩ ⟨hL,hR⟩
    obtain ⟨i,_,hci,hyi⟩ := side_iff.mp hL
    obtain ⟨j,_,hcj,hyj⟩ := side_iff.mp hR
    have preserve {u v : ι} (walk : IncidenceWalk C R y u v) : color u = color v := by
      induction walk with
      | refl => rfl
      | tail prev edge ih =>
        exact ih.trans (hcut _ _ (hthrough hyN _ edge.1) (hthrough hyN _ edge.2.1) edge.2.2)
    have hneq := preserve (hcharts y hyK i j hyi hyj)
    rw [hci,hcj] at hneq
    contradiction
  obtain ⟨a,hxa,_⟩ := hboth false
  exact ⟨hsub a hxa,N,side false,side true,hN,hxN,hsclosed false,hsclosed true,
    hssub false,hssub true,hscover,hsep,hsreg false,hsreg true⟩

/-- In arbitrary norm coordinates the original cylinder source graph gives an
intrinsic obstruction to the standard Euclidean closed ball of the same dimension. -/
theorem not_homeomorphic_euclideanClosedBall_of_disconnected_sources
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) (hd : Module.finrank ℝ E = d)
    {ι : Type*} [Finite ι] (C : ι → Set E) (R : ι → ι → Prop)
    {K : Set E} {x : E} (color : ι → Bool)
    (hclosed : ∀ i, IsClosed (C i)) (hsub : ∀ i, C i ⊆ K)
    (hcover : ∀ y ∈ K, ∃ i, y ∈ C i)
    (hregular : ∀ i, C i ⊆ closure (interior (C i)))
    (hcharts : ∀ y ∈ interior K, ∀ i j, y ∈ C i → y ∈ C j → IncidenceWalk C R y i j)
    (hcut : ∀ i j, x ∈ C i → x ∈ C j → R i j → color i = color j)
    (hboth : ∀ b : Bool, ∃ i, x ∈ C i ∧ color i = b) :
    ¬ Nonempty ((closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ K) := by
  obtain ⟨hxK,N,A,B,hN,hxN,hA,hB,hAK,hBK,hcov,hsep,hxA,hxB⟩ :=
    exists_local_separation_of_disconnected_sources C R color hclosed hsub hcover
      hregular hcharts hcut hboth
  exact not_homeomorphic_euclideanClosedBall_of_local_separation d hd hxK hN hxN hA hB hAK hBK
    hcov hsep hxA hxB

end RauzyNonball.Topology
