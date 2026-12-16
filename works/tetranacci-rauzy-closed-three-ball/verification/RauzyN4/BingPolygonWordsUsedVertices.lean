import RauzyN4.PlanarMeshGlobalSchedule

/-! Restrict the vertex type of an actual polygon family to the vertices
that occur in its cyclic words. The faces, darts, edge labels and cyclic
order are unchanged. In particular no placement of unused lattice points
inside a bounded regional drawing is required. -/
noncomputable section
open Set

namespace RauzyN4.BingPolygonWordsUsedVertices
open PlanarMesh

set_option autoImplicit false

variable {V F I X : Type} (w : PolygonWords V F I)

abbrev UsedVertex := ↥(Set.range w.start)

instance finite_usedVertex [Finite F] : Finite (UsedVertex w) :=
  (Set.finite_range w.start).to_subtype

def usedWords : PolygonWords (UsedVertex w) F I where
  size := w.size
  start d := ⟨w.start d, ⟨d, rfl⟩⟩
  edge := w.edge
  two := by
    intro a b c ba ca eb ec
    exact w.two ba ca eb ec
  opposed := by
    intro a b ne eq
    obtain ⟨h₁,h₂⟩ := w.opposed ne eq
    exact ⟨Subtype.ext h₁,Subtype.ext h₂⟩

@[simp] theorem usedWords_size : (usedWords w).size = w.size := rfl

@[simp] theorem usedWords_start (d : WordDart w.size) :
    ((usedWords w).start d).val = w.start d := rfl

@[simp] theorem usedWords_edge (d : WordDart w.size) :
    (usedWords w).edge d = w.edge d := rfl

@[simp] theorem usedWords_next (d : WordDart w.size) :
    ((usedWords w).start (wordNext (usedWords w).size d)).val =
      w.start (wordNext w.size d) := rfl

theorem usedWords_start_surjective :
    Function.Surjective (usedWords w).start := by
  rintro ⟨v,⟨d,hd⟩⟩
  exact ⟨d,Subtype.ext hd⟩

/-- An already proved literal turn identity survives without any change
of darts or cyclic order. -/
theorem usedWords_turned (finish : WordDart w.size → V)
    (turn : ∀ d, w.start (wordNext w.size d) = finish d)
    (d : WordDart w.size) :
    ((usedWords w).start (wordNext (usedWords w).size d)).val = finish d :=
  turn d

def placement (p : V → X) : UsedVertex w → X := fun v => p v.val

@[simp] theorem placement_start (p : V → X) (d : WordDart w.size) :
    placement w p ((usedWords w).start d) = p (w.start d) := rfl

@[simp] theorem placement_next (p : V → X) (d : WordDart w.size) :
    placement w p ((usedWords w).start (wordNext (usedWords w).size d)) =
      p (w.start (wordNext w.size d)) := rfl

/-- The reader's universal vertex condition now requires membership only
for the actually used endpoints. -/
theorem placement_mem (p : V → X) {K : Set X}
    (hp : ∀ d : WordDart w.size, p (w.start d) ∈ K) :
    ∀ v : UsedVertex w, placement w p v ∈ K := by
  rintro ⟨v,⟨d,hd⟩⟩
  change p v ∈ K
  exact hd ▸ hp d

theorem placement_injective (p : V → X) (hp : InjOn p (Set.range w.start)) :
    Function.Injective (placement w p) := by
  intro a b h
  exact Subtype.ext (hp a.property b.property h)

end RauzyN4.BingPolygonWordsUsedVertices
