import RauzyNonball.SourcesGraphs

namespace RauzyNonball.Sources

/-- Zero encodes a missing edge and `j+1` an edge to row `j`. -/
structure LowRow where
  v : List ℤ
  run : ℕ
  zeroEdge : ℕ
  oneEdge : ℕ
  deadRank : ℕ
  deriving Inhabited, Repr

structure LowCase where
  n : ℕ
  denominator : ℤ
  pre : Word
  period : Word
  cut : ℕ
  expected : List Word
  rows : Array LowRow

def LowCase.edge (c : LowCase) (s : ℕ) (a : Bool) : Option ℕ :=
  let row := c.rows[s]!
  match (if a then row.oneEdge else row.zeroEdge) with
  | 0 => none
  | j+1 => some j

def LowCase.rank (c : LowCase) (s : ℕ) := c.rows[s]!.deadRank

def LowCase.checkPrune (c : LowCase) : Bool :=
  (List.range c.rows.size).all fun s =>
    let edgeOK := fun (a : Bool) => match c.edge s a with
      | none => true
      | some j => decide (j < c.rows.size ∧ (c.rank s=0 ∨ (0<c.rank j ∧ c.rank j<c.rank s)))
    let live := fun a => (c.edge s a).any fun j => c.rank j == 0
    edgeOK false && edgeOK true && (c.rank s != 0 || live false || live true)

theorem LowCase.pruning (c : LowCase) (hc : c.checkPrune=true) : Pruning c.edge c.rank c.rows.size := by
  simp only [checkPrune,List.all_eq_true,List.mem_range,Bool.and_eq_true,
    Bool.or_eq_true,bne_iff_ne,Option.any_eq_true,beq_iff_eq] at hc
  have edge (s : ℕ) (hs : s<c.rows.size) (a : Bool) (j : ℕ) (he : c.edge s a=some j) :
      j<c.rows.size ∧ (c.rank s=0 ∨ (0<c.rank j ∧ c.rank j<c.rank s)) := by
    cases a with
    | false => simpa [he] using (hc s hs).1.1
    | true => simpa [he] using (hc s hs).1.2
  refine ⟨fun s hs a j he => (edge s hs a j he).1,fun s hs hr a j he => ?_,?_⟩
  · have := (edge s hs a j he).2; omega
  · intro s hs hr
    rcases (hc s hs).2 with (h | h) | h
    · contradiction
    · exact ⟨false,h⟩
    · exact ⟨true,h⟩

def LowCase.finitePrefixes (c : LowCase) := branches (prune c.edge c.rank) 0 c.cut

def LowCase.certifiedPrefixes (c : LowCase) : Bool := c.checkPrune &&
  decide (0<c.rows.size ∧ c.rank 0=0) && (c.finitePrefixes == c.expected)

theorem LowCase.graph_sources (c : LowCase) (hc : c.certifiedPrefixes=true) (u : Word) :
    (∃ w, GraphPath c.edge 0 w ∧ prefixOf w c.cut=u) ↔ u ∈ c.expected := by
  simp only [certifiedPrefixes,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  rw [← hc.2]
  exact (prefixes_iff (c.pruning hc.1.1) hc.1.2.1 hc.1.2.2 _ _).symm

/-- The numerator step for a rational residual `v/den`. -/
def residualStep (den : ℤ) (v : List ℤ) (b : Bool) : List ℤ :=
  v.tail ++ [2*v.head! - v.sum - if b then den else 0]

def LowCase.checkTransitions (c : LowCase) : Bool := (List.range c.rows.size).all fun i =>
  let row := c.rows[i]!
  let ok := fun a => match c.edge i a with
    | none => true
    | some j => let nxt := c.rows[j]!
                decide (j<c.rows.size ∧ nxt.v=residualStep c.denominator row.v a ∧
                  nxt.run=(if a then row.run+1 else 0))
  decide (row.v.length=c.n ∧ row.run<c.n) && ok false && ok true

/-- Every retained edge is a literal inverse-companion step and updates the trailing run. -/
theorem LowCase.transition_spec (c : LowCase) (hc : c.checkTransitions=true) {i j : ℕ}
    (hi : i<c.rows.size) (a : Bool) (he : c.edge i a=some j) :
    j<c.rows.size ∧ c.rows[j]!.v=residualStep c.denominator c.rows[i]!.v a ∧
    c.rows[j]!.run=(if a then c.rows[i]!.run+1 else 0) := by
  have hh := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp only [Bool.and_eq_true] at hh
  cases a with
  | false => simpa [he] using hh.1.2
  | true => simpa [he] using hh.2

#print axioms LowCase.graph_sources
#print axioms LowCase.transition_spec
end RauzyNonball.Sources
