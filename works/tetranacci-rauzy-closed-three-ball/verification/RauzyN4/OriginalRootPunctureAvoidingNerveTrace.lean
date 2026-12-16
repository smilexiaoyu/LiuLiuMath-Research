import RauzyN4.OriginalRootPunctureAvoidingSubdivision
import RauzyN4.GraphFiniteWalks

/-! The exact finite cyclic incidence walk carried by every punctured-root loop.
Vertices are selected original coface labels and every edge retains an actual common
point of the corresponding punctured open labels. This records the genuine finite
nerve cycle forced by the loop; it does not yet prove that the cycle is null or
compute the first homology of the avoiding nerve. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.LoopSubdivision

namespace AvoidingCofaceSubdivision
variable {r : Fin 12} {x : rootContact r} {a : Puncture r x}
variable {p : Path a a} (D : AvoidingCofaceSubdivision p)

abbrev Vertex := {B // B ∈ D.labels}

def Meet (A B : D.Vertex) : Prop :=
  (punctureOpenLabel r x (16*D.depth) A.val ∩
    punctureOpenLabel r x (16*D.depth) B.val).Nonempty

theorem nextAdj (n : ℕ) :
    AbstractGraph.Adj D.Meet (D.subdivision.label n)
      (D.subdivision.label (n+1)) := by
  obtain ⟨y,hy⟩ := D.adjacent_common_open_point n
  exact Or.inr (Or.inl ⟨y,hy⟩)

def incidenceWalk : (n : ℕ) →
    AbstractGraph.FiniteWalk D.Meet (D.subdivision.label 0)
      (D.subdivision.label n)
  | 0 => .nil _
  | n+1 => (incidenceWalk n).snoc (D.nextAdj n)

theorem closingAdj :
    AbstractGraph.Adj D.Meet
      (D.subdivision.label (D.subdivision.length-1))
      (D.subdivision.label 0) := by
  obtain ⟨y,hy⟩ := D.cyclic_common_open_point
  exact Or.inr (Or.inl ⟨y,hy⟩)

def cyclicIncidenceWalk :
    AbstractGraph.FiniteWalk D.Meet (D.subdivision.label 0)
      (D.subdivision.label 0) :=
  (D.incidenceWalk (D.subdivision.length-1)).snoc D.closingAdj

theorem cyclicIncidenceWalk_nontrivial_length : 0 < D.subdivision.length :=
  D.subdivision.positive

theorem incidence_edge_has_actual_common_point (n : ℕ) :
    D.Meet (D.subdivision.label n) (D.subdivision.label (n+1)) := by
  obtain ⟨y,hy⟩ := D.adjacent_common_open_point n
  exact ⟨y,hy⟩

theorem closing_edge_has_actual_common_point :
    D.Meet (D.subdivision.label (D.subdivision.length-1))
      (D.subdivision.label 0) := by
  obtain ⟨y,hy⟩ := D.cyclic_common_open_point
  exact ⟨y,hy⟩

end AvoidingCofaceSubdivision
end RauzyN4.PunctureGeometry
