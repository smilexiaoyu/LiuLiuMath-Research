import RauzyN4.OriginalRootPunctureAvoidingNerveTrace

/-! Every selected cyclic trace maps injectively on vertices into the full
avoiding original-coface nerve at its actual scale. Thus the remaining global
punctured H1 problem is reduced to the full finite avoiding nerve, not to a
loop-dependent selected subcover. This does not yet compute that nerve H1. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1

abbrev AvoidingLabel (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  {B : RootCovers.Label r n // x ∉ RootCovers.envelope r n B}

def AvoidingMeet (r : Fin 12) (x : rootContact r) (n : ℕ)
    (A B : AvoidingLabel r x n) : Prop :=
  (punctureOpenLabel r x n A.val ∩ punctureOpenLabel r x n B.val).Nonempty

namespace WalkMap
variable {V W : Type*} [DecidableEq V] [DecidableEq W]
variable {R : V → V → Prop} {S : W → W → Prop}

def map (f : V → W)
    (hf : ∀ a b, AbstractGraph.Adj R a b → AbstractGraph.Adj S (f a) (f b)) :
    {a b : V} → AbstractGraph.FiniteWalk R a b →
      AbstractGraph.FiniteWalk S (f a) (f b)
  | _,_,.nil a => .nil (f a)
  | _,_,.cons h w => .cons (hf _ _ h) (map f hf w)

end WalkMap

namespace AvoidingCofaceSubdivision
variable {r : Fin 12} {x : rootContact r} {a : Puncture r x}
variable {p : Path a a} (D : AvoidingCofaceSubdivision p)

def toFullAvoiding (B : D.Vertex) :
    AvoidingLabel r x (16*D.depth) :=
  ⟨B.val,D.avoid B.val B.property⟩

theorem toFullAvoiding_injective : Function.Injective D.toFullAvoiding := by
  intro A B h
  apply Subtype.ext
  exact congrArg (fun z : AvoidingLabel r x (16*D.depth) => z.val) h

theorem meet_toFullAvoiding {A B : D.Vertex}
    (h : D.Meet A B) :
    AvoidingMeet r x (16*D.depth) (D.toFullAvoiding A) (D.toFullAvoiding B) :=
  h

theorem adj_toFullAvoiding {A B : D.Vertex}
    (h : AbstractGraph.Adj D.Meet A B) :
    AbstractGraph.Adj (AvoidingMeet r x (16*D.depth))
      (D.toFullAvoiding A) (D.toFullAvoiding B) := by
  rcases h with h|h|h
  · exact Or.inl (congrArg D.toFullAvoiding h)
  · exact Or.inr (Or.inl (D.meet_toFullAvoiding h))
  · exact Or.inr (Or.inr (D.meet_toFullAvoiding h))

def fullAvoidingCyclicWalk :
    AbstractGraph.FiniteWalk (AvoidingMeet r x (16*D.depth))
      (D.toFullAvoiding (D.subdivision.label 0))
      (D.toFullAvoiding (D.subdivision.label 0)) :=
  WalkMap.map D.toFullAvoiding (fun _ _ h => D.adj_toFullAvoiding h)
    D.cyclicIncidenceWalk

theorem fullAvoidingCyclicWalk_vertices_avoid_deleted_point (n : ℕ) :
    x ∉ RootCovers.envelope r (16*D.depth)
      (D.toFullAvoiding (D.subdivision.label n)).val :=
  (D.toFullAvoiding (D.subdivision.label n)).property

end AvoidingCofaceSubdivision
end RauzyN4.PunctureGeometry
