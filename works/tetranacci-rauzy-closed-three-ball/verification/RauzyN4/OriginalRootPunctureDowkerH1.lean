import RauzyN4.DowkerOneChainComparison
import RauzyN4.OriginalRootPunctureFiniteDowkerRelation

/-! Apply the proved integer chain comparison to the UNCHANGED avoiding
coface and realized-hit face relations. All simplices require actual common
witnesses. No claim identifies this chain quotient with punctured-root
singular homology, computes its rank, or recognizes a root as a disk. -/
noncomputable section
open Set
namespace RauzyN4.DowkerOne
universe u v
variable {X : Type u} {Y : Type v} (R : X → Y → Prop)

def Face (S : Finset X) : Prop := S.Nonempty ∧ ∃ y, ∀ x ∈ S, R x y

theorem finite_edges [Finite X] : Finite (Edge R) :=
  Finite.of_injective (fun e : Edge R => (e.a,e.b)) (by
    rintro ⟨a,b,h⟩ ⟨c,d,k⟩ he
    rcases Prod.mk.inj he with ⟨rfl,rfl⟩
    rfl)

theorem finite_triangles [Finite X] : Finite (Triangle R) :=
  Finite.of_injective (fun t : Triangle R => (t.a,t.b,t.c)) (by
    rintro ⟨a,b,c,h⟩ ⟨d,e,f,k⟩ he
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    rfl)

end RauzyN4.DowkerOne
namespace RauzyN4.PunctureGeometry

abbrev avoidingHitRelation (r : Fin 12) (x : rootContact r) (n : ℕ) :
    AvoidingLabel r x n → RealizedHitLabel r x n → Prop := fun B C => HitBelow C B

theorem avoidingHitRelation_faces_exact (r : Fin 12) (x : rootContact r) (n : ℕ)
    (S : Finset (AvoidingLabel r x n)) :
    DowkerOne.Face (avoidingHitRelation r x n) S ↔ AvoidingFace r x n S :=
  (avoidingFace_iff_finite_hit_lower_bound r x n S).symm

theorem transposedHitRelation_faces_exact (r : Fin 12) (x : rootContact r) (n : ℕ)
    (S : Finset (RealizedHitLabel r x n)) :
    DowkerOne.Face (DowkerOne.transpose (avoidingHitRelation r x n)) S ↔ HitFace r x n S :=
  Iff.rfl

theorem avoiding_chain_vertices_exact (r : Fin 12) (x : rootContact r) (n : ℕ)
    (B : AvoidingLabel r x n) :
    (∃ C, avoidingHitRelation r x n B C) ↔
      (punctureOpenLabel r x n B.val).Nonempty := by
  have h := avoidingHitRelation_faces_exact r x n {B}
  simpa [DowkerOne.Face,AvoidingFace,Set.Nonempty] using h

theorem hit_chain_vertices_total (r : Fin 12) (x : rootContact r) (n : ℕ)
    (C : RealizedHitLabel r x n) : ∃ B, avoidingHitRelation r x n B C :=
  ⟨C.val,Finset.Subset.rfl⟩

theorem avoiding_chain_edges_exact (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a b : DowkerOne.Vertex (avoidingHitRelation r x n)) :
    DowkerOne.Common (avoidingHitRelation r x n) a b ↔
      AvoidingFace r x n {a.val,b.val} := by
  have h := avoidingHitRelation_faces_exact r x n {a.val,b.val}
  simpa [DowkerOne.Face,DowkerOne.Common] using h

theorem avoiding_chain_triangles_exact (r : Fin 12) (x : rootContact r) (n : ℕ)
    (a b c : DowkerOne.Vertex (avoidingHitRelation r x n)) :
    DowkerOne.Triple (avoidingHitRelation r x n) a b c ↔
      AvoidingFace r x n {a.val,b.val,c.val} := by
  have h := avoidingHitRelation_faces_exact r x n {a.val,b.val,c.val}
  simpa [DowkerOne.Face,DowkerOne.Triple] using h

abbrev avoidingSimplicialH1 (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.SimplicialH1 (avoidingHitRelation r x n)
abbrev hitSimplicialH1 (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  DowkerOne.SimplicialH1 (DowkerOne.transpose (avoidingHitRelation r x n))

/-- Unconditional original-relation H1 comparison, not a rank computation. -/
def originalAvoidingHitH1Equiv (r : Fin 12) (x : rootContact r) (n : ℕ) :
    avoidingSimplicialH1 r x n ≃ₗ[ℤ] hitSimplicialH1 r x n :=
  DowkerOne.simplicialH1Equiv (avoidingHitRelation r x n)

theorem originalAvoidingHitH1Equiv_on_cycle (r : Fin 12) (x : rootContact r) (n : ℕ)
    (z : LinearMap.ker (DowkerOne.d1 (avoidingHitRelation r x n))) :
    originalAvoidingHitH1Equiv r x n (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (DowkerOne.rawCycleMap (avoidingHitRelation r x n) z) :=
  DowkerOne.simplicialH1Equiv_on_cycle (avoidingHitRelation r x n) z

theorem original_relation_chain_generators_finite (r : Fin 12)
    (x : rootContact r) (n : ℕ) :
    Finite (DowkerOne.Edge (avoidingHitRelation r x n)) ∧
    Finite (DowkerOne.Triangle (avoidingHitRelation r x n)) ∧
    Finite (DowkerOne.Edge (DowkerOne.transpose (avoidingHitRelation r x n))) ∧
    Finite (DowkerOne.Triangle (DowkerOne.transpose (avoidingHitRelation r x n))) :=
  ⟨DowkerOne.finite_edges _,DowkerOne.finite_triangles _,
    DowkerOne.finite_edges _,DowkerOne.finite_triangles _⟩

end RauzyN4.PunctureGeometry
