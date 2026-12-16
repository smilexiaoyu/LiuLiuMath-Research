import RauzyN4.VertexFreeGroupoid
import Mathlib.CategoryTheory.Conj

/-! Exact basepoint transport for actual vertex maps.  Conjugation is
along a specified groupoid isomorphism, and its naturality keeps the
literal factor-action functor visible. -/

noncomputable section
open CategoryTheory Set

namespace RauzyN4.VertexFreeGroupoid

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

universe u v w z

theorem mapEnd_conj {C : Type u} {D : Type v}
    [Category.{w} C] [Category.{z} D]
    (F : C ⥤ D) {a b : C} (e : a ≅ b) :
    (F.mapEnd b).comp e.conj.toMonoidHom =
      (F.mapIso e).conj.toMonoidHom.comp (F.mapEnd a) := by
  apply MonoidHom.ext
  intro f
  change F.map (e.inv ≫ f ≫ e.hom) =
    F.map e.inv ≫ F.map f ≫ F.map e.hom
  simp only [Functor.map_comp]

private theorem normal_range_comp_surjective
    {H : Type u} {A : Type v} {B : Type w}
    [Group H] [Group A] [Group B]
    (r : H →* A) (hn : Subgroup.normalClosure (Set.range r) = ⊤)
    (f : A →* B) (hf : Function.Surjective f) :
    Subgroup.normalClosure (Set.range (f.comp r)) = ⊤ := by
  change Subgroup.normalClosure (Set.range (f ∘ r)) = ⊤
  rw [Set.range_comp, ← Subgroup.map_normalClosure _ _ hf, hn]
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hf y
  exact Subgroup.mem_map.mpr ⟨x, by trivial, rfl⟩

/-- Apply the free-groupoid vertex conclusion after transport along the
specified actual path.  No arbitrary conjugacy is substituted. -/
theorem conjugate_vertex_surjective {G : Type u}
    [Groupoid.{u} G] [VertexFreeGroupoid G] [IsConnected G]
    (i : Index G) {b : G} (e : point i ≅ b)
    (hnormal : Subgroup.normalClosure
      (Set.range (e.conj.toMonoidHom.comp (vertexMap i))) = ⊤) :
    Function.Surjective (e.conj.toMonoidHom.comp (vertexMap i)) := by
  let v := e.conj.toMonoidHom.comp (vertexMap i)
  have hback : e.conj.symm.toMonoidHom.comp v = vertexMap i := by
    apply MonoidHom.ext
    intro x
    exact e.conj.symm_apply_apply (vertexMap i x)
  have hn : Subgroup.normalClosure (Set.range (vertexMap i)) = ⊤ := by
    rw [← hback]
    exact normal_range_comp_surjective v hnormal
      e.conj.symm.toMonoidHom e.conj.symm.surjective
  exact e.conj.surjective.comp (vertexMap_surjective_of_normalClosure i hn)

end RauzyN4.VertexFreeGroupoid
