import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Algebra.Category.Grp.Basic

/-! A groupoid freely assembled from vertex groups and unconstrained
transport arrows.  If one vertex group normally generates the group at
that vertex, its inclusion is already surjective.  The proof uses the
actual universal property and paths in the transport graph; it does not
infer this conclusion from a retraction or from a free kernel. -/

noncomputable section
open CategoryTheory CategoryTheory.SingleObj Quiver Set
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3000000

universe u

namespace RauzyN4

@[nolint unusedArguments]
def VertexFreeGroupoid.Generators (G : Type u) [Groupoid.{u} G] := G

class VertexFreeGroupoid (G : Type u) [Groupoid.{u} G] where
  Index : Type u
  vertexGroup : Index → GrpCat.{u}
  point : Index → G
  vertexMap : ∀ i, vertexGroup i →* End (point i)
  quiverGenerators : Quiver.{u} (VertexFreeGroupoid.Generators G)
  edge : ∀ {a b : VertexFreeGroupoid.Generators G},
    @Quiver.Hom _ quiverGenerators a b → ((show G from a) ⟶ b)
  unique_lift : ∀ {X : Type u} [Group X]
    (v : ∀ i, vertexGroup i →* X)
    (f : ∀ {a b : VertexFreeGroupoid.Generators G},
      @Quiver.Hom _ quiverGenerators a b → X),
    ∃! F : G ⥤ CategoryTheory.SingleObj X,
      (∀ i x, F.map (vertexMap i x) = v i x) ∧
      (∀ (a b) (e : @Quiver.Hom _ quiverGenerators a b), F.map (edge e) = f e)

namespace VertexFreeGroupoid

attribute [instance_reducible, instance] quiverGenerators

variable {G : Type u} [Groupoid.{u} G] [VertexFreeGroupoid G]

theorem ext_functor {X : Type u} [Group X] (F E : G ⥤ CategoryTheory.SingleObj X)
    (hv : ∀ i x, F.map (vertexMap i x) = E.map (vertexMap i x))
    (he : ∀ (a b) (e : a ⟶ b), F.map (edge e) = E.map (edge e)) : F = E := by
  let v : ∀ i : Index G, vertexGroup i →* X :=
    fun i => (E.mapEnd (point i)).comp (vertexMap i)
  let f : ∀ {a b : Generators G}, (a ⟶ b) → X := fun e => E.map (edge e)
  obtain ⟨_, _, hu⟩ := unique_lift v f
  exact (hu F ⟨hv, he⟩).trans (hu E ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩).symm

private def symgen (g : G) : Symmetrify (Generators G) := g

/-- Vertex-group loops cannot connect distinct graph components, so
connectedness of the groupoid forces connectedness of the transport graph. -/
theorem path_nonempty_of_hom {a b : G} :
    Nonempty (a ⟶ b) → Nonempty (Quiver.Path (symgen a) (symgen b)) := by
  rintro ⟨p⟩
  rw [← @WeaklyConnectedComponent.eq (Generators G), eq_comm,
    ← FreeGroup.of_injective.eq_iff, ← mul_inv_eq_one]
  let X := FreeGroup (WeaklyConnectedComponent (Generators G))
  let f : G → X := fun g => FreeGroup.of (WeaklyConnectedComponent.mk g)
  let F : G ⥤ CategoryTheory.SingleObj X := CategoryTheory.SingleObj.differenceFunctor f
  let E : G ⥤ CategoryTheory.SingleObj X := (Functor.const G).obj ()
  have hFE : F = E := by
    apply ext_functor
    · intro i x
      change f (point i) * (f (point i))⁻¹ = (1 : X)
      exact mul_inv_cancel _
    · intro a b e
      change f (show G from b) * (f (show G from a))⁻¹ = (1 : X)
      rw [mul_inv_eq_one]
      apply congrArg FreeGroup.of
      apply (WeaklyConnectedComponent.eq _ _).mpr
      exact ⟨Hom.toPath (Sum.inr e)⟩
  change F.map p = E.map p
  rw [hFE]

instance generators_connected [IsConnected G] (r : G) : RootedConnected (symgen r) :=
  ⟨fun b => path_nonempty_of_hom (nonempty_hom_of_preconnected_groupoid r b)⟩

namespace SpanningTree

variable (T : WideSubquiver (Symmetrify (Generators G))) [Arborescence T]

def root' : G := show T from root T

def homOfPath : ∀ {a : G}, Quiver.Path (root T) a → (root' T ⟶ a) := by
  intro a p
  induction p with
  | nil => exact 𝟙 _
  | cons p e ih =>
      exact ih ≫ Sum.recOn e.val (fun f => edge f) (fun f => inv (edge f))

def treeHom (a : G) : root' T ⟶ a := homOfPath T default

theorem treeHom_eq {a : G} (p : Quiver.Path (root T) a) :
    treeHom T a = homOfPath T p := by
  rw [treeHom, Unique.default_eq]

@[simp] theorem treeHom_root : treeHom T (root' T) = 𝟙 _ :=
  (treeHom_eq T Quiver.Path.nil).trans rfl

def loopOfHom {a b : G} (p : a ⟶ b) : End (root' T) :=
  treeHom T a ≫ p ≫ inv (treeHom T b)

def basedFunctor : G ⥤ CategoryTheory.SingleObj (End (root' T)) where
  obj _ := ()
  map p := loopOfHom T p
  map_id := by
    intro a
    simp only [loopOfHom, Category.id_comp, IsIso.hom_inv_id]
    rfl
  map_comp := by
    intro a b c f g
    change loopOfHom T (f ≫ g) = loopOfHom T f ≫ loopOfHom T g
    simp only [loopOfHom, Category.assoc, IsIso.inv_hom_id_assoc]

@[simp] theorem basedFunctor_map_end (p : End (root' T)) :
    (basedFunctor T).map p = p := by
  simp only [basedFunctor, loopOfHom, treeHom_root, IsIso.inv_id,
    Category.id_comp, Category.comp_id]

@[simp] theorem basedFunctor_map_treeHom (a : G) :
    (basedFunctor T).map (treeHom T a) = (1 : End (root' T)) := by
  simp only [basedFunctor, loopOfHom, treeHom_root, Category.id_comp,
    IsIso.hom_inv_id]
  rfl

theorem map_homOfPath_eq {X : Type u} [Group X]
    (F E : G ⥤ CategoryTheory.SingleObj X)
    (he : ∀ (a b) (e : a ⟶ b), F.map (edge e) = E.map (edge e))
    {a : G} (p : Quiver.Path (root T) a) :
    F.map (homOfPath T p) = E.map (homOfPath T p) := by
  induction p with
  | nil => simp only [homOfPath, F.map_id, E.map_id, id_as_one]
  | cons p e ih =>
      change F.map (homOfPath T p ≫
          Sum.recOn e.val (fun f => edge f) (fun f => inv (edge f))) =
        E.map (homOfPath T p ≫
          Sum.recOn e.val (fun f => edge f) (fun f => inv (edge f)))
      rw [F.map_comp, E.map_comp, ih]
      rcases e with ⟨e | e, h⟩
      · rw [he]
      · simp only [F.map_inv, E.map_inv, inv_as_inv, he]

end SpanningTree

/-- A vertex group cannot normally generate a strictly larger group at
the same vertex in a groupoid with this free assembly property. -/
theorem vertexMap_surjective_of_normalClosure [IsConnected G] (i₀ : Index G)
    (hnormal : Subgroup.normalClosure (Set.range (vertexMap i₀)) = ⊤) :
    Function.Surjective (vertexMap i₀) := by
  classical
  let T := geodesicSubtree (symgen (point i₀))
  let J := SpanningTree.basedFunctor T
  let v : ∀ i : Index G, vertexGroup i →* End (point i₀) :=
    fun i => (J.mapEnd (point i)).comp (vertexMap i)
  let vkill : ∀ i : Index G, vertexGroup i →* End (point i₀) :=
    fun i => if i = i₀ then 1 else v i
  let f : ∀ {a b : Generators G}, (a ⟶ b) → End (point i₀) :=
    fun e => J.map (edge e)
  obtain ⟨F, hF, _⟩ := unique_lift vkill f
  have hFroot : F.mapEnd (point i₀) = 1 := by
    have hker : Subgroup.normalClosure (Set.range (vertexMap i₀)) ≤
        (F.mapEnd (point i₀)).ker := by
      apply Subgroup.normalClosure_le_normal
      rintro x ⟨a, rfl⟩
      change F.map (vertexMap i₀ a) = (1 : End (point i₀))
      simpa only [vkill, if_pos rfl, MonoidHom.one_apply] using hF.1 i₀ a
    rw [hnormal] at hker
    apply MonoidHom.ext
    intro x
    exact hker (by trivial)
  have hFtree (a : G) : F.map (SpanningTree.treeHom T a) = (1 : End (point i₀)) := by
    calc
      _ = J.map (SpanningTree.treeHom T a) :=
        SpanningTree.map_homOfPath_eq T F J hF.2 default
      _ = (1 : End (point i₀)) := SpanningTree.basedFunctor_map_treeHom T a
  have hFall {a b : G} (p : a ⟶ b) : F.map p = (1 : End (point i₀)) := by
    have hp := DFunLike.congr_fun hFroot (SpanningTree.loopOfHom T p)
    change F.map (SpanningTree.loopOfHom T p) = (1 : End (point i₀)) at hp
    simp only [SpanningTree.loopOfHom, Functor.map_comp, comp_as_mul,
      Functor.map_inv, inv_as_inv] at hp
    let l : End (point i₀) := F.map (SpanningTree.treeHom T b)
    let z : End (point i₀) := F.map p
    let r : End (point i₀) := F.map (SpanningTree.treeHom T a)
    change l⁻¹ * z * r = 1 at hp
    have hl : l = 1 := hFtree b
    have hr : r = 1 := hFtree a
    simpa only [hl, hr, inv_one, one_mul, mul_one] using hp
  have hJedge : ∀ (a b) (e : a ⟶ b), J.map (edge e) = (1 : End (point i₀)) := by
    intro a b e
    exact (hF.2 a b e).symm.trans (hFall (edge e))
  have hJvertex (i : Index G) (hi : i ≠ i₀) (a : vertexGroup i) :
      J.map (vertexMap i a) = (1 : End (point i₀)) := by
    have ht := hF.1 i a
    simp only [vkill, if_neg hi] at ht
    exact ht.symm.trans (hFall (vertexMap i a))
  let v₀ : ∀ i : Index G, vertexGroup i →* vertexGroup i₀ := fun i =>
    if h : i = i₀ then
      { toFun := fun x => h ▸ x
        map_one' := by subst i; rfl
        map_mul' := by subst i; intro a b; rfl }
    else 1
  obtain ⟨F₀, hF₀, _⟩ := unique_lift v₀ (fun {_ _} _ => (1 : vertexGroup i₀))
  have hcompare : J = F₀ ⋙ (vertexMap i₀).toFunctor := by
    apply ext_functor
    · intro i a
      by_cases hi : i = i₀
      · subst i
        rw [Functor.comp_map, hF₀.1]
        simp only [v₀, dif_pos rfl]
        change J.map (vertexMap i₀ a) = vertexMap i₀ a
        exact SpanningTree.basedFunctor_map_end T (vertexMap i₀ a)
      · rw [hJvertex i hi a, Functor.comp_map, hF₀.1]
        simp only [v₀, dif_neg hi, MonoidHom.one_apply]
        change (1 : End (point i₀)) = vertexMap i₀ 1
        exact (map_one (vertexMap i₀)).symm
    · intro a b e
      rw [hJedge a b e, Functor.comp_map, hF₀.2]
      exact (map_one (vertexMap i₀)).symm
  intro g
  refine ⟨F₀.map g, ?_⟩
  have hg' : J.map g = vertexMap i₀ (F₀.map g) :=
    eq_of_heq (Functor.hcongr_hom hcompare g)
  exact hg'.symm.trans (SpanningTree.basedFunctor_map_end T g)

end VertexFreeGroupoid
end RauzyN4
