import Mathlib.Topology.Connected.Basic

/-! Connectedness survives transport by a continuous injection; enlargement
of a connected incidence family does not lose its witnessed overlaps. -/
noncomputable section
open Set Topology Relation
namespace RauzyN4.Noncut

theorem image_puncture_connected {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} (hA : IsConnected A) (hcut : ∀ p, IsConnected (A \ {p}))
    {f : X → Y} (hf : Continuous f) (hi : Set.InjOn f A) (p : Y) :
    IsConnected (f '' A \ {p}) := by
  by_cases hp : p ∈ f '' A
  · obtain ⟨q,hq,rfl⟩ := hp
    have he : f '' (A \ {q}) = f '' A \ {f q} := by
      ext y
      constructor
      · rintro ⟨x,⟨hx,hxq⟩,rfl⟩
        exact ⟨⟨x,hx,rfl⟩, fun h => hxq (hi hx hq h)⟩
      · rintro ⟨⟨x,hx,rfl⟩,hne⟩
        exact ⟨x,⟨hx,fun h => hne (congrArg f h)⟩,rfl⟩
    rw [← he]
    exact (hcut q).image f hf.continuousOn
  · have he : f '' A \ {p} = f '' A := by
      ext y; constructor
      · exact And.left
      · intro hy; exact ⟨hy,fun h => hp (h ▸ hy)⟩
    rw [he]
    exact hA.image f hf.continuousOn

theorem enlarge_union_connected {X ι : Type*} [TopologicalSpace X] [Nonempty ι]
    (C D : ι → Set X) (hD : ∀ i, IsConnected (D i)) (hsub : ∀ i, C i ⊆ D i)
    (hreach : ∀ a b, ReflTransGen (fun i j => (C i ∩ C j).Nonempty) a b) :
    IsConnected (⋃ i, D i) := by
  apply IsConnected.iUnion_of_reflTransGen hD
  intro a b
  induction hreach a b with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    exact ih.tail (hbc.mono (inter_subset_inter (hsub b) (hsub c)))

end RauzyN4.Noncut
