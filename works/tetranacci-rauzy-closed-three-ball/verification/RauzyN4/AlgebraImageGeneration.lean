import DifferentialGeometry.Topology.Algebra.Group.FreeProduct

/-! Exact images of subgroup generation.  No surjectivity hypothesis is
needed: pushing a generating family through an actual homomorphism generates
its range, and only a separately proved surjectivity can turn that range into
the whole target group. -/

set_option autoImplicit false
set_option Elab.async false

namespace RauzyN4.AlgebraImageGeneration

universe u v w

variable {G : Type u} {H : Type v} [Group G] [Group H]

/-- A generating family maps to a generating family of the literal range. -/
theorem closure_image_eq_range (f : G →* H) (S : Set G)
    (hS : Subgroup.closure S = ⊤) :
    Subgroup.closure (f '' S) = f.range := by
  let K : Subgroup H := Subgroup.closure (f '' S)
  apply le_antisymm
  · apply (Subgroup.closure_le _).mpr
    rintro y ⟨x, _, rfl⟩
    exact ⟨x, rfl⟩
  · have hpre : Subgroup.closure S ≤ K.comap f := by
      apply (Subgroup.closure_le _).mpr
      intro x hx
      exact Subgroup.subset_closure ⟨x, hx, rfl⟩
    rw [hS] at hpre
    rintro y ⟨x, rfl⟩
    exact hpre (show x ∈ (⊤ : Subgroup G) from trivial)

/-- The image of a range together with one distinguished element, with the
original homomorphisms retained in the result. -/
theorem closure_composed_range_union_singleton_eq_range
    {A : Type w} [Group A] (a : A →* G) (f : G →* H) (x : G)
    (h : Subgroup.closure (Set.range a ∪ {x}) = ⊤) :
    Subgroup.closure (Set.range (f.comp a) ∪ {f x}) = f.range := by
  have himage : f '' (Set.range a ∪ {x}) =
      Set.range (f.comp a) ∪ {f x} := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      rcases hz with ⟨a₀, rfl⟩ | hz
      · exact Or.inl ⟨a₀, rfl⟩
      · rcases hz with rfl
        exact Or.inr rfl
    · rintro (⟨a₀, rfl⟩ | hy)
      · exact ⟨a a₀, Or.inl ⟨a₀, rfl⟩, rfl⟩
      · rcases hy with rfl
        exact ⟨x, Or.inr rfl, rfl⟩
  rw [← himage]
  exact closure_image_eq_range f _ h

/-- Two generating ranges map to exactly the range of the same actual map. -/
theorem closure_composed_ranges_eq_range
    {A B : Type w} [Group A] [Group B]
    (a : A →* G) (b : B →* G) (f : G →* H)
    (h : Subgroup.closure (Set.range a ∪ Set.range b) = ⊤) :
    Subgroup.closure (Set.range (f.comp a) ∪ Set.range (f.comp b)) = f.range := by
  have himage : f '' (Set.range a ∪ Set.range b) =
      Set.range (f.comp a) ∪ Set.range (f.comp b) := by
    ext y
    constructor
    · rintro ⟨z, (⟨a₀, rfl⟩ | ⟨b₀, rfl⟩), rfl⟩
      · exact Or.inl ⟨a₀, rfl⟩
      · exact Or.inr ⟨b₀, rfl⟩
    · rintro (⟨a₀, rfl⟩ | ⟨b₀, rfl⟩)
      · exact ⟨a a₀, Or.inl ⟨a₀, rfl⟩, rfl⟩
      · exact ⟨b b₀, Or.inr ⟨b₀, rfl⟩, rfl⟩
  rw [← himage]
  exact closure_image_eq_range f _ h

/-- An actual binary free-product equivalence generates by its two specified
factor maps. The proof uses the real free-product word induction. -/
theorem closure_ranges_of_bool_coprod_equiv
    (F : Bool → Type w) [∀ i, Group (F i)]
    (e : Monoid.CoprodI F ≃* G) :
    Subgroup.closure
      (Set.range (e.toMonoidHom.comp (Monoid.CoprodI.of (i := false))) ∪
        Set.range (e.toMonoidHom.comp (Monoid.CoprodI.of (i := true)))) = ⊤ := by
  let K : Subgroup G := Subgroup.closure
    (Set.range (e.toMonoidHom.comp (Monoid.CoprodI.of (i := false))) ∪
      Set.range (e.toMonoidHom.comp (Monoid.CoprodI.of (i := true))))
  have hmem (z : Monoid.CoprodI F) : e z ∈ K := by
    induction z using Monoid.CoprodI.induction_on with
    | one => simpa using K.one_mem
    | of i z =>
        cases i
        · exact Subgroup.subset_closure (Or.inl ⟨z, rfl⟩)
        · exact Subgroup.subset_closure (Or.inr ⟨z, rfl⟩)
    | mul x y hx hy => simpa only [map_mul] using K.mul_mem hx hy
  apply top_unique
  intro z _
  obtain ⟨z, rfl⟩ := e.surjective z
  exact hmem z

end RauzyN4.AlgebraImageGeneration
