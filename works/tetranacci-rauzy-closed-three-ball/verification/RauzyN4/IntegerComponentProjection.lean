import RauzyN4.FrozenComponentIntegerFillingGoal

/-! Exact projection of the ORIGINAL integral singular chain complex onto a
path-saturated subspace. Whole simplices are retained or discarded. -/
noncomputable section
open Set Topology Classical CategoryTheory AlgebraicTopology Module
open scoped ContinuousMap Simplicial
open DifferentialGeometry.Topology
namespace RauzyN4.IntegerComponentProjection
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
universe u
variable {X : Type u} [TopologicalSpace X]

def PathSaturated (P : Set X) : Prop :=
  ∀ {x y : X}, x ∈ P → Joined x y → y ∈ P

theorem pathComponent_saturated (x : X) : PathSaturated (pathComponent x) :=
  fun {y z} hy hyz => hyz.mem_pathComponent hy

def coefficientFilter (n : ℕ) (P : Set X) :
    (integralSingularSimplex n X →₀ ℤ) →ₗ[ℤ] (integralSingularSimplex n X →₀ ℤ) where
  toFun c := c.filter (fun σ => range (integralSingularSimplexEquiv n X σ) ⊆ P)
  map_add' c d := by
    ext σ
    simp only [Finsupp.filter_apply, Finsupp.add_apply]
    split_ifs <;> simp
  map_smul' k c := by
    ext σ
    simp only [Finsupp.filter_apply, Finsupp.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

def project (n : ℕ) (P : Set X) :
    (integralSingularChains X).X n →ₗ[ℤ] (integralSingularChains X).X n :=
  (integralSingularChainRepr n X).symm.toLinearMap.comp
    ((coefficientFilter n P).comp (integralSingularChainRepr n X).toLinearMap)

theorem repr_project (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n) :
    integralSingularChainRepr n X (project n P c) =
      (integralSingularChainRepr n X c).filter
        (fun σ => range (integralSingularSimplexEquiv n X σ) ⊆ P) :=
  (integralSingularChainRepr n X).apply_symm_apply _

theorem project_coefficient (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n)
    (σ : integralSingularSimplex n X) :
    integralSingularChainRepr n X (project n P c) σ =
      if range (integralSingularSimplexEquiv n X σ) ⊆ P then
        integralSingularChainRepr n X c σ else 0 := by
  rw [repr_project, Finsupp.filter_apply]

theorem project_simplex (n : ℕ) (P : Set X) (σ : integralSingularSimplex n X) :
    project n P (integralSimplexChain n σ) =
      if range (integralSingularSimplexEquiv n X σ) ⊆ P then integralSimplexChain n σ else 0 := by
  apply (integralSingularChainRepr n X).injective
  rw [repr_project, integralSingularChainRepr_simplex]
  by_cases h : range (integralSingularSimplexEquiv n X σ) ⊆ P
  · rw [if_pos h, integralSingularChainRepr_simplex, Finsupp.filter_single_of_pos (fun τ : integralSingularSimplex n X => range (integralSingularSimplexEquiv n X τ) ⊆ P) h]
  · rw [if_neg h, map_zero, Finsupp.filter_single_of_neg (fun τ : integralSingularSimplex n X => range (integralSingularSimplexEquiv n X τ) ⊆ P) h]

theorem project_mem (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n) :
    project n P c ∈ integralSingularChainsIn n P := by
  rw [integralSingularChainsIn_mem_iff]
  intro σ hσ
  by_contra hn
  exact hσ (by rw [project_coefficient, if_neg hn])

theorem project_preserves_carrier (n : ℕ) (P B : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n B) :
    project n P c ∈ integralSingularChainsIn n B := by
  rw [integralSingularChainsIn_mem_iff] at hc ⊢
  intro σ hσ
  apply hc σ
  intro hz
  apply hσ
  rw [project_coefficient, hz]
  split_ifs <;> rfl

theorem project_eq_self (n : ℕ) (P : Set X)
    {c : (integralSingularChains X).X n} (hc : c ∈ integralSingularChainsIn n P) :
    project n P c = c := by
  apply (integralSingularChainRepr n X).injective
  ext σ
  rw [project_coefficient]
  split_ifs with h
  · rfl
  · symm
    by_contra hn
    exact h ((integralSingularChainsIn_mem_iff n P c).mp hc σ hn)

theorem project_idempotent (n : ℕ) (P : Set X) (c : (integralSingularChains X).X n) :
    project n P (project n P c) = project n P c :=
  project_eq_self n P (project_mem n P c)

theorem simplex_joined (n : ℕ) (σ : integralSingularSimplex n X)
    (a b : stdSimplex ℝ (Fin (n+1))) :
    Joined (integralSingularSimplexEquiv n X σ a) (integralSingularSimplexEquiv n X σ b) := by
  letI : ContractibleSpace (stdSimplex ℝ (Fin (n+1))) :=
    (convex_stdSimplex ℝ (Fin (n+1))).contractibleSpace
      ⟨stdSimplex.vertex 0, (stdSimplex.vertex (0 : Fin (n+1))).property⟩
  exact ⟨(PathConnectedSpace.somePath a b).map (integralSingularSimplexEquiv n X σ).continuous⟩

theorem face_carried_iff (n : ℕ) (P : Set X) (hP : PathSaturated P)
    (σ : integralSingularSimplex (n+1) X) (i : Fin (n+2)) :
    range (integralSingularSimplexEquiv n X ((TopCat.toSSet.obj (TopCat.of X)).δ i σ)) ⊆ P ↔
      range (integralSingularSimplexEquiv (n+1) X σ) ⊆ P := by
  have he (z : stdSimplex ℝ (Fin (n+1))) :
      integralSingularSimplexEquiv n X ((TopCat.toSSet.obj (TopCat.of X)).δ i σ) z =
        integralSingularSimplexEquiv (n+1) X σ (stdSimplex.map i.succAbove z) :=
    TopCat.toSSetObjEquiv_δ_apply σ i z
  constructor
  · intro h
    have hz := h ⟨stdSimplex.vertex 0, rfl⟩
    rw [he] at hz
    rintro _ ⟨z, rfl⟩
    exact hP hz (simplex_joined (n+1) σ _ z)
  · intro h
    rintro _ ⟨z, rfl⟩
    rw [he]
    exact h ⟨_, rfl⟩

/-- Full alternating boundary, with the original integer signs, commutes
with projection in every degree, not just on homology classes. -/
theorem project_boundary (n : ℕ) (P : Set X) (hP : PathSaturated P)
    (c : (integralSingularChains X).X (n+1)) :
    project n P ((integralSingularChains X).d (n+1) n c) =
      (integralSingularChains X).d (n+1) n (project (n+1) P c) := by
  have h : (project n P).comp ((integralSingularChains X).d (n+1) n).hom =
      ((integralSingularChains X).d (n+1) n).hom.comp (project (n+1) P) := by
    apply (integralSingularChainBasis (n+1) X).ext
    intro σ
    rw [integralSingularChainBasis_apply]
    change project n P ((integralSingularChains X).d (n+1) n (integralSimplexChain (n+1) σ)) =
      (integralSingularChains X).d (n+1) n (project (n+1) P (integralSimplexChain (n+1) σ))
    rw [integralSimplexChain_boundary, map_sum]
    by_cases hs : range (integralSingularSimplexEquiv (n+1) X σ) ⊆ P
    · rw [project_simplex, if_pos hs, integralSimplexChain_boundary]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_zsmul (project n P), project_simplex, if_pos ((face_carried_iff n P hP σ i).mpr hs)]
    · rw [project_simplex, if_neg hs, map_zero]
      apply Finset.sum_eq_zero
      intro i _
      rw [map_zsmul (project n P), project_simplex, if_neg (fun hi => hs ((face_carried_iff n P hP σ i).mp hi)), zsmul_zero]
  exact LinearMap.congr_fun h c

end RauzyN4.IntegerComponentProjection
