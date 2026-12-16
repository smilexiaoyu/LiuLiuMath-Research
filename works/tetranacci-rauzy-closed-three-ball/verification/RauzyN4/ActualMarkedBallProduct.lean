import RauzyN4.ActualContractibleBall

/-!
The actual ball base case with its two horizontal disks.  The bottom
disk is fixed pointwise, the top disk is exactly the supplied actual
disk, and the whole product has the original ball as its carrier.
The boundary map and its extension are constructed internally from
the paid disk-pair and ball-boundary extension theorems.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMarkedBallProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The product is constructed on the actual lower disk, so its
lower marking is the identity on the original points. -/
theorem exists_marked_product
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 3 K.space) {D₀ D₁ : Set E}
    (hD₀ : IsPLBall 2 D₀) (hD₁ : IsPLBall 2 D₁)
    (hD₀bd : D₀ ⊆ (boundaryComplex 3 K).space)
    (hD₁bd : D₁ ⊆ (boundaryComplex 3 K).space)
    (hdis : Disjoint D₀ D₁) :
    ∃ G : E × ℝ → E,
      IsPLHomeomorphOn G (D₀ ×ˢ Icc (0 : ℝ) 1) K.space ∧
      (∀ x ∈ D₀, G (x, 0) = x) ∧ G '' (D₀ ×ˢ {(1 : ℝ)}) = D₁ := by
  letI : DecidableEq E := Classical.decEq _
  letI : DecidableEq (E × ℝ) := Classical.decEq _
  obtain ⟨L, hLfin, hLspace⟩ := hD₀.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  have hL : IsPLBall 2 L.space := hLspace.symm ▸ hD₀
  have hprod : IsPLBall 3 (L.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hL (isPLBall_Icc zero_lt_one)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  letI : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hboundary : (boundaryComplex 3 R).space =
      L.space ×ˢ {(0 : ℝ), 1} ∪ (boundaryComplex 2 L).space ×ˢ Icc 0 1 := by
    simpa only [boundaryComplex_eq_canonical] using
      (boundaryComplex_space_prism L hL zero_lt_one R hRspace)
  let A₀ : Set (E × ℝ) := L.space ×ˢ {(0 : ℝ)}
  let A₁ : Set (E × ℝ) := L.space ×ˢ {(1 : ℝ)}
  have hι₀ := hL.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)
  have hι₁ := hL.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)
  have hA₀ : IsPLBall 2 A₀ := hL.of_isPLHomeomorphOn hι₀
  have hA₁ : IsPLBall 2 A₁ := hL.of_isPLHomeomorphOn hι₁
  have hA₀bd : A₀ ⊆ (boundaryComplex 3 R).space := by
    rw [hboundary]
    exact fun x hx => Or.inl ⟨hx.1, Or.inl hx.2⟩
  have hA₁bd : A₁ ⊆ (boundaryComplex 3 R).space := by
    rw [hboundary]
    exact fun x hx => Or.inl ⟨hx.1, Or.inr hx.2⟩
  have hAdis : Disjoint A₀ A₁ := by
    apply disjoint_left.mpr
    intro x hx0 hx1
    have h0 : x.2 = 0 := hx0.2
    have h1 : x.2 = 1 := hx1.2
    exact zero_ne_one (h0.symm.trans h1)
  let g : E × ℝ → E := Function.invFunOn (fun x : E => (x, (0 : ℝ))) L.space
  have hg : IsPLHomeomorphOn g A₀ D₀ := by
    rw [← hLspace]
    exact hι₀.symm
  obtain ⟨G, hG, hfix, htop⟩ :=
    exists_isPLHomeomorphOn_map_disk_pair_of_boundaryComplex R K hR hK
      hA₀ hA₀bd hA₁ hA₁bd hAdis hD₁ hD₁bd hdis hg hD₀bd
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [hRspace, hLspace] at hG
    exact hG
  · intro x hx
    have hxL : x ∈ L.space := hLspace.symm.subset hx
    exact (hfix (show (x, (0 : ℝ)) ∈ A₀ from ⟨hxL, rfl⟩)).trans
      (hι₀.bijOn.invOn_invFunOn.1 hxL)
  · change G '' (L.space ×ˢ {(1 : ℝ)}) = D₁ at htop
    rwa [hLspace] at htop

/-- A topological product with precisely the markings used by the
global slab completion.  The whole-domain homeomorphism is obtained
from the actual PL map above. -/
theorem exists_marked_homeomorph
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsPLBall 3 K.space) {D₀ D₁ : Set E}
    (hD₀ : IsPLBall 2 D₀) (hD₁ : IsPLBall 2 D₁)
    (hD₀bd : D₀ ⊆ (boundaryComplex 3 K).space)
    (hD₁bd : D₁ ⊆ (boundaryComplex 3 K).space)
    (hdis : Disjoint D₀ D₁) :
    ∃ q : (D₀ × Icc (0 : ℝ) 1) ≃ₜ K.space,
      (∀ x : D₀, (q (x, ⟨0, le_rfl, zero_le_one⟩) : E) = x) ∧
      range (fun x : D₀ => (q (x, ⟨1, zero_le_one, le_rfl⟩) : E)) = D₁ := by
  obtain ⟨G, hG, hfix, htop⟩ := exists_marked_product K hK hD₀ hD₁ hD₀bd hD₁bd hdis
  let q : (D₀ × Icc (0 : ℝ) 1) ≃ₜ K.space :=
    (Homeomorph.Set.prod D₀ (Icc (0 : ℝ) 1)).symm.trans hG.homeomorph
  refine ⟨q, fun x => hfix x x.property, ?_⟩
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact htop.subset ⟨(x, 1), ⟨x.property, rfl⟩, rfl⟩
  · intro hy
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := htop.symm.subset hy
    have ht1 : t = 1 := ht
    refine ⟨⟨x, hx⟩, ?_⟩
    change G (x, 1) = y
    rwa [ht1] at hxy

/-- The hierarchy base case combines actual contractibility with the
two actual end disks.  A ball or a boundary extension is not a premise. -/
theorem exists_marked_product_of_contractible
    (K : Geometry.SimplicialComplex ℝ (EuclideanSpace ℝ (Fin 3))) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) [ContractibleSpace K.space]
    {D₀ D₁ : Set (EuclideanSpace ℝ (Fin 3))}
    (hD₀ : IsPLBall 2 D₀) (hD₁ : IsPLBall 2 D₁)
    (hD₀bd : D₀ ⊆ (boundaryComplex 3 K).space)
    (hD₁bd : D₁ ⊆ (boundaryComplex 3 K).space)
    (hdis : Disjoint D₀ D₁) :
    ∃ G : (EuclideanSpace ℝ (Fin 3)) × ℝ → EuclideanSpace ℝ (Fin 3),
      IsPLHomeomorphOn G (D₀ ×ˢ Icc (0 : ℝ) 1) K.space ∧
      (∀ x ∈ D₀, G (x, 0) = x) ∧ G '' (D₀ ×ˢ {(1 : ℝ)}) = D₁ := by
  apply exists_marked_product K (ActualContractibleBall.isPLBall_of_contractible K hK)
    hD₀ hD₁
  · simpa only [boundaryComplex_eq_canonical] using hD₀bd
  · simpa only [boundaryComplex_eq_canonical] using hD₁bd
  · exact hdis

end RauzyN4.ActualMarkedBallProduct
