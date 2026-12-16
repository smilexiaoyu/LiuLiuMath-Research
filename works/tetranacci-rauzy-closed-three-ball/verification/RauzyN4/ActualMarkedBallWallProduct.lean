import RauzyN4.ActualMarkedBallProduct

/-!
The actual known-ball case preserves a complete specified PL side
wall, pointwise, in any finite-dimensional ambient vector space.  The
three-piece boundary map and its extension are internal constructions.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualMarkedBallWallProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq (E × ℝ) := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The whole prescribed wall is fixed, the lower disk is fixed
pointwise, and the upper disk is exactly the actual upper disk. -/
theorem exists_product_preserving_wall
    (K A B : Geometry.SimplicialComplex ℝ E)
    [Finite K.faces] [Finite A.faces] [Finite B.faces]
    (hK : IsPLBall 3 K.space)
    (hA : IsPLBall 2 A.space) (hB : IsPLBall 2 B.space)
    (hdis : Disjoint A.space B.space)
    {Walls : Set E} (w : E × ℝ → E)
    (hw : IsPLHomeomorphOn w ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1) Walls)
    (hw₀ : ∀ x ∈ (boundaryComplex 2 A).space, w (x, 0) = x)
    (hw₁ : w '' ((boundaryComplex 2 A).space ×ˢ {(1 : ℝ)}) =
      (boundaryComplex 2 B).space)
    (hWA : Walls ∩ A.space = (boundaryComplex 2 A).space)
    (hWB : Walls ∩ B.space = (boundaryComplex 2 B).space)
    (hcover : (A.space ∪ B.space) ∪ Walls = (boundaryComplex 3 K).space) :
    ∃ F : E × ℝ → E,
      IsPLHomeomorphOn F (A.space ×ˢ Icc (0 : ℝ) 1) K.space ∧
      (∀ x ∈ A.space, F (x, 0) = x) ∧
      F '' (A.space ×ˢ {(1 : ℝ)}) = B.space ∧
      EqOn F w ((boundaryComplex 2 A).space ×ˢ Icc (0 : ℝ) 1) := by
  let L := boundaryComplex 2 A
  let M := boundaryComplex 2 B
  letI : Finite L.faces := (boundaryComplex_faces_finite 2 A).to_subtype
  letI : Finite M.faces := (boundaryComplex_faces_finite 2 B).to_subtype
  have hLpoly := isPolyhedron_space L
  have hMpoly := isPolyhedron_space M
  have hιL := hLpoly.isPLHomeomorphOn_prod_const (1 : ℝ)
  have hwtop := hw.restrict (hLpoly.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron)
    (show L.space ×ˢ {(1 : ℝ)} ⊆ L.space ×ˢ Icc (0 : ℝ) 1 from fun q hq =>
      ⟨hq.1, by rw [show q.2 = 1 from hq.2]; norm_num⟩)
  have htop : IsPLHomeomorphOn (fun x : E => w (x, 1)) L.space M.space := by
    have ht := hιL.trans hwtop
    change IsPLHomeomorphOn (fun x : E => w (x, 1)) (boundaryComplex 2 A).space
      (w '' ((boundaryComplex 2 A).space ×ˢ {(1 : ℝ)})) at ht
    rw [hw₁] at ht
    exact ht
  obtain ⟨g, hg, hgfix⟩ := exists_isPLHomeomorphOn_of_boundaryComplex A B hA hB htop
  let P₀ : Set (E × ℝ) := A.space ×ˢ {(0 : ℝ)}
  let P₁ : Set (E × ℝ) := A.space ×ˢ {(1 : ℝ)}
  let WallSource : Set (E × ℝ) := L.space ×ˢ Icc (0 : ℝ) 1
  have hP₀ : IsPolyhedron P₀ := (isPolyhedron_space A).prod
    (isHPolytope_singleton (0 : ℝ)).isPolyhedron
  have hP₁ : IsPolyhedron P₁ := (isPolyhedron_space A).prod
    (isHPolytope_singleton (1 : ℝ)).isPolyhedron
  have hWS : IsPolyhedron WallSource := hLpoly.prod isHPolytope_Icc.isPolyhedron
  have hι₀ := (isPolyhedron_space A).isPLHomeomorphOn_prod_const (0 : ℝ)
  have hι₁ := (isPolyhedron_space A).isPLHomeomorphOn_prod_const (1 : ℝ)
  let bottom : E × ℝ → E := Function.invFunOn (fun x : E => (x, (0 : ℝ))) A.space
  let top : E × ℝ → E := g ∘ Function.invFunOn (fun x : E => (x, (1 : ℝ))) A.space
  have hbottom : IsPLHomeomorphOn bottom P₀ A.space := hι₀.symm
  have htop' : IsPLHomeomorphOn top P₁ B.space := hι₁.symm.trans hg
  have hbottomPt (x : E) (hx : x ∈ A.space) : bottom (x, 0) = x :=
    hι₀.bijOn.invOn_invFunOn.1 hx
  have htopPt (x : E) (hx : x ∈ A.space) : top (x, 1) = g x :=
    congrArg g (hι₁.bijOn.invOn_invFunOn.1 hx)
  have hendsEq : EqOn bottom top (P₀ ∩ P₁) := by
    intro q hq
    have h0 : q.2 = 0 := hq.1.2
    have h1 : q.2 = 1 := hq.2.2
    exact (zero_ne_one (h0.symm.trans h1)).elim
  have hendsSurj : SurjOn bottom (P₀ ∩ P₁) (A.space ∩ B.space) := by
    intro y hy
    exact (disjoint_left.mp hdis hy.1 hy.2).elim
  obtain ⟨ends, hends, hends₀, hends₁⟩ :=
    exists_isPLHomeomorphOn_union hP₀ hP₁ hbottom htop' hendsEq hendsSurj
  have he₀ (x : E) (hx : x ∈ A.space) : ends (x, 0) = x :=
    (hends₀ (show (x, (0 : ℝ)) ∈ P₀ from ⟨hx, rfl⟩)).trans (hbottomPt x hx)
  have he₁ (x : E) (hx : x ∈ A.space) : ends (x, 1) = g x :=
    (hends₁ (show (x, (1 : ℝ)) ∈ P₁ from ⟨hx, rfl⟩)).trans (htopPt x hx)
  have hglue : EqOn ends w ((P₀ ∪ P₁) ∩ WallSource) := by
    rintro ⟨x, t⟩ ⟨he, hwx⟩
    rcases he with he | he
    · have ht : t = 0 := he.2
      subst t
      exact (he₀ x he.1).trans (hw₀ x hwx.1).symm
    · have ht : t = 1 := he.2
      subst t
      exact (he₁ x he.1).trans (hgfix hwx.1)
  have hinter : SurjOn ends ((P₀ ∪ P₁) ∩ WallSource) ((A.space ∪ B.space) ∩ Walls) := by
    intro y hy
    rcases hy.1 with hyA | hyB
    · have hyL : y ∈ L.space := hWA.subset ⟨hy.2, hyA⟩
      exact ⟨(y, 0), ⟨Or.inl ⟨hyA, rfl⟩, hyL, le_rfl, zero_le_one⟩, he₀ y hyA⟩
    · have hyM : y ∈ M.space := hWB.subset ⟨hy.2, hyB⟩
      obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩ := hw₁.symm.subset hyM
      have ht1 : t = 1 := ht
      subst t
      have hxA : x ∈ A.space := boundaryComplex_space_subset 2 A hx
      exact ⟨(x, 1), ⟨Or.inr ⟨hxA, rfl⟩, hx, zero_le_one, le_rfl⟩,
        (he₁ x hxA).trans ((hgfix hx).trans hxy)⟩
  obtain ⟨boundaryMap, hboundaryMap, hboundaryEnds, hboundaryWall⟩ :=
    exists_isPLHomeomorphOn_union (hP₀.union hP₁) hWS hends hw hglue hinter
  have hendsSet : P₀ ∪ P₁ = A.space ×ˢ ({0, 1} : Set ℝ) := by
    ext q
    constructor
    · rintro (hq | hq)
      · exact ⟨hq.1, Or.inl hq.2⟩
      · exact ⟨hq.1, Or.inr hq.2⟩
    · rintro ⟨hx, ht | ht⟩
      · exact Or.inl ⟨hx, ht⟩
      · exact Or.inr ⟨hx, ht⟩
  have hprod : IsPLBall 3 (A.space ×ˢ Icc (0 : ℝ) 1) :=
    isPLBall_three_prod hA (isPLBall_Icc zero_lt_one)
  obtain ⟨R, hRfin, hRspace⟩ := hprod.isPolyhedron.exists_simplicialComplex
  letI : Finite R.faces := hRfin.to_subtype
  have hR : IsPLBall 3 R.space := hRspace.symm ▸ hprod
  have hRbd : (boundaryComplex 3 R).space = (P₀ ∪ P₁) ∪ WallSource := by
    rw [hendsSet]
    simpa only [boundaryComplex_eq_canonical] using
      boundaryComplex_space_prism A hA zero_lt_one R hRspace
  have hboundary : IsPLHomeomorphOn boundaryMap (boundaryComplex 3 R).space
      (boundaryComplex 3 K).space := by
    rw [hRbd, ← hcover]
    exact hboundaryMap
  obtain ⟨F, hF, hFboundary⟩ :=
    exists_isPLHomeomorphOn_of_boundaryComplex R K hR hK hboundary
  have hF₀ (x : E) (hx : x ∈ A.space) : F (x, 0) = x := by
    have hp : (x, (0 : ℝ)) ∈ P₀ := ⟨hx, rfl⟩
    exact (hFboundary (hRbd.symm.subset (Or.inl (Or.inl hp)))).trans
      ((hboundaryEnds (Or.inl hp)).trans (he₀ x hx))
  have hF₁ (x : E) (hx : x ∈ A.space) : F (x, 1) = g x := by
    have hp : (x, (1 : ℝ)) ∈ P₁ := ⟨hx, rfl⟩
    exact (hFboundary (hRbd.symm.subset (Or.inl (Or.inr hp)))).trans
      ((hboundaryEnds (Or.inr hp)).trans (he₁ x hx))
  refine ⟨F, ?_, hF₀, ?_, ?_⟩
  · rwa [hRspace] at hF
  · apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      rw [hF₁ x hx]
      exact hg.bijOn.mapsTo hx
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hg.bijOn.surjOn hy
      exact ⟨(x, 1), ⟨hx, rfl⟩, (hF₁ x hx).trans hxy⟩
  · intro q hq
    exact (hFboundary (hRbd.symm.subset (Or.inr hq))).trans (hboundaryWall hq)

end RauzyN4.ActualMarkedBallWallProduct
