import RauzyN4.FiniteSurfaceComplement
import RauzyN4.ProperArcRectangleCoordinates
import RauzyN4.AnnularCutConnectedness
import RauzyN4.PlanarAnnulusSource

/-!
Cutting an actual annulus along an actual proper rectangle joining
its two boundary circles produces a literal complementary PL disk.
The finite complement, its two seam arcs, its four boundary arcs,
its connectedness and its Euler characteristic are all derived.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularStripComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev J : Set ℝ := Icc (-1 : ℝ) 1
private abbrev Rect := ProperArcRectangleCoordinates.rectangle
private abbrev Rim := ProperArcRectangleCoordinates.rim

def endArc (ρ : ℝ × ℝ → E) (c : ℝ) : Set E := (fun s => ρ (c, s)) '' J

def sideArc (ρ : ℝ × ℝ → E) (s : ℝ) : Set E := (fun t => ρ (t, s)) '' I

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

theorem circle_arc_complement
    {S A : Set E} (hS : IsPLSphere 1 S) {γ : ℝ → E} {a b : ℝ}
    (hab : a < b) (hγ : IsPLHomeomorphOn γ (Icc a b) A) (hAS : A ⊆ S) :
    IsPLBall 1 (closure (S \ A)) ∧ A ∪ closure (S \ A) = S ∧
      A ∩ closure (S \ A) = {γ a, γ b} := by
  classical
  have hA : IsPLBall 1 A := (isPLBall_Icc hab).of_isPLHomeomorphOn hγ
  obtain ⟨K, hKfin, hKspace⟩ := hS.isPolyhedron.exists_simplicialComplex
  obtain ⟨L, hLfin, hLspace⟩ := hA.isPolyhedron.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  have hK : IsCombinatorialManifold 1 K :=
    (show IsPLSphere 1 K.space from hKspace.symm ▸ hS).isCombinatorialManifold
  have hL : IsCombinatorialManifoldWithBoundary 1 L :=
    (show IsPLBall 1 L.space from hLspace.symm ▸ hA).isCombinatorialManifoldWithBoundary
  have hLK : L.space ⊆ K.space := hLspace.subset.trans (hAS.trans hKspace.symm.subset)
  have hγL : IsPLHomeomorphOn γ (Icc a b) L.space := hLspace.symm ▸ hγ
  have hKempty : (boundaryComplex 1 K).space = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 1 K).mem_space_iff.mp hx
    have hempty : (boundaryComplex 1 K).faces = ∅ := by
      simpa only [boundaryComplex_eq_canonical] using hK.boundaryComplex_faces_eq_empty K
    rw [hempty] at hs
    exact hs
  have hdis : Disjoint L.space (boundaryComplex 1 K).space := by
    rw [hKempty]
    exact disjoint_empty _
  have hinter := inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary K L
    hK.isCombinatorialManifoldWithBoundary hL hLK hdis
  rw [boundaryComplex_space_of_parametrized_Icc L hab hγL, hKspace, hLspace] at hinter
  refine ⟨hS.isPLBall_closure_sdiff_one hA hAS, ?_, hinter⟩
  apply Subset.antisymm
  · exact union_subset hAS (closure_minimal sdiff_subset hS.isPolyhedron.isClosed)
  · intro x hx
    by_cases hxA : x ∈ A
    · exact Or.inl hxA
    · exact Or.inr (subset_closure ⟨hx, hxA⟩)

theorem interval_pair_complex {A B : Set E}
    (hA : IsPLBall 1 A) (hB : IsPLBall 1 B) (hdis : Disjoint A B) :
    ∃ (Q : Geometry.SimplicialComplex ℝ E) (hQfin : Q.faces.Finite),
      letI := hQfin.to_subtype
      IsCombinatorialManifoldWithBoundary 1 Q ∧ Q.space = A ∪ B ∧ eulerChar Q = 2 := by
  obtain ⟨L, hLfin, hLspace⟩ := hA.isPolyhedron.exists_simplicialComplex
  obtain ⟨M, hMfin, hMspace⟩ := hB.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hLfin.to_subtype
  letI : Finite M.faces := hMfin.to_subtype
  have hL : IsPLBall 1 L.space := hLspace.symm ▸ hA
  have hM : IsPLBall 1 M.space := hMspace.symm ▸ hB
  have hLM : Disjoint L.space M.space := by rwa [hLspace, hMspace]
  obtain ⟨Q, hQfin, hQ, hQspace, _⟩ :=
    hL.isCombinatorialManifoldWithBoundary.exists_space_disjoint_union L M
      hM.isCombinatorialManifoldWithBoundary hLM
  letI : Finite Q.faces := hQfin.to_subtype
  have hχ : eulerChar Q = 2 := by
    rw [eulerChar_eq_add_of_space_disjoint_union Q L M hQspace hLM,
      eulerChar_of_isPLBall L hL, eulerChar_of_isPLBall M hM]
    norm_num
  exact ⟨Q, hQfin, hQ, hQspace.trans (by rw [hLspace, hMspace]), hχ⟩

private theorem const_prod_interval (c : ℝ) :
    IsPLHomeomorphOn (fun s : ℝ => (c, s)) J (({c} : Set ℝ) ×ˢ J) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.const ℝ ℝ c)
      isHPolytope_Icc).prod_mk
        isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.isPiecewiseAffineOn)
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact ⟨rfl, hs⟩
  · intro s _ t _ h
    exact congrArg Prod.snd h
  · rintro ⟨x, s⟩ ⟨hx, hs⟩
    exact ⟨s, hs, Prod.ext hx.symm rfl⟩

theorem end_product {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) {c : ℝ} (hc : c ∈ I) :
    IsPLHomeomorphOn (fun s => ρ (c, s)) J (endArc ρ c) := by
  have hsub : ({c} : Set ℝ) ×ˢ J ⊆ Rect := by
    rintro p ⟨hp, ht⟩
    exact ⟨(show p.1 = c from hp).symm ▸ hc, ht⟩
  have h := (const_prod_interval c).trans
    (hρ.restrict ((isHPolytope_singleton c).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have he : ρ '' (({c} : Set ℝ) ×ˢ J) = endArc ρ c := by
    rw [← (const_prod_interval c).image_eq, image_image]
    rfl
  exact he ▸ h

theorem side_product {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) {s : ℝ} (hs : s ∈ J) :
    IsPLHomeomorphOn (fun t => ρ (t, s)) I (sideArc ρ s) := by
  have hsub : I ×ˢ ({s} : Set ℝ) ⊆ Rect := by
    rintro p ⟨hp, ht⟩
    exact ⟨hp, (show p.2 = s from ht).symm ▸ hs⟩
  have hp : IsPLHomeomorphOn (fun t : ℝ => (t, s)) I (I ×ˢ ({s} : Set ℝ)) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const s
  have h := hp.trans (hρ.restrict (isHPolytope_Icc.isPolyhedron.prod
    (isHPolytope_singleton s).isPolyhedron) hsub)
  have he : ρ '' (I ×ˢ ({s} : Set ℝ)) = sideArc ρ s := by
    rw [← hp.image_eq, image_image]
    rfl
  exact he ▸ h

/-- The two end arcs of the actual strip meet distinct actual boundary
circles.  The resulting disk is the literal closed complement, with
both new seam arcs and the four boundary arcs explicitly identified. -/
theorem exists_actual_disk_complement
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    (hχK : eulerChar K = 0) {C₀ C₁ W : Set E}
    (hC₀ : IsPLSphere 1 C₀) (hC₁ : IsPLSphere 1 C₁) (hCdis : Disjoint C₀ C₁)
    (hKbd : (boundaryComplex 2 K).space = C₀ ∪ C₁)
    {ρ : ℝ × ℝ → E} (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ C₀) (h₁ : ∀ s ∈ J, ρ (1, s) ∈ C₁) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsPLBall 2 R.space ∧ R.space = closure (K.space \ W) ∧ R.space ⊆ K.space ∧
      W ∪ R.space = K.space ∧ W ∩ R.space = sideArc ρ (-1) ∪ sideArc ρ 1 ∧
      (boundaryComplex 2 R).space =
        (closure (C₀ \ endArc ρ 0) ∪ closure (C₁ \ endArc ρ 1)) ∪
          (sideArc ρ (-1) ∪ sideArc ρ 1) := by
  classical
  have hm : (-1 : ℝ) ∈ J := by norm_num
  have hp : (1 : ℝ) ∈ J := by norm_num
  have h0 : (0 : ℝ) ∈ I := by norm_num
  have h1 : (1 : ℝ) ∈ I := by norm_num
  have he₀ := end_product hρ h0
  have he₁ := end_product hρ h1
  have hsLo := side_product hρ hm
  have hsHi := side_product hρ hp
  have he₀ball : IsPLBall 1 (endArc ρ 0) := (isPLBall_Icc (by norm_num)).of_isPLHomeomorphOn he₀
  have he₁ball : IsPLBall 1 (endArc ρ 1) := (isPLBall_Icc (by norm_num)).of_isPLHomeomorphOn he₁
  have hsLoball : IsPLBall 1 (sideArc ρ (-1)) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hsLo
  have hsHiball : IsPLBall 1 (sideArc ρ 1) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hsHi
  have he₀C : endArc ρ 0 ⊆ C₀ := by rintro x ⟨s, hs, rfl⟩; exact h₀ s hs
  have he₁C : endArc ρ 1 ⊆ C₁ := by rintro x ⟨s, hs, rfl⟩; exact h₁ s hs
  have hedis : Disjoint (endArc ρ 0) (endArc ρ 1) := hCdis.mono he₀C he₁C
  have hsdis : Disjoint (sideArc ρ (-1)) (sideArc ρ 1) := by
    apply disjoint_left.mpr
    rintro x ⟨t, ht, htx⟩ ⟨u, hu, hux⟩
    have he := congrArg Prod.snd (hρ.bijOn.injOn ⟨ht, hm⟩ ⟨hu, hp⟩ (htx.trans hux.symm))
    norm_num at he
  have hWbd : W ∩ (boundaryComplex 2 K).space = endArc ρ 0 ∪ endArc ρ 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxBd⟩
      obtain ⟨⟨t, s⟩, hts, rfl⟩ := hρ.bijOn.surjOn hxW
      rcases (hproper (t, s) hts).mp hxBd with ht | ht
      · exact Or.inl ⟨s, hts.2, congrArg (fun t => ρ (t, s)) ht.symm⟩
      · exact Or.inr ⟨s, hts.2, congrArg (fun t => ρ (t, s)) ht.symm⟩
    · rintro x (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩)
      · exact ⟨hρ.bijOn.mapsTo ⟨h0, hs⟩, (hproper (0, s) ⟨h0, hs⟩).mpr (Or.inl rfl)⟩
      · exact ⟨hρ.bijOn.mapsTo ⟨h1, hs⟩, (hproper (1, s) ⟨h1, hs⟩).mpr (Or.inr rfl)⟩
  have hWC₀ : W ∩ C₀ = endArc ρ 0 := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxC⟩
      rcases hWbd.subset ⟨hxW, hKbd.symm.subset (Or.inl hxC)⟩ with hx | hx
      · exact hx
      · exact (disjoint_left.mp hCdis hxC (he₁C hx)).elim
    · rintro x ⟨s, hs, rfl⟩
      exact ⟨hρ.bijOn.mapsTo ⟨h0, hs⟩, h₀ s hs⟩
  have hWC₁ : W ∩ C₁ = endArc ρ 1 := by
    apply Subset.antisymm
    · rintro x ⟨hxW, hxC⟩
      rcases hWbd.subset ⟨hxW, hKbd.symm.subset (Or.inr hxC)⟩ with hx | hx
      · exact (disjoint_left.mp hCdis (he₀C hx) hxC).elim
      · exact hx
    · rintro x ⟨s, hs, rfl⟩
      exact ⟨hρ.bijOn.mapsTo ⟨h1, hs⟩, h₁ s hs⟩
  obtain ⟨hb₀, _, hmeet₀⟩ := circle_arc_complement hC₀ (by norm_num) he₀ he₀C
  obtain ⟨hb₁, _, hmeet₁⟩ := circle_arc_complement hC₁ (by norm_num) he₁ he₁C
  have hrectBall : IsPLBall 2 Rect :=
    isPLBall_two_prod (isPLBall_Icc zero_lt_one) (isPLBall_Icc (by norm_num))
  have hWball : IsPLBall 2 W := hrectBall.of_isPLHomeomorphOn hρ
  obtain ⟨B, hBfin, hBspace⟩ := hWball.isPolyhedron.exists_simplicialComplex
  letI : Finite B.faces := hBfin.to_subtype
  have hB : IsPLBall 2 B.space := hBspace.symm ▸ hWball
  have hρB : IsPLHomeomorphOn ρ Rect B.space := hBspace.symm ▸ hρ
  have hBbd : (boundaryComplex 2 B).space = ρ '' Rim := by
    obtain ⟨u, hu⟩ := hrectBall
    have huBd : u '' stdSimplexBoundary 2 = Rim :=
      (MarkedDiskRectangle.image_boundary_eq_frontier hu).trans
        ProperArcRectangleCoordinates.rim_eq_frontier.symm
    have h := (hu.trans hρB).image_stdSimplexBoundary_eq_boundaryComplex B rfl
    rw [image_comp, huBd] at h
    exact h.symm
  obtain ⟨Q, hQfin, hQ, hQspace, _⟩ := interval_pair_complex he₀ball he₁ball hedis
  letI : Finite Q.faces := hQfin.to_subtype
  have hBQ : B.space ∩ (boundaryComplex 2 K).space = Q.space := by
    rw [hBspace, hQspace]
    exact hWbd
  obtain ⟨R, hRfin, hR, hRsp, hRK, hcover, hseam, _, hRbd⟩ :=
    FiniteSurfaceComplement.exists_actual_complement K B Q hK
      hB.isCombinatorialManifoldWithBoundary hQ (hBspace.subset.trans hWK) hBQ
  letI : Finite R.faces := hRfin.to_subtype
  have hcutR : R.space = closure (K.space \ W) := by rwa [hBspace] at hRsp
  have hcoverR : W ∪ R.space = K.space := by rwa [hBspace] at hcover
  have hdiff : (boundaryComplex 2 B).space \ (boundaryComplex 2 K).space =
      (sideArc ρ (-1) \ {ρ (0, -1), ρ (1, -1)}) ∪
        (sideArc ρ 1 \ {ρ (0, 1), ρ (1, 1)}) := by
    apply Subset.antisymm
    · rintro x ⟨hxB, hxK⟩
      obtain ⟨p, hpRim, rfl⟩ := hBbd.subset hxB
      have hpRect := ProperArcRectangleCoordinates.rim_subset_rectangle hpRim
      rcases hpRim with hh | hv
      · rcases hh.2 with hm' | hp'
        · have he : p = (p.1, (-1 : ℝ)) := Prod.ext rfl hm'
          rw [he] at hxK ⊢
          refine Or.inl ⟨⟨p.1, hh.1, rfl⟩, ?_⟩
          rintro (h | h)
          · exact hxK (h.symm ▸ hKbd.symm.subset (Or.inl (h₀ (-1) hm)))
          · exact hxK (h.symm ▸ hKbd.symm.subset (Or.inr (h₁ (-1) hm)))
        · have he : p = (p.1, (1 : ℝ)) := Prod.ext rfl hp'
          rw [he] at hxK ⊢
          refine Or.inr ⟨⟨p.1, hh.1, rfl⟩, ?_⟩
          rintro (h | h)
          · exact hxK (h.symm ▸ hKbd.symm.subset (Or.inl (h₀ 1 hp)))
          · exact hxK (h.symm ▸ hKbd.symm.subset (Or.inr (h₁ 1 hp)))
      · exact (hxK ((hproper p hpRect).mpr hv.1)).elim
    · rintro x (⟨⟨t, ht, rfl⟩, hne⟩ | ⟨⟨t, ht, rfl⟩, hne⟩)
      · refine ⟨hBbd.symm.subset ⟨(t, -1), Or.inl ⟨ht, Or.inl rfl⟩, rfl⟩, ?_⟩
        intro hKx
        rcases (hproper (t, -1) ⟨ht, hm⟩).mp hKx with h | h
        · exact hne (Or.inl (congrArg (fun t => ρ (t, -1)) h))
        · exact hne (Or.inr (congrArg (fun t => ρ (t, -1)) h))
      · refine ⟨hBbd.symm.subset ⟨(t, 1), Or.inl ⟨ht, Or.inr rfl⟩, rfl⟩, ?_⟩
        intro hKx
        rcases (hproper (t, 1) ⟨ht, hp⟩).mp hKx with h | h
        · exact hne (Or.inl (congrArg (fun t => ρ (t, 1)) h))
        · exact hne (Or.inr (congrArg (fun t => ρ (t, 1)) h))
  have hseamSet : closure ((boundaryComplex 2 B).space \ (boundaryComplex 2 K).space) =
      sideArc ρ (-1) ∪ sideArc ρ 1 := by
    rw [hdiff, closure_union, hsLo.closure_sdiff_endpoints zero_lt_one,
      hsHi.closure_sdiff_endpoints zero_lt_one]
  have hseamR : W ∩ R.space = sideArc ρ (-1) ∪ sideArc ρ 1 := by
    rw [← hBspace]
    exact hseam.trans hseamSet
  have hCdiff₀ : C₀ \ B.space = C₀ \ endArc ρ 0 := by
    rw [hBspace, ← hWC₀]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hCdiff₁ : C₁ \ B.space = C₁ \ endArc ρ 1 := by
    rw [hBspace, ← hWC₁]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  have hboundary : (boundaryComplex 2 R).space =
      (closure (C₀ \ endArc ρ 0) ∪ closure (C₁ \ endArc ρ 1)) ∪
        (sideArc ρ (-1) ∪ sideArc ρ 1) := by
    rw [hRbd, hseamSet, hKbd, union_sdiff_distrib, closure_union, hCdiff₀, hCdiff₁]
  have hcorner0Lo : ρ (0, -1) ∈ closure (C₀ \ endArc ρ 0) :=
    (hmeet₀.symm.subset (Or.inl rfl)).2
  have hcorner0Hi : ρ (0, 1) ∈ closure (C₀ \ endArc ρ 0) :=
    (hmeet₀.symm.subset (Or.inr rfl)).2
  have hcorner1Lo : ρ (1, -1) ∈ closure (C₁ \ endArc ρ 1) :=
    (hmeet₁.symm.subset (Or.inl rfl)).2
  have hcorner1Hi : ρ (1, 1) ∈ closure (C₁ \ endArc ρ 1) :=
    (hmeet₁.symm.subset (Or.inr rfl)).2
  have hbdconn : IsConnected (boundaryComplex 2 R).space := by
    have hc := ((hb₀.isConnected.union
      (show (closure (C₀ \ endArc ρ 0) ∩ sideArc ρ (-1)).Nonempty from
        ⟨ρ (0, -1), hcorner0Lo, ⟨0, h0, rfl⟩⟩) hsLoball.isConnected).union
      (show ((closure (C₀ \ endArc ρ 0) ∪ sideArc ρ (-1)) ∩
          closure (C₁ \ endArc ρ 1)).Nonempty from
        ⟨ρ (1, -1), Or.inr ⟨1, h1, rfl⟩, hcorner1Lo⟩) hb₁.isConnected).union
      (show (((closure (C₀ \ endArc ρ 0) ∪ sideArc ρ (-1)) ∪
          closure (C₁ \ endArc ρ 1)) ∩ sideArc ρ 1).Nonempty from
        ⟨ρ (0, 1), Or.inl (Or.inl hcorner0Hi), ⟨0, h0, rfl⟩⟩) hsHiball.isConnected
    rw [hboundary]
    convert hc using 1 <;> ext x <;> simp only [mem_union] <;> tauto
  have hRc : IsConnected R.space :=
    AnnularCutConnectedness.isConnected_remainder_of_seam_carried hKc.isPreconnected
      (isPolyhedron_space R).isClosed hWball.isPolyhedron.isClosed
      ((union_comm R.space W).trans hcoverR)
      (fun x hx => hboundary.symm.subset (Or.inr (hseamR.subset ⟨hx.2, hx.1⟩)))
      (boundaryComplex_space_subset 2 R) hbdconn
  obtain ⟨M, hMfin, _, hMspace, hχM⟩ := interval_pair_complex hsLoball hsHiball hsdis
  letI : Finite M.faces := hMfin.to_subtype
  have hMseam : M.space = B.space ∩ R.space := by
    rw [hBspace]
    exact hMspace.trans hseamR.symm
  have hχR : eulerChar R = 1 := by
    have h := eulerChar_eq_add_sub_of_space_union K B R M
      (by rw [hBspace]; exact hcoverR.symm) hMseam
    rw [hχK, eulerChar_of_isPLBall B hB, hχM] at h
    omega
  letI : Finite (boundaryComplex 2 R).faces := (boundaryComplex_faces_finite 2 R).to_subtype
  have hbdcircle : IsPLSphere 1 (boundaryComplex 2 R).space :=
    isPLSphere_one_of_edgeGraph_connected (boundaryComplex 2 R)
      (isCombinatorialManifold_boundaryComplex R hR)
      (edgeGraph_connected_of_isConnected_space (boundaryComplex 2 R) hbdconn)
  obtain ⟨r, hr, _⟩ := hR.exists_isPLHomeomorphOn_of_eulerChar_eq_one
    R hRc hbdcircle rfl hχR
  exact ⟨R, hRfin, ⟨r, hr⟩, hcutR, hRK, hcoverR, hseamR, hboundary⟩

/-- Actual annulus coordinates supply all surface, connectedness,
boundary-circle and Euler inputs of the complementary-disk theorem. -/
theorem exists_for_actual_annulus
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {φ : (Fin 3 → ℝ) × ℝ → E}
    (hφ : IsPLHomeomorphOn φ (stdSimplexBoundary 2 ×ˢ I) K.space)
    {W : Set E} {ρ : ℝ × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ Rect W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ Rect, ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (h₀ : ∀ s ∈ J, ρ (0, s) ∈ φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}))
    (h₁ : ∀ s ∈ J, ρ (1, s) ∈ φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsPLBall 2 R.space ∧ R.space = closure (K.space \ W) ∧ R.space ⊆ K.space ∧
      W ∪ R.space = K.space ∧ W ∩ R.space = sideArc ρ (-1) ∪ sideArc ρ 1 ∧
      (boundaryComplex 2 R).space =
        (closure ((φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) \ endArc ρ 0) ∪
          closure ((φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) \ endArc ρ 1)) ∪
            (sideArc ρ (-1) ∪ sideArc ρ 1) := by
  classical
  have hCircle : IsPLSphere 1 (stdSimplexBoundary 2) := by
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPLSphere_simplexBoundary_std 1
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hφ
  have hC (t : ℝ) (ht : t ∈ I) :
      IsPLSphere 1 (φ '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    have hsub : stdSimplexBoundary 2 ×ˢ {t} ⊆ stdSimplexBoundary 2 ×ˢ I := by
      intro p hp
      exact ⟨hp.1, (show p.2 = t from hp.2).symm ▸ ht⟩
    exact hCircle.of_isPLHomeomorphOn
      ((hCircle.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
        (hφ.restrict (hCircle.isPolyhedron.prod (isHPolytope_singleton t).isPolyhedron) hsub))
  have hCdis : Disjoint (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}))
      (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hpI : p ∈ stdSimplexBoundary 2 ×ˢ I :=
      ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ (by norm_num)⟩
    have hqI : q ∈ stdSimplexBoundary 2 ×ˢ I :=
      ⟨hq.1, (show q.2 = 1 from hq.2).symm ▸ (by norm_num)⟩
    have he := congrArg Prod.snd (hφ.bijOn.injOn hpI hqI (hpx.trans hqx.symm))
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    rw [hp0, hq1] at he
    norm_num at he
  have hbd : (boundaryComplex 2 K).space =
      (φ '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})) ∪
        (φ '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) := by
    rw [hKbd, ← image_union, ← prod_union, singleton_union]
  have hKc : IsConnected K.space := by
    rw [← hφ.image_eq]
    exact (hCircle.isConnected.prod (isConnected_Icc zero_le_one)).image _
      hφ.isPiecewiseAffineOn.continuousOn
  let L := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite L.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hL : IsPLSphere 1 L.space := isPLSphere_simplexBoundary_std 1
  have hLspace : L.space = stdSimplexBoundary 2 := simplexBoundary_stdVertices_space 1
  have hφ' : IsPLHomeomorphOn φ (L.space ×ˢ I) K.space := by
    rw [hLspace]
    exact hφ
  have hχ : eulerChar K = 0 :=
    eulerChar_eq_zero_of_isPLHomeomorphOn_prod_Icc L K hL zero_le_one hφ'
  exact exists_actual_disk_complement K hK hKc hχ (hC 0 (by norm_num))
    (hC 1 (by norm_num)) hCdis hbd hρ hWK hproper h₀ h₁

end RauzyN4.AnnularStripComplement
