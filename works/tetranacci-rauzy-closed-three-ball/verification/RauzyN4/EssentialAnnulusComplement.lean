import RauzyN4.PinnedLoopCompatible

/-!
The literal complement of a specified annular neighborhood in a
connected orientable closed PL surface of Euler characteristic zero.
An essential marked interior level produces connectedness of the
actual complement.  Its PL annulus coordinates and both marked ends
are then constructed from the paid surface recognition theorem.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.EssentialAnnulusComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

/-- A genuine PL change of interval coordinates, including all three
specified values.  It is constructed by gluing two affine maps. -/
private theorem exists_marked_interval {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ q : ℝ → ℝ, IsPLHomeomorphOn q (Icc (-1 : ℝ) 1) (Icc (0 : ℝ) 1) ∧
      q (-1) = 0 ∧ q 0 = s ∧ q 1 = 1 := by
  let l : ℝ → ℝ := fun t => s * t + s
  let r : ℝ → ℝ := fun t => (1 - s) * t + s
  have hlPL : IsPiecewiseAffineOn l (Icc (-1 : ℝ) 0) := by
    exact isPiecewiseAffineOn_of_affine_of_isHPolytope
      (s • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ s) isHPolytope_Icc
  have hrPL : IsPiecewiseAffineOn r (Icc (0 : ℝ) 1) := by
    exact isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((1 - s) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ s) isHPolytope_Icc
  have hl : IsPLHomeomorphOn l (Icc (-1 : ℝ) 0) (Icc (0 : ℝ) s) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron hlPL
    constructor
    · intro t ht
      change 0 ≤ s * t + s ∧ s * t + s ≤ s
      constructor <;> nlinarith [mul_nonneg hs.1.le (show 0 ≤ t + 1 by linarith [ht.1]),
        mul_nonpos_of_nonneg_of_nonpos hs.1.le ht.2]
    constructor
    · intro t _ u _ htu
      change s * t + s = s * u + s at htu
      nlinarith [hs.1]
    · intro y hy
      have hm : s * ((y - s) / s) = y - s := by field_simp [ne_of_gt hs.1]
      refine ⟨(y - s) / s, ⟨?_, ?_⟩, ?_⟩
      · apply (le_div_iff₀ hs.1).mpr
        linarith [hy.1]
      · exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) hs.1.le
      · change s * ((y - s) / s) + s = y
        linarith
  have hr : IsPLHomeomorphOn r (Icc (0 : ℝ) 1) (Icc s (1 : ℝ)) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron hrPL
    have hs' : 0 < 1 - s := sub_pos.mpr hs.2
    constructor
    · intro t ht
      change s ≤ (1 - s) * t + s ∧ (1 - s) * t + s ≤ 1
      constructor <;> nlinarith [mul_nonneg hs'.le ht.1,
        mul_nonneg hs'.le (show 0 ≤ 1 - t by linarith [ht.2])]
    constructor
    · intro t _ u _ htu
      change (1 - s) * t + s = (1 - s) * u + s at htu
      nlinarith
    · intro y hy
      have hm : (1 - s) * ((y - s) / (1 - s)) = y - s := by field_simp [ne_of_gt hs']
      refine ⟨(y - s) / (1 - s), ⟨?_, ?_⟩, ?_⟩
      · exact div_nonneg (sub_nonneg.mpr hy.1) hs'.le
      · apply (div_le_iff₀ hs').mpr
        linarith [hy.2]
      · change (1 - s) * ((y - s) / (1 - s)) + s = y
        linarith
  have hag : EqOn l r (Icc (-1 : ℝ) 0 ∩ Icc (0 : ℝ) 1) := by
    intro t ht
    have ht0 : t = 0 := by linarith [ht.1.2, ht.2.1]
    subst t
    dsimp [l, r]
    ring
  have hsurj : SurjOn l (Icc (-1 : ℝ) 0 ∩ Icc (0 : ℝ) 1)
      (Icc (0 : ℝ) s ∩ Icc s (1 : ℝ)) := by
    intro y hy
    have hys : y = s := le_antisymm hy.1.2 hy.2.1
    refine ⟨0, by norm_num, ?_⟩
    dsimp [l]
    rw [mul_zero, zero_add, hys]
  obtain ⟨q, hq, hql, hqr⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron hl hr hag hsurj
  have hdom : Icc (-1 : ℝ) 0 ∪ Icc (0 : ℝ) 1 = Icc (-1 : ℝ) 1 := by
    ext t
    constructor
    · rintro (ht | ht) <;> constructor <;> linarith [ht.1, ht.2]
    · intro ht
      by_cases h : t ≤ 0
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨(lt_of_not_ge h).le, ht.2⟩
  have hran : Icc (0 : ℝ) s ∪ Icc s (1 : ℝ) = Icc (0 : ℝ) 1 := by
    ext t
    constructor
    · rintro (ht | ht) <;> constructor <;> linarith [ht.1, ht.2, hs.1, hs.2]
    · intro ht
      by_cases h : t ≤ s
      · exact Or.inl ⟨ht.1, h⟩
      · exact Or.inr ⟨(lt_of_not_ge h).le, ht.2⟩
  rw [hdom, hran] at hq
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · rw [hql (by norm_num : (-1 : ℝ) ∈ Icc (-1 : ℝ) 0)]
    dsimp [l]
    ring
  · rw [hql (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 0)]
    dsimp [l]
    ring
  · rw [hqr (by norm_num : (1 : ℝ) ∈ Icc (0 : ℝ) 1)]
    dsimp [r]
    ring

/-- The given actual annulus is made into a bicollar of its specified
interior level, retaining exactly its actual two boundary circles. -/
theorem exists_centered_coordinates
    {Q J : Set E} {ψ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (hlevel : ψ '' (Circle ×ˢ {s}) = J) :
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) Q ∧
      (∀ x ∈ J, ρ (x, 0) = x) ∧
      ρ '' (J ×ˢ {(-1 : ℝ)}) = ψ '' (Circle ×ˢ {(0 : ℝ)}) ∧
      ρ '' (J ×ˢ {(1 : ℝ)}) = ψ '' (Circle ×ˢ {(1 : ℝ)}) := by
  let η : (Fin 3 → ℝ) → E := fun z => ψ (z, s)
  have hη : IsPLHomeomorphOn η Circle J := by
    have hsub : Circle ×ˢ {s} ⊆ Cylinder := by
      rintro ⟨z, t⟩ ⟨hz, rfl⟩
      exact ⟨hz, hs.1.le, hs.2.le⟩
    have h := (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const s).trans
      (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron s) hsub)
    rwa [hlevel] at h
  obtain ⟨q, hq, hqneg, hqzero, hqone⟩ := exists_marked_interval hs
  let m := Function.invFunOn η Circle
  let ρ := ψ ∘ Prod.map m q
  have hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) Q :=
    (hη.symm.prodMap hq).trans hψ
  have hzero : ∀ x ∈ J, ρ (x, 0) = x := by
    intro x hx
    change ψ (m x, q 0) = x
    rw [hqzero]
    exact hη.bijOn.invOn_invFunOn.2 hx
  have himage (u v : ℝ) (hu : q u = v) :
      ρ '' (J ×ˢ {u}) = ψ '' (Circle ×ˢ {v}) := by
    change (ψ ∘ Prod.map m q) '' (J ×ˢ {u}) = _
    rw [image_comp]
    congr 1
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨hx, rfl⟩, rfl⟩
      exact ⟨hη.symm.bijOn.mapsTo hx, hu⟩
    · rintro ⟨z, t⟩ ⟨hz, ht⟩
      obtain ⟨x, hx, hmx⟩ := hη.symm.bijOn.surjOn hz
      exact ⟨(x, u), ⟨hx, rfl⟩, Prod.ext hmx (hu.trans ht.symm)⟩
  exact ⟨ρ, hρ, hzero, himage (-1) 0 hqneg, himage 1 1 hqone⟩

/-- Construct the annulus coordinates on the literal closed
complement of the specified actual annulus. -/
theorem exists_actual_annulus_complement
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K = 0)
    {Q J : Set E} {ψ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) (hQK : Q ⊆ K.space)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hlevel : ψ '' (Circle ×ˢ {s}) = J)
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = J) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧ IsOrientable 2 R ∧
      R.space = closure (K.space \ Q) ∧
      (boundaryComplex 2 R).space =
        ψ '' (Circle ×ˢ {(0 : ℝ)}) ∪ ψ '' (Circle ×ˢ {(1 : ℝ)}) ∧
      Q ∩ R.space = ψ '' (Circle ×ˢ {(0 : ℝ)}) ∪ ψ '' (Circle ×ˢ {(1 : ℝ)}) ∧
      Q ∪ R.space = K.space ∧
      ∃ g : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn g Cylinder R.space ∧
        g '' (Circle ×ˢ {(0 : ℝ)}) = ψ '' (Circle ×ˢ {(0 : ℝ)}) ∧
        g '' (Circle ×ˢ {(1 : ℝ)}) = ψ '' (Circle ×ˢ {(1 : ℝ)}) := by
  obtain ⟨ρ, hρ, hzero, hleft, hright⟩ := exists_centered_coordinates hψ hs hlevel
  have hJQ : J ⊆ Q := by
    rw [← hlevel]
    rintro x ⟨p, hp, rfl⟩
    exact hψ.bijOn.mapsTo ⟨hp.1, hp.2.symm ▸ ⟨hs.1.le, hs.2.le⟩⟩
  have hJ : IsPLSphere 1 J := by
    have hpl := (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const s).trans
      (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron s)
        (by rintro ⟨z, t⟩ ⟨hz, rfl⟩; exact ⟨hz, hs.1.le, hs.2.le⟩))
    rw [hlevel] at hpl
    exact circle_isPLSphere.of_isPLHomeomorphOn hpl
  have hnonsep : IsPreconnected (K.space \ J) := by
    by_contra hsep
    obtain ⟨D, r, hr, hDK, hJr⟩ :=
      hK.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff K hKc hor
        (by rw [hχ]) hJ (hJQ.trans hQK) hsep
    exact hJess ⟨D, r, hr, hDK, hJr.symm⟩
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAQ, hRsp, _, hRbd, hmeet, hcover⟩ :=
    hK.exists_annulus_complement K hJ (by norm_num : (-1 : ℝ) < 1) hρ hQK
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hRo : IsOrientable 2 R :=
    hor.of_space_subset K R hRK hK.isCombinatorialManifoldWithBoundary hR
  have hmeetQ : Q ∩ R.space = ρ '' (J ×ˢ {(-1 : ℝ), 1}) := by rwa [hAQ] at hmeet
  have hcoverQ : Q ∪ R.space = K.space := by rwa [hAQ] at hcover
  have hRc : IsConnected R.space := DifferentialGeometry.Topology.isConnected_complement_of_bicollar
    hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm])
    hρ.isPiecewiseAffineOn.continuousOn hρ.bijOn hzero hnonsep
  have hRχ : eulerChar R = 0 :=
    (eulerChar_eq_of_annulus_complement K A R hJ (by norm_num : (-1 : ℝ) < 1)
      (hAQ.symm ▸ hρ) hcover hmeet).trans hχ
  have hpair : ρ '' (J ×ˢ {(-1 : ℝ), 1}) =
      ψ '' (Circle ×ˢ {(0 : ℝ)}) ∪ ψ '' (Circle ×ˢ {(1 : ℝ)}) := by
    rw [← singleton_union, prod_union, image_union, hleft, hright]
  rw [hpair] at hRbd hmeetQ
  have hC₀ : IsPLSphere 1 (ψ '' (Circle ×ˢ {(0 : ℝ)})) :=
    circle_isPLSphere.of_isPLHomeomorphOn
      ((circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
        (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron (0 : ℝ))
          (by rintro ⟨z, t⟩ ⟨hz, rfl⟩; exact ⟨hz, le_rfl, zero_le_one⟩)))
  have hC₁ : IsPLSphere 1 (ψ '' (Circle ×ˢ {(1 : ℝ)})) :=
    circle_isPLSphere.of_isPLHomeomorphOn
      ((circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
        (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron (1 : ℝ))
          (by rintro ⟨z, t⟩ ⟨hz, rfl⟩; exact ⟨hz, zero_le_one, le_rfl⟩)))
  have hdis : Disjoint (ψ '' (Circle ×ˢ {(0 : ℝ)})) (ψ '' (Circle ×ˢ {(1 : ℝ)})) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
    have hqC : q ∈ Cylinder := ⟨hq.1, hq.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    have heq := congrArg Prod.snd (hψ.bijOn.injOn hpC hqC hqp.symm)
    exact zero_ne_one (hp.2.symm.trans (heq.trans hq.2))
  obtain ⟨g, hg, hg0, hg1⟩ := hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero
    R hRc hRχ hC₀ hC₁ hdis hRbd
  exact ⟨R, hRfin, hR, hRc, hRo, hRsp, hRbd, hmeetQ, hcoverQ, g, hg, hg0, hg1⟩

end RauzyN4.EssentialAnnulusComplement
