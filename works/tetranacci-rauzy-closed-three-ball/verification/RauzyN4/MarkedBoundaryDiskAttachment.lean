import RauzyN4.AnnulusEssentialLevels
import RauzyN4.CollarCoreShift

/-!
Restore a specified PL rim after the actual disk producer.  A boundary
annulus first enlarges the disk.  The whole enlarged disk is moved into
the actual collar core and then joined to its original rim by a vertical
collar annulus.  The resulting disk is proper and fixes every specified
boundary parameter.  All collar maps are constructed from the same
finite three-manifold.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MarkedBoundaryDiskAttachment

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem reverse_interval :
    IsPLHomeomorphOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) isHPolytope_Icc)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change 1 - t ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [ht.1, ht.2]
  · intro s _ t _ hst
    change 1 - s = 1 - t at hst
    linarith
  · intro t ht
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    change 1 - (1 - t) = t
    ring

/-- Any actual embedded disk whose rim is the given circle can be
reparametrized to the given PL circle map, pointwise. -/
theorem reparametrize_disk_boundary
    {Q J : Set E} {q γ : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hqJ : q '' stdSimplexBoundary 2 = J) :
    ∃ r : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q ∧ EqOn r γ (stdSimplexBoundary 2) := by
  have hid : IsPLHomeomorphOn (id : (Fin 3 → ℝ) → (Fin 3 → ℝ))
      (stdSimplex ℝ (Fin 3)) (stdSimplex ℝ (Fin 3)) :=
    (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_id
  have hboundary : IsPLHomeomorphOn γ (id '' stdSimplexBoundary 2)
      (q '' stdSimplexBoundary 2) := by
    rw [image_id, hqJ]
    exact hγ
  obtain ⟨r, hr, hfix⟩ := exists_isPLHomeomorphOn_of_stdSimplexBoundary hid hq hboundary
  rw [image_id] at hfix
  exact ⟨r, hr, hfix⟩

/-- Enlarge an actual proper disk along an actual boundary annulus and
then restore properness with the internally produced full collar.
The original prescribed circle is fixed pointwise. -/
theorem exists_proper_disk_of_boundary_annulus
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {D A J : Set E} {r γ : (Fin 3 → ℝ) → E} {α : E × ℝ → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDK : D ⊆ K.space)
    (hproper : D ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    (hα : IsPLHomeomorphOn α ((r '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) A)
    (hα0 : ∀ x ∈ r '' stdSimplexBoundary 2, α (x, 0) = x)
    (hAbd : A ⊆ (boundaryComplex 3 K).space)
    (hα1 : α '' ((r '' stdSimplexBoundary 2) ×ˢ {(1 : ℝ)}) = J)
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J) :
    ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ K.space ∧
      Q ∩ (boundaryComplex 3 K).space = J ∧ EqOn q γ (stdSimplexBoundary 2) := by
  let Bd := boundaryComplex 3 K
  letI : Finite Bd.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hBd : IsCombinatorialManifold 2 Bd := isCombinatorialManifold_boundaryComplex K hK
  have hJsphere : IsPLSphere 1 J := ⟨γ, hγ⟩
  have hJpoly : IsPolyhedron J := hJsphere.isPolyhedron
  have hJA : J ⊆ A := by
    rw [← hα1]
    rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
    exact hα.bijOn.mapsTo ⟨hx, by rw [show t = 1 from ht]; norm_num⟩
  have hJbd : J ⊆ Bd.space := hJA.trans hAbd
  have hJK : J ⊆ K.space := hJbd.trans (boundaryComplex_space_subset 3 K)
  have hmeet : A ∩ D = r '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · exact fun y hy => hproper.subset ⟨hy.2, hAbd hy.1⟩
    · intro y hy
      exact ⟨hα.image_eq.subset ⟨(y, 0), ⟨hy, by norm_num⟩, hα0 y hy⟩,
        (hproper.symm.subset hy).1⟩
  obtain ⟨q₀, hq₀, hq₀rim, -⟩ :=
    hr.exists_isPLHomeomorphOn_union_collar (by norm_num : (0 : ℝ) < 1) hα hα0 hmeet
  have hq₀J : q₀ '' stdSimplexBoundary 2 = J := hq₀rim.trans hα1
  have hDAK : D ∪ A ⊆ K.space :=
    union_subset hDK (hAbd.trans (boundaryComplex_space_subset 3 K))
  obtain ⟨W, c, R, hW, hWK, hc, hbottom, _, _, _, _, _, _, _⟩ :=
    hK.exists_isPLHomeomorphOn_surface_prod_Icc K Bd
      hBd.isCombinatorialManifoldWithBoundary subset_rfl (a := 0) (b := 2) (by norm_num)
  obtain ⟨s, hs, _, hsc⟩ := CollarCoreShift.exists_collar_core_map K hK hc hWK hbottom
  let Core := K.space \ c '' (Bd.space ×ˢ Ico (0 : ℝ) 1)
  have hsCore : IsPLHomeomorphOn s K.space Core := hs
  have hCoreBd : Disjoint Core Bd.space := by
    apply disjoint_left.mpr
    intro x hx hxbd
    exact hx.2 ⟨(x, 0), ⟨hxbd, by norm_num⟩, hbottom x hxbd⟩
  have hsBd : ∀ x ∈ Bd.space, s x = c (x, 1) := by
    intro x hx
    have h := hsc x hx 0 (by norm_num)
    rw [hbottom x hx] at h
    norm_num at h
    exact h
  let Q₁ := s '' (D ∪ A)
  let J₁ := s '' J
  have hQ₁ : IsPLHomeomorphOn (s ∘ q₀) (stdSimplex ℝ (Fin 3)) Q₁ :=
    hq₀.trans (hsCore.restrict (IsPLBall.isPolyhedron ⟨q₀, hq₀⟩) hDAK)
  have hQ₁core : Q₁ ⊆ Core := (image_mono hDAK).trans hsCore.image_eq.subset
  have hQ₁rim : (s ∘ q₀) '' stdSimplexBoundary 2 = J₁ := by
    rw [image_comp, hq₀J]
  have hJJ₁ : IsPLHomeomorphOn s J J₁ := hsCore.restrict hJpoly hJK
  let v := Function.invFunOn s J
  have hv : IsPLHomeomorphOn v J₁ J := hJJ₁.symm
  let V := c '' (J ×ˢ Icc (0 : ℝ) 1)
  let β : E × ℝ → E := c ∘ Prod.map v (fun t : ℝ => 1 - t)
  have hsub : J ×ˢ Icc (0 : ℝ) 1 ⊆ Bd.space ×ˢ Icc (0 : ℝ) 2 :=
    prod_mono hJbd (fun t ht => ⟨ht.1, ht.2.trans (by norm_num)⟩)
  have hβ : IsPLHomeomorphOn β (J₁ ×ˢ Icc (0 : ℝ) 1) V :=
    (hv.prodMap reverse_interval).trans
      (hc.restrict (hJpoly.prod isHPolytope_Icc.isPolyhedron) hsub)
  have hβ0 : ∀ y ∈ J₁, β (y, 0) = y := by
    intro y hy
    change c (v y, 1 - (0 : ℝ)) = y
    rw [sub_zero, ← hsBd (v y) (hJbd (hv.bijOn.mapsTo hy))]
    exact hJJ₁.bijOn.invOn_invFunOn.2 hy
  have hVcore : V ∩ Core = J₁ := by
    apply Subset.antisymm
    · rintro y ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩, hycore⟩
      have ht1 : t = 1 := by
        by_contra hne
        exact hycore.2 ⟨(x, t), ⟨hJbd hx, ht.1, lt_of_le_of_ne ht.2 hne⟩, rfl⟩
      rw [ht1, ← hsBd x (hJbd hx)]
      exact ⟨x, hx, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      refine ⟨?_, hsCore.bijOn.mapsTo (hJK hx)⟩
      rw [hsBd x (hJbd hx)]
      exact ⟨(x, 1), ⟨hx, by norm_num⟩, rfl⟩
  have hJ₁Q₁ : J₁ ⊆ Q₁ := by
    rw [← hQ₁rim]
    rintro y ⟨x, hx, rfl⟩
    exact hQ₁.bijOn.mapsTo hx.1
  have hVQ₁ : V ∩ Q₁ = J₁ := Subset.antisymm
    (fun y hy => hVcore.subset ⟨hy.1, hQ₁core hy.2⟩)
    (fun y hy => ⟨(hVcore.symm.subset hy).1, hJ₁Q₁ hy⟩)
  have hβ1 : β '' (J₁ ×ˢ {(1 : ℝ)}) = J := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      change c (v x, 1 - t) ∈ J
      rw [show t = 1 from ht, sub_self, hbottom (v x) (hJbd (hv.bijOn.mapsTo hx))]
      exact hv.bijOn.mapsTo hx
    · intro x hx
      refine ⟨(s x, 1), ⟨hJJ₁.bijOn.mapsTo hx, rfl⟩, ?_⟩
      change c (v (s x), 1 - (1 : ℝ)) = x
      have hinv : v (s x) = x := hJJ₁.bijOn.invOn_invFunOn.1 hx
      rw [hinv, sub_self, hbottom x (hJbd hx)]
  have hβ' : IsPLHomeomorphOn β (((s ∘ q₀) '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) V := by
    rw [hQ₁rim]
    exact hβ
  obtain ⟨q₂, hq₂, hq₂rim, -⟩ := hQ₁.exists_isPLHomeomorphOn_union_collar
    (by norm_num : (0 : ℝ) < 1) hβ'
    (fun x hx => hβ0 x (hQ₁rim.subset hx)) (hVQ₁.trans hQ₁rim.symm)
  have hq₂J : q₂ '' stdSimplexBoundary 2 = J := by
    rw [hq₂rim, hQ₁rim, hβ1]
  have hVK : V ⊆ K.space :=
    (image_mono hsub).trans (hc.image_eq.subset.trans hWK)
  have hVbd : V ∩ Bd.space = J := by
    apply Subset.antisymm
    · rintro y ⟨⟨⟨x, t⟩, ⟨hx, ht⟩, hxy⟩, hybd⟩
      have heq := hc.bijOn.injOn (hsub ⟨hx, ht⟩)
        (show (y, 0) ∈ Bd.space ×ˢ Icc (0 : ℝ) 2 from ⟨hybd, by norm_num⟩)
        (hxy.trans (hbottom y hybd).symm)
      have hxy' : x = y := congrArg Prod.fst heq
      exact hxy' ▸ hx
    · intro y hy
      exact ⟨⟨(y, 0), ⟨hy, by norm_num⟩, hbottom y (hJbd hy)⟩, hJbd hy⟩
  have hnewproper : (Q₁ ∪ V) ∩ Bd.space = J := by
    rw [union_inter_distrib_right, (hCoreBd.mono_left hQ₁core).inter_eq, empty_union, hVbd]
  obtain ⟨q, hq, hfix⟩ := reparametrize_disk_boundary hq₂ hγ hq₂J
  exact ⟨Q₁ ∪ V, q, hq, union_subset (hQ₁core.trans sdiff_subset) hVK, hnewproper, hfix⟩

/-- An actual essential disk rim in the interior of a boundary annulus
is joined to its prescribed late boundary circle.  The joining annulus,
the inward collar, and the new proper disk are all produced internally. -/
theorem exists_proper_disk_of_essential_boundary_rim
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {D A J : Set E} {r γ : (Fin 3 → ℝ) → E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hDK : D ⊆ K.space)
    (hproper : D ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    (hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hAbd : A ⊆ (boundaryComplex 3 K).space)
    (hJlate : h '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) = J)
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hRinside : r '' stdSimplexBoundary 2 ⊆
      A \ (h '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∪
        h '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})))
    (hRessential : ¬ ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ A ∧
        q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2) :
    ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ K.space ∧
      Q ∩ (boundaryComplex 3 K).space = J ∧ EqOn q γ (stdSimplexBoundary 2) := by
  let C := r '' stdSimplexBoundary 2
  have hC : IsPLSphere 1 C := hr.isPLSphere_image_stdSimplexBoundary
  obtain ⟨g, levels, hg, _, hg1, hlevels⟩ :=
    AnnulusEssentialLevels.exists_essential_levels hh
      (C := {C}) (finite_singleton C)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hC)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hRinside)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hRessential)
      (by
        intro T hT U hU hTU
        exact (hTU ((mem_singleton_iff.mp hT).trans (mem_singleton_iff.mp hU).symm)).elim)
  obtain ⟨ha, hga⟩ := hlevels C (mem_singleton C)
  let a := levels C
  have hCirclePoly : IsPolyhedron (stdSimplexBoundary 2) := by
    letI : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
      (simplexBoundary_faces_finite _ _).to_subtype
    rw [← simplexBoundary_stdVertices_space 1]
    exact isPolyhedron_space _
  let k : (Fin 3 → ℝ) → E := fun z => g (z, a)
  have hk : IsPLHomeomorphOn k (stdSimplexBoundary 2) C := by
    have hs : stdSimplexBoundary 2 ×ˢ ({a} : Set ℝ) ⊆
        stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      rintro p ⟨hp, hpa⟩
      refine ⟨hp, ?_⟩
      rw [show p.2 = a from hpa]
      exact ⟨ha.1.le, ha.2.le⟩
    have hk' := (hCirclePoly.isPLHomeomorphOn_prod_const a).trans
      (hg.restrict (isPolyhedron_prod_singleton hCirclePoly a) hs)
    change IsPLHomeomorphOn k (stdSimplexBoundary 2)
      (g '' (stdSimplexBoundary 2 ×ˢ {a})) at hk'
    rw [hga] at hk'
    exact hk'
  let v := Function.invFunOn k (stdSimplexBoundary 2)
  have hv : IsPLHomeomorphOn v C (stdSimplexBoundary 2) := hk.symm
  have htime : IsPLHomeomorphOn (fun t : ℝ => (1 - a) * t + a)
      (Icc (0 : ℝ) 1) (Icc a 1) :=
    isPLHomeomorphOn_mul_add_Icc (m := 1 - a) (c := a)
      (a := 0) (b := 1) (a' := a) (b' := 1)
      (sub_pos.mpr ha.2) (by ring) (by ring)
  have hsub : stdSimplexBoundary 2 ×ˢ Icc a 1 ⊆
      stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨hp.1, le_trans ha.1.le hp.2.1, hp.2.2⟩
  let A' := g '' (stdSimplexBoundary 2 ×ˢ Icc a 1)
  let α : E × ℝ → E := g ∘ Prod.map v (fun t : ℝ => (1 - a) * t + a)
  have hα : IsPLHomeomorphOn α (C ×ˢ Icc (0 : ℝ) 1) A' :=
    (hv.prodMap htime).trans
      (hg.restrict (hCirclePoly.prod isHPolytope_Icc.isPolyhedron) hsub)
  have hα0 : ∀ x ∈ C, α (x, 0) = x := by
    intro x hx
    change g (v x, (1 - a) * 0 + a) = x
    rw [mul_zero, zero_add]
    exact hk.bijOn.invOn_invFunOn.2 hx
  have hA'bd : A' ⊆ (boundaryComplex 3 K).space :=
    (image_mono hsub).trans (hg.image_eq.subset.trans hAbd)
  have hα1 : α '' (C ×ˢ {(1 : ℝ)}) = J := by
    rw [← hJlate, ← hg1]
    apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(v x, 1), ⟨hv.bijOn.mapsTo hx, rfl⟩, ?_⟩
      change g (v x, 1) = g (v x, (1 - a) * t + a)
      rw [show t = 1 from ht]
      exact congrArg g (Prod.ext rfl (by ring))
    · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      obtain ⟨x, hx, hvx⟩ := hv.bijOn.surjOn hz
      refine ⟨(x, 1), ⟨hx, rfl⟩, ?_⟩
      change g (v x, (1 - a) * 1 + a) = g (z, t)
      rw [hvx, show t = 1 from ht]
      exact congrArg g (Prod.ext rfl (by ring))
  exact exists_proper_disk_of_boundary_annulus K hK hr hDK hproper
    hα hα0 hA'bd hα1 hγ

end RauzyN4.MarkedBoundaryDiskAttachment
