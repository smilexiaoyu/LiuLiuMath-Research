import RauzyN4.AnnulusPairedCircleCoordinates

/-!
Two disjoint essential PL circles in a finite connected orientable
surface of Euler characteristic zero cobound an actual PL annulus.
The specified parametrization of the second circle is retained
pointwise.  This works in any finite-dimensional ambient vector space;
no embedding of the ambient three-manifold as a solid torus is assumed.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ChiZeroCircleAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem stdCircle_polyhedron : IsPolyhedron (stdSimplexBoundary 2) := by
  let _ : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

private theorem reverse_half_interval {t : ℝ} (ht : 0 < t) :
    IsPLHomeomorphOn (fun u : ℝ => (-2 * t) * u + t)
      (Icc (0 : ℝ) (1 / 2)) (Icc (0 : ℝ) t) := by
  refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((-2 * t) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ t) isHPolytope_Icc) ⟨?_, ?_, ?_⟩
  · intro u hu
    change 0 ≤ (-2 * t) * u + t ∧ (-2 * t) * u + t ≤ t
    constructor
    · nlinarith [mul_nonneg ht.le (show 0 ≤ 1 / 2 - u by linarith [hu.2])]
    · nlinarith [mul_nonneg ht.le hu.1]
  · intro u _ v _ huv
    change (-2 * t) * u + t = (-2 * t) * v + t at huv
    nlinarith
  · intro v hv
    have hden : 0 < 2 * t := by positivity
    have hmul : (2 * t) * ((t - v) / (2 * t)) = t - v := by
      field_simp
    refine ⟨(t - v) / (2 * t), ⟨?_, ?_⟩, ?_⟩
    · exact div_nonneg (sub_nonneg.mpr hv.2) hden.le
    · apply (div_le_iff₀ hden).mpr
      nlinarith [hv.1]
    · change (-2 * t) * ((t - v) / (2 * t)) + t = v
      nlinarith

/-- Attach half of the actual bicollar to the part of its complementary
annulus ending at the selected essential level. -/
theorem exists_marked_annulus_of_collar_and_level
    {J L W R : Set E} {γ : (Fin 3 → ℝ) → E}
    (hJ : IsPLSphere 1 J)
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) R)
    (hg0 : g '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = ρ '' (J ×ˢ {(-1 : ℝ)}))
    (hg1 : g '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) = ρ '' (J ×ˢ {(1 : ℝ)}))
    (hmeet : W ∩ R = ρ '' (J ×ˢ {(-1 : ℝ)}) ∪ ρ '' (J ×ˢ {(1 : ℝ)}))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hlevel : g '' (stdSimplexBoundary 2 ×ˢ {t}) = L) :
    ∃ (A : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      A ⊆ W ∪ R ∧
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = L ∧
      ∀ z ∈ stdSimplexBoundary 2, k (z, 1) = γ z := by
  let B := stdSimplexBoundary 2
  let C₀ := ρ '' (J ×ˢ {(-1 : ℝ)})
  let C₁ := ρ '' (J ×ˢ {(1 : ℝ)})
  let S₀ := g '' (B ×ˢ Icc (0 : ℝ) t)
  let W₀ := ρ '' (J ×ˢ Icc (-1 : ℝ) 0)
  have hJpoly : IsPolyhedron J := hJ.isPolyhedron
  have hg0PL : IsPLHomeomorphOn g (B ×ˢ {(0 : ℝ)}) C₀ := by
    have h := hg.restrict (isPolyhedron_prod_singleton stdCircle_polyhedron (0 : ℝ))
      (by rintro ⟨x, u⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩)
    rwa [hg0] at h
  have hbase : IsPLHomeomorphOn (fun z => g (z, (0 : ℝ))) B C₀ :=
    (stdCircle_polyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)).trans hg0PL
  have hcollarBase : IsPLHomeomorphOn (fun z => ρ (γ z, (-1 : ℝ))) B C₀ := by
    have hr := hρ.restrict (isPolyhedron_prod_singleton hJpoly (-1 : ℝ))
      (by rintro ⟨x, u⟩ ⟨hx, rfl⟩; exact ⟨hx, by norm_num⟩)
    exact (hγ.trans (hJpoly.isPLHomeomorphOn_prod_const (-1 : ℝ))).trans hr
  obtain ⟨ψ, hψ, hpair⟩ := AnnulusPairedCircleCoordinates.exists_actual_pairing hbase hcollarBase
  let ℓ : (Fin 3 → ℝ) × ℝ → E := g ∘ Prod.map ψ (fun u : ℝ => (-2 * t) * u + t)
  let r : (Fin 3 → ℝ) × ℝ → E := ρ ∘ Prod.map γ (fun u : ℝ => 2 * u - 2)
  have hSsub : B ×ˢ Icc (0 : ℝ) t ⊆ B ×ˢ Icc (0 : ℝ) 1 :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans ht.2.le⟩
  have hWsub : J ×ˢ Icc (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans (by norm_num)⟩
  have hℓ : IsPLHomeomorphOn ℓ (B ×ˢ Icc (0 : ℝ) (1 / 2)) S₀ :=
    (hψ.prodMap (reverse_half_interval ht.1)).trans
      (hg.restrict (stdCircle_polyhedron.prod isHPolytope_Icc.isPolyhedron) hSsub)
  have hr : IsPLHomeomorphOn r (B ×ˢ Icc (1 / 2 : ℝ) 1) W₀ := by
    have htime := isPLHomeomorphOn_mul_add_Icc (m := (2 : ℝ)) (c := -2)
      (a := 1 / 2) (b := 1) (a' := -1) (b' := 0)
      (by norm_num) (by norm_num) (by norm_num)
    have hprod : IsPLHomeomorphOn (Prod.map γ (fun u : ℝ => 2 * u - 2))
        (B ×ˢ Icc (1 / 2 : ℝ) 1) (J ×ˢ Icc (-1 : ℝ) 0) := by
      exact (hγ.prodMap htime).congr (by intro p _; simp [Prod.map, sub_eq_add_neg])
    exact hprod.trans (hρ.restrict (hJpoly.prod isHPolytope_Icc.isPolyhedron) hWsub)
  have hS₀R : S₀ ⊆ R := by
    rintro x ⟨p, hp, rfl⟩
    exact hg.bijOn.mapsTo (hSsub hp)
  have hW₀W : W₀ ⊆ W := by
    rintro x ⟨p, hp, rfl⟩
    exact hρ.bijOn.mapsTo (hWsub hp)
  have htarget : S₀ ∩ W₀ = C₀ := by
    apply Subset.antisymm
    · intro x hx
      have hxmeet : x ∈ W ∩ R := ⟨hW₀W hx.2, hS₀R hx.1⟩
      rw [hmeet] at hxmeet
      rcases hxmeet with hx0 | hx1
      · exact hx0
      · obtain ⟨p, hp, hpx⟩ := hx.1
        rw [← hg1] at hx1
        obtain ⟨⟨z, u⟩, ⟨hz, rfl⟩, hzx⟩ := hx1
        have heq := hg.bijOn.injOn (hSsub hp) ⟨hz, by norm_num⟩ (hpx.trans hzx.symm)
        have htime : p.2 = (1 : ℝ) := congrArg Prod.snd heq
        exfalso
        linarith [hp.2.2, ht.2]
    · intro x hx
      refine ⟨?_, ?_⟩
      · change x ∈ ρ '' (J ×ˢ {(-1 : ℝ)}) at hx
        rw [← hg0] at hx
        obtain ⟨⟨z, u⟩, ⟨hz, rfl⟩, hzx⟩ := hx
        exact ⟨(z, 0), ⟨hz, le_rfl, ht.1.le⟩, hzx⟩
      · obtain ⟨⟨z, u⟩, ⟨hz, rfl⟩, hzx⟩ := hx
        exact ⟨(z, -1), ⟨hz, by norm_num⟩, hzx⟩
  have hseamL (z : Fin 3 → ℝ) : ℓ (z, 1 / 2) = g (ψ z, 0) := by
    simp only [ℓ, Function.comp_apply, Prod.map_apply]
    congr 2
    ring
  have hseamR (z : Fin 3 → ℝ) : r (z, 1 / 2) = ρ (γ z, -1) := by
    norm_num [r, Prod.map]
  have hEq : EqOn ℓ r ((B ×ˢ Icc (0 : ℝ) (1 / 2)) ∩ (B ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    rintro ⟨z, u⟩ ⟨⟨hz, huL⟩, ⟨_, huR⟩⟩
    have hu : u = 1 / 2 := le_antisymm huL.2 huR.1
    subst u
    exact (hseamL z).trans ((hpair z hz).trans (hseamR z).symm)
  have hSurj : SurjOn ℓ ((B ×ˢ Icc (0 : ℝ) (1 / 2)) ∩ (B ×ˢ Icc (1 / 2 : ℝ) 1))
      (S₀ ∩ W₀) := by
    intro y hy
    rw [htarget] at hy
    obtain ⟨z, hz, hzy⟩ := hcollarBase.bijOn.surjOn hy
    exact ⟨(z, 1 / 2), ⟨⟨hz, by norm_num⟩, ⟨hz, by norm_num⟩⟩,
      (hseamL z).trans ((hpair z hz).trans hzy)⟩
  obtain ⟨k, hk, hkℓ, hkr⟩ := exists_isPLHomeomorphOn_union
    (stdCircle_polyhedron.prod isHPolytope_Icc.isPolyhedron)
    (stdCircle_polyhedron.prod isHPolytope_Icc.isPolyhedron) hℓ hr hEq hSurj
  have hcover : (B ×ˢ Icc (0 : ℝ) (1 / 2)) ∪ (B ×ˢ Icc (1 / 2 : ℝ) 1) =
      B ×ˢ Icc (0 : ℝ) 1 := by
    ext p
    constructor
    · rintro (hp | hp) <;> exact ⟨hp.1, by constructor <;> linarith [hp.2.1, hp.2.2]⟩
    · intro hp
      by_cases ht : p.2 ≤ 1 / 2
      · exact Or.inl ⟨hp.1, hp.2.1, ht⟩
      · exact Or.inr ⟨hp.1, (not_le.mp ht).le, hp.2.2⟩
  rw [hcover] at hk
  refine ⟨S₀ ∪ W₀, k, hk, union_subset (hS₀R.trans subset_union_right)
    (hW₀W.trans subset_union_left), ?_, ?_⟩
  · rw [← hlevel]
    apply Subset.antisymm
    · rintro y ⟨⟨z, u⟩, ⟨hz, rfl⟩, hzy⟩
      refine ⟨(ψ z, t), ⟨hψ.bijOn.mapsTo hz, rfl⟩, ?_⟩
      have hkz := hkℓ (show (z, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) (1 / 2) from ⟨hz, by norm_num⟩)
      have hval : k (z, 0) = g (ψ z, t) := by simpa [ℓ, Prod.map] using hkz
      exact hval.symm.trans hzy
    · rintro y ⟨⟨z, u⟩, ⟨hz, hu⟩, hzy⟩
      have hut : u = t := hu
      subst u
      obtain ⟨w, hw, hwz⟩ := hψ.bijOn.surjOn hz
      refine ⟨(w, 0), ⟨hw, rfl⟩, ?_⟩
      have hkw := hkℓ (show (w, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) (1 / 2) from ⟨hw, by norm_num⟩)
      have hval : k (w, 0) = g (ψ w, t) := by simpa [ℓ, Prod.map] using hkw
      exact hval.trans (by simpa only [hwz] using hzy)
  · intro z hz
    have hkz := hkr (show (z, (1 : ℝ)) ∈ B ×ˢ Icc (1 / 2 : ℝ) 1 from ⟨hz, by norm_num⟩)
    have hval : r (z, 1) = ρ (γ z, 0) := by norm_num [r, Prod.map]
    exact hkz.trans (hval.trans (hzero (γ z) (hγ.bijOn.mapsTo hz)))

/-- A generic, marked, actual annulus between two disjoint essential
circles of a finite orientable surface with Euler characteristic zero. -/
theorem exists_marked_annulus_of_disjoint_essential_circles
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifold 2 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K = 0)
    {J L : Set E} (hJ : IsPLSphere 1 J) (hL : IsPLSphere 1 L)
    (hJK : J ⊆ K.space) (hLK : L ⊆ K.space) (hJL : Disjoint J L)
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = J)
    (hLess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = L)
    {γ : (Fin 3 → ℝ) → E} (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J) :
    ∃ (A : Set E) (k : (Fin 3 → ℝ) × ℝ → E),
      IsPLHomeomorphOn k (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A ∧
      A ⊆ K.space ∧
      k '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = L ∧
      ∀ z ∈ stdSimplexBoundary 2, k (z, 1) = γ z := by
  have hnonsep : IsPreconnected (K.space \ J) := by
    by_contra hsep
    obtain ⟨D, r, hr, hDK, hJr⟩ :=
      hK.exists_isPLHomeomorphOn_disk_of_not_isPreconnected_sdiff K hconn hor
        (by rw [hχ]) hJ hJK hsep
    exact hJess ⟨D, r, hr, hDK, hJr.symm⟩
  have hU : Lᶜ ∈ 𝓝ˢ[K.space] J := by
    apply mem_nhdsSetWithin.mpr
    exact ⟨Lᶜ, hL.isPolyhedron.isClosed.isOpen_compl,
      fun x hx => fun hxL => disjoint_left.mp hJL hx hxL, inter_subset_left⟩
  obtain ⟨R, hRfin, hR, hRo, hRc, hRχ, W, ρ, hW, hWK, hWU, hWnhds, hρ, hzero,
    hRspace, hRK, hRbd, hmeet, hcover, hC₀, hC₁, hCdis⟩ :=
    hK.exists_connected_annulus_complement K hor hJ hJK hnonsep hU
  letI : Finite R.faces := hRfin.to_subtype
  have hpair : ρ '' (J ×ˢ {(-1 : ℝ), 1}) =
      ρ '' (J ×ˢ {(-1 : ℝ)}) ∪ ρ '' (J ×ˢ {(1 : ℝ)}) := by
    rw [← image_union]
    congr 1
    ext p
    simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
    tauto
  rw [hpair] at hRbd hmeet
  obtain ⟨h, hh, hh0, hh1⟩ :=
    hR.exists_isPLHomeomorphOn_annulus_of_eulerChar_eq_zero R hRc (hRχ.trans hχ)
      hC₀ hC₁ hCdis hRbd
  have hLW : Disjoint L W := disjoint_left.mpr (fun x hxL hxW => hWU hxW hxL)
  have hLR : L ⊆ R.space := by
    intro x hxL
    exact (hcover.symm.subset (hLK hxL)).resolve_left (fun hxW => disjoint_left.mp hLW hxL hxW)
  have hLinside : L ⊆ R.space \ (h '' (stdSimplexBoundary 2 ×ˢ {0}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {1})) := by
    intro x hxL
    refine ⟨hLR hxL, ?_⟩
    rw [hh0, hh1]
    intro hxends
    exact disjoint_left.mp hLW hxL (hmeet.symm.subset hxends).1
  have hLessR : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ R.space ∧
        r '' stdSimplexBoundary 2 = L := by
    rintro ⟨D, r, hr, hDR, hrL⟩
    exact hLess ⟨D, r, hr, fun x hx => (hRK (hDR hx)).1, hrL⟩
  obtain ⟨g, s, hg, hg0, hg1, hgL⟩ := AnnulusEssentialLevels.exists_essential_levels
    hh (Set.finite_singleton L)
    (by intro c hc; simpa only [mem_singleton_iff.mp hc] using hL)
    (by intro c hc; simpa only [mem_singleton_iff.mp hc] using hLinside)
    (by intro c hc; simpa only [mem_singleton_iff.mp hc] using hLessR)
    (by intro c hc d hd hcd; have hc' := mem_singleton_iff.mp hc; have hd' := mem_singleton_iff.mp hd
        exact (hcd (hc'.trans hd'.symm)).elim)
  have ht := (hgL L (mem_singleton L)).1
  have hlevel := (hgL L (mem_singleton L)).2
  obtain ⟨A, k, hk, hAsub, hk0, hk1⟩ := exists_marked_annulus_of_collar_and_level hJ hγ hρ hzero hg
    (hg0.trans hh0) (hg1.trans hh1) hmeet ht hlevel
  refine ⟨A, k, hk, ?_, hk0, hk1⟩
  intro x hx
  exact hcover.subset (hAsub hx)

end RauzyN4.ChiZeroCircleAnnulus
