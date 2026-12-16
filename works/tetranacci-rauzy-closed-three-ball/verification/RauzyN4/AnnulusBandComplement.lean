import RauzyN4.PinnedLoopCompatible

/-!
The two literal outer bands left after removing a middle annulus.
The statements retain the actual ambient subsets and construct both
standard PL annulus parametrizations.  In particular they identify
the closure of the complement, rather than merely its homeomorphism
type.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandComplement

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem closure_image_open_band
    {R : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder R)
    {c d : ℝ} (hc : 0 ≤ c) (hcd : c < d) (hd : d ≤ 1) :
    closure (g '' (Circle ×ˢ Ioo c d)) = g '' (Circle ×ˢ Icc c d) := by
  have hsub : Circle ×ˢ Icc c d ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, hc.trans ht.1, ht.2.trans hd⟩
  have hclosed : IsClosed (g '' (Circle ×ˢ Icc c d)) :=
    ((circle_isPLSphere.isPolyhedron.isCompact.prod isCompact_Icc).image_of_continuousOn
      (hg.isPiecewiseAffineOn.continuousOn.mono hsub)).isClosed
  have hcl : closure (Circle ×ˢ Ioo c d) = Circle ×ˢ Icc c d := by
    rw [closure_prod_eq, circle_isPLSphere.isPolyhedron.isClosed.closure_eq, closure_Ioo hcd.ne]
  apply Subset.antisymm
  · exact closure_minimal (image_mono (prod_mono subset_rfl Ioo_subset_Icc_self)) hclosed
  · have hc' : ContinuousOn g (closure (Circle ×ˢ Ioo c d)) := by
      rw [hcl]
      exact hg.isPiecewiseAffineOn.continuousOn.mono hsub
    have h := hc'.image_closure
    rwa [hcl] at h

/-- The interior of the annulus complementary to `Q` is precisely
its points away from `Q`.  This also supplies the actual clean
three-band transverse path used by the meridian construction. -/
theorem interior_levels_disjoint_first_annulus
    {B Q R : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder R)
    (hmeet : Q ∩ R = g '' (Circle ×ˢ {(0 : ℝ)}) ∪ g '' (Circle ×ˢ {(1 : ℝ)}))
    (hcover : Q ∪ R = B) :
    g '' (Circle ×ˢ Ioo (0 : ℝ) 1) = B \ Q := by
  apply Subset.antisymm
  · rintro x ⟨p, hp, rfl⟩
    have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.1.le, hp.2.2.le⟩
    refine ⟨hcover.subset (Or.inr (hg.bijOn.mapsTo hpC)), ?_⟩
    intro hpQ
    rcases hmeet.subset ⟨hpQ, hg.bijOn.mapsTo hpC⟩ with ⟨q, hq, hqp⟩ | ⟨q, hq, hqp⟩
    · have hqC : q ∈ Cylinder := ⟨hq.1, hq.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn hpC hqC hqp.symm)
      exact hp.2.1.ne' (heq.trans hq.2)
    · have hqC : q ∈ Cylinder := ⟨hq.1, hq.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn hpC hqC hqp.symm)
      exact hp.2.2.ne (heq.trans hq.2)
  · rintro x ⟨hxB, hxQ⟩
    have hxR := (hcover.symm.subset hxB).resolve_left hxQ
    obtain ⟨p, hp, rfl⟩ := hg.bijOn.surjOn hxR
    have hp0 : p.2 ≠ 0 := by
      intro h0
      exact hxQ (hmeet.symm.subset (Or.inl ⟨p, ⟨hp.1, h0⟩, rfl⟩)).1
    have hp1 : p.2 ≠ 1 := by
      intro h1
      exact hxQ (hmeet.symm.subset (Or.inr ⟨p, ⟨hp.1, h1⟩, rfl⟩)).1
    exact ⟨p, ⟨hp.1, lt_of_le_of_ne hp.2.1 hp0.symm,
      lt_of_le_of_ne hp.2.2 hp1⟩, rfl⟩

/-- Every chosen circle-coordinate gives an actual PL crossing arc
of the complementary annulus.  Its whole preimage of the first
annulus consists exactly of its two endpoints. -/
theorem actual_crossing_arc
    {Q R : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder R)
    (hmeet : Q ∩ R = g '' (Circle ×ˢ {(0 : ℝ)}) ∪ g '' (Circle ×ˢ {(1 : ℝ)}))
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) :
    IsPLHomeomorphOn (fun t : ℝ => g (z, t)) (Icc (0 : ℝ) 1)
      ((fun t : ℝ => g (z, t)) '' Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, g (z, t) ∈ Q ↔ t = 0 ∨ t = 1) := by
  have hqpa : IsPiecewiseAffineOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((AffineMap.const ℝ ℝ z).prod (AffineMap.id ℝ ℝ)) isHPolytope_Icc
  have hq : IsPLHomeomorphOn (fun t : ℝ => (z, t)) (Icc (0 : ℝ) 1)
      ({z} ×ˢ Icc (0 : ℝ) 1) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isHPolytope_Icc.isPolyhedron hqpa
    constructor
    · intro t ht
      exact ⟨rfl, ht⟩
    constructor
    · intro t _ u _ heq
      exact congrArg Prod.snd heq
    · rintro ⟨w, t⟩ ⟨rfl, ht⟩
      exact ⟨t, ht, rfl⟩
  have hsub : {z} ×ˢ Icc (0 : ℝ) 1 ⊆ Cylinder :=
    prod_mono (singleton_subset_iff.mpr hz) subset_rfl
  have hβ := hq.trans (hg.restrict
    ((isHPolytope_singleton z).isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub)
  have himage : g '' ({z} ×ˢ Icc (0 : ℝ) 1) =
      (fun t : ℝ => g (z, t)) '' Icc (0 : ℝ) 1 := by
    apply Subset.antisymm
    · rintro x ⟨⟨w, t⟩, ⟨rfl, ht⟩, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro x ⟨t, ht, rfl⟩
      exact ⟨(z, t), ⟨rfl, ht⟩, rfl⟩
  refine ⟨?_, ?_⟩
  · rwa [himage] at hβ
  · intro t ht
    constructor
    · intro hxQ
      have hxR := hg.bijOn.mapsTo (show (z, t) ∈ Cylinder from ⟨hz, ht⟩)
      rcases hmeet.subset ⟨hxQ, hxR⟩ with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
      · have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
        exact Or.inl ((congrArg Prod.snd (hg.bijOn.injOn (show (z, t) ∈ Cylinder from ⟨hz, ht⟩) hpC hpx.symm)).trans hp.2)
      · have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
        exact Or.inr ((congrArg Prod.snd (hg.bijOn.injOn (show (z, t) ∈ Cylinder from ⟨hz, ht⟩) hpC hpx.symm)).trans hp.2)
    · rintro (rfl | rfl)
      · exact (hmeet.symm.subset (Or.inl ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩)).1
      · exact (hmeet.symm.subset (Or.inr ⟨(z, 1), ⟨hz, rfl⟩, rfl⟩)).1

/-- Identify both actual seam pieces and manufacture their PL annulus
maps.  Each seam has one end in `Q` and one in the removed middle
band `A`; all four intersections are literal ambient equalities. -/
theorem exists_two_actual_outer_annuli
    {B Q A R : Set E} {g : (Fin 3 → ℝ) × ℝ → E}
    (hg : IsPLHomeomorphOn g Cylinder R)
    (hmeet : Q ∩ R = g '' (Circle ×ˢ {(0 : ℝ)}) ∪ g '' (Circle ×ˢ {(1 : ℝ)}))
    (hcover : Q ∪ R = B)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hA : A = g '' (Circle ×ˢ Icc a b)) :
    ∃ k₀ k₁ : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k₀ Cylinder (g '' (Circle ×ˢ Icc (0 : ℝ) a)) ∧
      IsPLHomeomorphOn k₁ Cylinder (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∧
      closure (B \ (Q ∪ A)) =
        g '' (Circle ×ˢ Icc (0 : ℝ) a) ∪ g '' (Circle ×ˢ Icc b (1 : ℝ)) ∧
      Disjoint (g '' (Circle ×ˢ Icc (0 : ℝ) a)) (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∧
      (g '' (Circle ×ˢ Icc (0 : ℝ) a)) ∩ Q = g '' (Circle ×ˢ {(0 : ℝ)}) ∧
      (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∩ Q = g '' (Circle ×ˢ {(1 : ℝ)}) ∧
      (g '' (Circle ×ˢ Icc (0 : ℝ) a)) ∩ A = g '' (Circle ×ˢ {a}) ∧
      (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∩ A = g '' (Circle ×ˢ {b}) ∧
      (∀ z ∈ Circle, k₀ (z, 0) = g (z, 0) ∧ k₀ (z, 1) = g (z, a)) ∧
      (∀ z ∈ Circle, k₁ (z, 0) = g (z, b) ∧ k₁ (z, 1) = g (z, 1)) := by
  have ha1 : a < 1 := hab.trans hb
  have hb0 : 0 < b := ha.trans hab
  have hsub₀ : Circle ×ˢ Icc (0 : ℝ) a ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, ht.1, ht.2.trans ha1.le⟩
  have hsub₁ : Circle ×ˢ Icc b (1 : ℝ) ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, hb0.le.trans ht.1, ht.2⟩
  have hsubA : Circle ×ˢ Icc a b ⊆ Cylinder := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    exact ⟨hz, ha.le.trans ht.1, ht.2.trans hb.le⟩
  have hq0 : g '' (Circle ×ˢ {(0 : ℝ)}) ⊆ Q :=
    fun _ hx => (hmeet.symm.subset (Or.inl hx)).1
  have hq1 : g '' (Circle ×ˢ {(1 : ℝ)}) ⊆ Q :=
    fun _ hx => (hmeet.symm.subset (Or.inr hx)).1
  have hdiff : B \ (Q ∪ A) =
      g '' (Circle ×ˢ Ioo (0 : ℝ) a) ∪ g '' (Circle ×ˢ Ioo b (1 : ℝ)) := by
    have hinter := interior_levels_disjoint_first_annulus hg hmeet hcover
    apply Subset.antisymm
    · rintro x ⟨hxB, hxQA⟩
      obtain ⟨p, hp, rfl⟩ := hinter.symm.subset ⟨hxB, fun hx => hxQA (Or.inl hx)⟩
      by_cases hpa : p.2 < a
      · exact Or.inl ⟨p, ⟨hp.1, hp.2.1, hpa⟩, rfl⟩
      · have hbp : b < p.2 := by
          by_contra hpb
          exact hxQA (Or.inr (hA.symm.subset
            ⟨p, ⟨hp.1, le_of_not_gt hpa, le_of_not_gt hpb⟩, rfl⟩))
        exact Or.inr ⟨p, ⟨hp.1, hbp, hp.2.2⟩, rfl⟩
    · rintro x (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
      · have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.1.le, (hp.2.2.trans ha1).le⟩
        have hx := hinter.subset ⟨p, ⟨hp.1, hp.2.1, hp.2.2.trans ha1⟩, rfl⟩
        refine ⟨hx.1, ?_⟩
        rintro (hq | hA')
        · exact hx.2 hq
        · obtain ⟨q, hq, hqp⟩ := hA.subset hA'
          have heq := congrArg Prod.snd (hg.bijOn.injOn hpC (hsubA hq) hqp.symm)
          linarith [hq.2.1, hp.2.2]
      · have hpC : p ∈ Cylinder := ⟨hp.1, (hb0.trans hp.2.1).le, hp.2.2.le⟩
        have hx := hinter.subset ⟨p, ⟨hp.1, hb0.trans hp.2.1, hp.2.2⟩, rfl⟩
        refine ⟨hx.1, ?_⟩
        rintro (hq | hA')
        · exact hx.2 hq
        · obtain ⟨q, hq, hqp⟩ := hA.subset hA'
          have heq := congrArg Prod.snd (hg.bijOn.injOn hpC (hsubA hq) hqp.symm)
          linarith [hq.2.2, hp.2.1]
  have hclosure : closure (B \ (Q ∪ A)) =
      g '' (Circle ×ˢ Icc (0 : ℝ) a) ∪ g '' (Circle ×ˢ Icc b (1 : ℝ)) := by
    rw [hdiff, closure_union,
      closure_image_open_band hg le_rfl ha ha1.le,
      closure_image_open_band hg hb0.le hb le_rfl]
  have hdis : Disjoint (g '' (Circle ×ˢ Icc (0 : ℝ) a))
      (g '' (Circle ×ˢ Icc b (1 : ℝ))) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have heq := congrArg Prod.snd (hg.bijOn.injOn (hsub₀ hp) (hsub₁ hq) hqp.symm)
    linarith [hp.2.2, hq.2.1]
  have hmeet₀ : (g '' (Circle ×ˢ Icc (0 : ℝ) a)) ∩ Q =
      g '' (Circle ×ˢ {(0 : ℝ)}) := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, hxQ⟩
      rcases hmeet.subset ⟨hxQ, hg.bijOn.mapsTo (hsub₀ hp)⟩ with h0 | ⟨q, hq, hqp⟩
      · exact h0
      · have hqC : q ∈ Cylinder := ⟨hq.1, hq.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
        have heq := congrArg Prod.snd (hg.bijOn.injOn (hsub₀ hp) hqC hqp.symm)
        exfalso
        have hq1 : q.2 = 1 := hq.2
        linarith [hp.2.2]
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, ha.le⟩⟩, rfl⟩,
        hq0 ⟨p, hp, rfl⟩⟩
  have hmeet₁ : (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∩ Q =
      g '' (Circle ×ˢ {(1 : ℝ)}) := by
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, hxQ⟩
      rcases hmeet.subset ⟨hxQ, hg.bijOn.mapsTo (hsub₁ hp)⟩ with ⟨q, hq, hqp⟩ | h1
      · have hqC : q ∈ Cylinder := ⟨hq.1, hq.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
        have heq := congrArg Prod.snd (hg.bijOn.injOn (hsub₁ hp) hqC hqp.symm)
        exfalso
        have hq0 : q.2 = 0 := hq.2
        linarith [hp.2.1]
      · exact h1
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp.1, hp.2.symm ▸ ⟨hb.le, le_rfl⟩⟩, rfl⟩,
        hq1 ⟨p, hp, rfl⟩⟩
  have hmeetA₀ : (g '' (Circle ×ˢ Icc (0 : ℝ) a)) ∩ A = g '' (Circle ×ˢ {a}) := by
    rw [hA]
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn (hsub₀ hp) (hsubA hq) hqp.symm)
      have hpa : p.2 = a := by linarith [hp.2.2, hq.2.1]
      exact ⟨p, ⟨hp.1, hpa⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp.1, hp.2.symm ▸ ⟨ha.le, le_rfl⟩⟩, rfl⟩,
        ⟨p, ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, hab.le⟩⟩, rfl⟩⟩
  have hmeetA₁ : (g '' (Circle ×ˢ Icc b (1 : ℝ))) ∩ A = g '' (Circle ×ˢ {b}) := by
    rw [hA]
    apply Subset.antisymm
    · rintro x ⟨⟨p, hp, rfl⟩, ⟨q, hq, hqp⟩⟩
      have heq := congrArg Prod.snd (hg.bijOn.injOn (hsub₁ hp) (hsubA hq) hqp.symm)
      have hpb : p.2 = b := by linarith [hp.2.1, hq.2.2]
      exact ⟨p, ⟨hp.1, hpb⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      exact ⟨⟨p, ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, hb.le⟩⟩, rfl⟩,
        ⟨p, ⟨hp.1, hp.2.symm ▸ ⟨hab.le, le_rfl⟩⟩, rfl⟩⟩
  let k₀ := g ∘ Prod.map id (fun t : ℝ => a * t)
  let k₁ := g ∘ Prod.map id (fun t : ℝ => (1 - b) * t + b)
  have htime₀ : IsPLHomeomorphOn (fun t : ℝ => a * t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) a) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc
      (m := a) (c := 0) (a := 0) (b := 1) (a' := 0) (b' := a)
      ha (by ring) (by ring)
  have htime₁ : IsPLHomeomorphOn (fun t : ℝ => (1 - b) * t + b)
      (Icc (0 : ℝ) 1) (Icc b (1 : ℝ)) :=
    isPLHomeomorphOn_mul_add_Icc (m := 1 - b) (c := b)
      (a := 0) (b := 1) (a' := b) (b' := 1) (sub_pos.mpr hb) (by ring) (by ring)
  have hk₀ : IsPLHomeomorphOn k₀ Cylinder (g '' (Circle ×ˢ Icc (0 : ℝ) a)) :=
    (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_id.prodMap htime₀).trans
      (hg.restrict (circle_isPLSphere.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub₀)
  have hk₁ : IsPLHomeomorphOn k₁ Cylinder (g '' (Circle ×ˢ Icc b (1 : ℝ))) :=
    (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_id.prodMap htime₁).trans
      (hg.restrict (circle_isPLSphere.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsub₁)
  refine ⟨k₀, k₁, hk₀, hk₁, hclosure, hdis, hmeet₀, hmeet₁, hmeetA₀, hmeetA₁, ?_, ?_⟩
  · intro z _
    constructor
    · change g (z, a * 0) = g (z, 0)
      rw [mul_zero]
    · change g (z, a * 1) = g (z, a)
      rw [mul_one]
  · intro z _
    constructor
    · change g (z, (1 - b) * 0 + b) = g (z, b)
      rw [mul_zero, zero_add]
    · change g (z, (1 - b) * 1 + b) = g (z, 1)
      rw [mul_one, sub_add_cancel]

end RauzyN4.AnnulusBandComplement
