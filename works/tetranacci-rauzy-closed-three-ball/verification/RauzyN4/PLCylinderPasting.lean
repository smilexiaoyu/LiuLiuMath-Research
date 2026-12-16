import RauzyN4.PLCollaredCylinder

/-!
Finite PL pasting of the two literal collar strips with a central PL
cylinder.  Positive parameter values in the first strip and reversed
positive values in the last strip remain in the same carrier interior.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLCylinderPasting

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem exists_glue
    {P Q : Set E} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    {f g : E → F} (hf : IsPiecewiseAffineOn f P) (hg : IsPiecewiseAffineOn g Q)
    (heq : EqOn f g (P ∩ Q)) :
    ∃ h : E → F, IsPiecewiseAffineOn h (P ∪ Q) ∧ EqOn h f P ∧ EqOn h g Q := by
  refine ⟨P.piecewise f g, hf.piecewise_of_isClosed hg hP.isClosed hQ.isClosed heq,
    P.piecewise_eqOn f g, ?_⟩
  intro x hx
  by_cases hxP : x ∈ P
  · exact (piecewise_eq_of_mem P f g hxP).trans (heq ⟨hxP, hx⟩)
  · exact piecewise_eq_of_notMem P f g hxP

/-- The two collars and central PL map paste over a literal interval
of length three.  The complete outer strips, not just their ends, are
preserved exactly. -/
theorem exists_three_piece_cylinder
    [FiniteDimensional ℝ F]
    {S : Set E} (hS : IsPolyhedron S) {K B : Set F}
    (ρ : F × ℝ → F)
    (hρ : IsPiecewiseAffineOn ρ (B ×ˢ Icc (0 : ℝ) 1))
    (hρK : MapsTo ρ (B ×ˢ Icc (0 : ℝ) 1) K)
    (hρpos : MapsTo ρ (B ×ˢ Ioc (0 : ℝ) 1) (interior K))
    (a b : E → F) (ha : IsPiecewiseAffineOn a S) (hb : IsPiecewiseAffineOn b S)
    (haB : MapsTo a S B) (hbB : MapsTo b S B)
    (M : E × ℝ → F) (hM : IsPiecewiseAffineOn M (S ×ˢ Icc (0 : ℝ) 1))
    (hMmap : MapsTo M (S ×ˢ Icc (0 : ℝ) 1) (interior K))
    (hM0 : ∀ x ∈ S, M (x, 0) = ρ (a x, 1))
    (hM1 : ∀ x ∈ S, M (x, 1) = ρ (b x, 1)) :
    ∃ H : E × ℝ → F,
      IsPiecewiseAffineOn H (S ×ˢ Icc (0 : ℝ) 3) ∧
      MapsTo H (S ×ˢ Icc (0 : ℝ) 3) K ∧
      MapsTo H (S ×ˢ Ioo (0 : ℝ) 3) (interior K) ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, H (x, t) = ρ (a x, t)) ∧
      (∀ x ∈ S, ∀ t ∈ Icc (2 : ℝ) 3, H (x, t) = ρ (b x, 3 - t)) := by
  let P0 : Set (E × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  let P1 : Set (E × ℝ) := S ×ˢ Icc (1 : ℝ) 2
  let P2 : Set (E × ℝ) := S ×ˢ Icc (2 : ℝ) 3
  have hP0 : IsPolyhedron P0 := hS.prod isHPolytope_Icc.isPolyhedron
  have hP1 : IsPolyhedron P1 := hS.prod isHPolytope_Icc.isPolyhedron
  have hP2 : IsPolyhedron P2 := hS.prod isHPolytope_Icc.isPolyhedron
  have hid : IsPiecewiseAffineOn (id : E → E) S :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  have hidR : IsPiecewiseAffineOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
    isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ ℝ) isHPolytope_Icc
  have hminus : IsPiecewiseAffineOn (fun t : ℝ => t - 1) (Icc (1 : ℝ) 2) :=
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ 1) isHPolytope_Icc).congr
      (fun _ _ => by simp)
  have hreverse : IsPiecewiseAffineOn (fun t : ℝ => 3 - t) (Icc (2 : ℝ) 3) :=
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ 3 - AffineMap.id ℝ ℝ) isHPolytope_Icc).congr
      (fun _ _ => by simp)
  let f0 : E × ℝ → F := ρ ∘ Prod.map a id
  let f1 : E × ℝ → F := M ∘ Prod.map id (fun t => t - 1)
  let f2 : E × ℝ → F := ρ ∘ Prod.map b (fun t => 3 - t)
  have hf0 : IsPiecewiseAffineOn f0 P0 :=
    PLCollaredCylinder.piecewiseAffine_comp_mapsTo (ha.prodMap hidR) hρ
      (fun z hz => ⟨haB hz.1, hz.2⟩)
  have hmiddle : MapsTo (Prod.map (id : E → E) (fun t : ℝ => t - 1))
      P1 (S ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz
    exact ⟨hz.1, by constructor <;> dsimp <;> linarith [hz.2.1, hz.2.2]⟩
  have hf1 : IsPiecewiseAffineOn f1 P1 :=
    PLCollaredCylinder.piecewiseAffine_comp_mapsTo (hid.prodMap hminus) hM hmiddle
  have hlast : MapsTo (Prod.map b (fun t : ℝ => 3 - t))
      P2 (B ×ˢ Icc (0 : ℝ) 1) := by
    intro z hz
    exact ⟨hbB hz.1, by constructor <;> dsimp <;> linarith [hz.2.1, hz.2.2]⟩
  have hf2 : IsPiecewiseAffineOn f2 P2 :=
    PLCollaredCylinder.piecewiseAffine_comp_mapsTo (hb.prodMap hreverse) hρ hlast
  have h12 : EqOn f1 f2 (P1 ∩ P2) := by
    intro z hz
    have ht : z.2 = 2 := le_antisymm hz.1.2.2 hz.2.2.1
    change M (z.1, z.2 - 1) = ρ (b z.1, 3 - z.2)
    rw [ht]
    norm_num
    exact hM1 z.1 hz.1.1
  obtain ⟨G, hG, hG1, hG2⟩ := exists_glue hP1 hP2 hf1 hf2 h12
  have h0G : EqOn f0 G (P0 ∩ (P1 ∪ P2)) := by
    intro z hz
    rcases hz.2 with hz1 | hz2
    · have ht : z.2 = 1 := le_antisymm hz.1.2.2 hz1.2.1
      rw [hG1 hz1]
      change ρ (a z.1, z.2) = M (z.1, z.2 - 1)
      rw [ht, sub_self]
      exact (hM0 z.1 hz.1.1).symm
    · exfalso
      linarith [hz.1.2.2, hz2.2.1]
  obtain ⟨H, hH, hH0, hHG⟩ := exists_glue hP0 (hP1.union hP2) hf0 hG h0G
  have hH1 : EqOn H f1 P1 := fun z hz => (hHG (Or.inl hz)).trans (hG1 hz)
  have hH2 : EqOn H f2 P2 := fun z hz => (hHG (Or.inr hz)).trans (hG2 hz)
  have hcover : P0 ∪ (P1 ∪ P2) = S ×ˢ Icc (0 : ℝ) 3 := by
    ext z
    constructor
    · rintro (hz | hz | hz)
      · exact ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], by linarith [hz.2.2]⟩
      · exact ⟨hz.1, by linarith [hz.2.1], hz.2.2⟩
    · intro hz
      by_cases hle1 : z.2 ≤ 1
      · exact Or.inl ⟨hz.1, hz.2.1, hle1⟩
      by_cases hle2 : z.2 ≤ 2
      · exact Or.inr (Or.inl ⟨hz.1, le_of_lt (lt_of_not_ge hle1), hle2⟩)
      · exact Or.inr (Or.inr ⟨hz.1, le_of_lt (lt_of_not_ge hle2), hz.2.2⟩)
  refine ⟨H, hcover ▸ hH, ?_, ?_, ?_, ?_⟩
  · intro z hz
    rcases hcover.symm.subset hz with hz0 | hz1 | hz2
    · rw [hH0 hz0]
      exact hρK ⟨haB hz0.1, hz0.2⟩
    · rw [hH1 hz1]
      exact interior_subset (hMmap (hmiddle hz1))
    · rw [hH2 hz2]
      exact hρK (hlast hz2)
  · intro z hz
    have hzclosed : z ∈ S ×ˢ Icc (0 : ℝ) 3 :=
      ⟨hz.1, le_of_lt hz.2.1, le_of_lt hz.2.2⟩
    rcases hcover.symm.subset hzclosed with hz0 | hz1 | hz2
    · rw [hH0 hz0]
      exact hρpos ⟨haB hz0.1, hz.2.1, hz0.2.2⟩
    · rw [hH1 hz1]
      exact hMmap (hmiddle hz1)
    · rw [hH2 hz2]
      apply hρpos
      exact ⟨hbB hz2.1, by dsimp; linarith [hz.2.2], by dsimp; linarith [hz2.2.1]⟩
  · intro x hx t ht
    exact hH0 ⟨hx, ht⟩
  · intro x hx t ht
    exact hH2 ⟨hx, ht⟩

/-- Normalize the pasted cylinder to [0,1].  The entire early and late
thirds remain the literal given PL collar maps. -/
theorem exists_unit_collared_cylinder
    [FiniteDimensional ℝ F]
    {S : Set E} (hS : IsPolyhedron S) {K B : Set F}
    (ρ : F × ℝ → F)
    (hρ : IsPiecewiseAffineOn ρ (B ×ˢ Icc (0 : ℝ) 1))
    (hρK : MapsTo ρ (B ×ˢ Icc (0 : ℝ) 1) K)
    (hρ0 : ∀ x ∈ B, ρ (x, 0) = x)
    (hρpos : MapsTo ρ (B ×ˢ Ioc (0 : ℝ) 1) (interior K))
    (a b : E → F) (ha : IsPiecewiseAffineOn a S) (hb : IsPiecewiseAffineOn b S)
    (haB : MapsTo a S B) (hbB : MapsTo b S B)
    (M : E × ℝ → F) (hM : IsPiecewiseAffineOn M (S ×ˢ Icc (0 : ℝ) 1))
    (hMmap : MapsTo M (S ×ˢ Icc (0 : ℝ) 1) (interior K))
    (hM0 : ∀ x ∈ S, M (x, 0) = ρ (a x, 1))
    (hM1 : ∀ x ∈ S, M (x, 1) = ρ (b x, 1)) :
    ∃ H : E × ℝ → F,
      IsPiecewiseAffineOn H (S ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo H (S ×ˢ Icc (0 : ℝ) 1) K ∧
      MapsTo H (S ×ˢ Ioo (0 : ℝ) 1) (interior K) ∧
      (∀ x ∈ S, H (x, 0) = a x) ∧
      (∀ x ∈ S, H (x, 1) = b x) ∧
      (∀ x ∈ S, ∀ t ∈ Icc (0 : ℝ) (1 / 3), H (x, t) = ρ (a x, 3 * t)) ∧
      (∀ x ∈ S, ∀ t ∈ Icc (2 / 3 : ℝ) 1, H (x, t) = ρ (b x, 3 - 3 * t)) := by
  obtain ⟨G, hG, hGK, hGint, hGearly, hGlate⟩ :=
    exists_three_piece_cylinder hS ρ hρ hρK hρpos a b ha hb haB hbB M hM hMmap hM0 hM1
  have hid : IsPiecewiseAffineOn (id : E → E) S :=
    (isPiecewiseAffineOn_id isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  have hscale : IsPiecewiseAffineOn (fun t : ℝ => 3 * t) (Icc (0 : ℝ) 1) :=
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((3 : ℝ) • AffineMap.id ℝ ℝ) isHPolytope_Icc).congr
      (fun _ _ => by simp [smul_eq_mul])
  let σ : E × ℝ → E × ℝ := Prod.map id (fun t => 3 * t)
  have hσ : MapsTo σ (S ×ˢ Icc (0 : ℝ) 1) (S ×ˢ Icc (0 : ℝ) 3) := by
    intro z hz
    exact ⟨hz.1, by constructor <;> dsimp [σ] <;> linarith [hz.2.1, hz.2.2]⟩
  refine ⟨G ∘ σ,
    PLCollaredCylinder.piecewiseAffine_comp_mapsTo (hid.prodMap hscale) hG hσ,
    hGK.comp hσ, ?_, ?_, ?_, ?_, ?_⟩
  · intro z hz
    apply hGint
    exact ⟨hz.1, by constructor <;> dsimp [σ] <;> linarith [hz.2.1, hz.2.2]⟩
  · intro x hx
    change G (x, 3 * 0) = a x
    rw [mul_zero, hGearly x hx 0 (by norm_num), hρ0 (a x) (haB hx)]
  · intro x hx
    change G (x, 3 * 1) = b x
    rw [mul_one, hGlate x hx 3 (by norm_num), sub_self, hρ0 (b x) (hbB hx)]
  · intro x hx t ht
    exact hGearly x hx (3 * t) (by constructor <;> linarith [ht.1, ht.2])
  · intro x hx t ht
    exact hGlate x hx (3 * t) (by constructor <;> linarith [ht.1, ht.2])

end RauzyN4.PLCylinderPasting
