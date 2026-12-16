import RauzyN4.PolyhedralPathApproximation

/-!
A path across an actual PL annulus can be replaced, relative to its
endpoints, by a simple PL crossing in the same path homotopy class.
The height coordinate is exactly the interval parameter.  Arbitrary
winding in the circle coordinate is retained rather than discarded.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCrossingPath

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The source statement works over every compact polyhedral base.
Simplicity follows from the exact, strictly increasing height. -/
theorem exists_graph_crossing
    {S : Set E} (hS : IsPolyhedron S)
    {x y : ↥(S ×ˢ Icc (0 : ℝ) 1)}
    (hx : x.val.2 = 0) (hy : y.val.2 = 1) (p : Path x y) :
    ∃ q : Path x y,
      IsPLHomeomorphOn (fun t : ℝ => (q.extend t).val) (Icc (0 : ℝ) 1)
        ((fun t : ℝ => (q.extend t).val) '' Icc (0 : ℝ) 1) ∧
      p.Homotopic q ∧ ∀ t : unitInterval, (q t).val.2 = t := by
  let π : C(↥(S ×ˢ Icc (0 : ℝ) 1), S) :=
    ⟨fun z => ⟨z.val.1, z.property.1⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨pLin, hpLinpl, hpLinhom⟩ :=
    PolyhedralPathApproximation.exists_piecewiseAffine_path_homotopic hS
      (p.map π.continuous)
  let q : Path x y :=
    { toFun := fun t => ⟨((pLin t : E), (t : ℝ)), ⟨(pLin t).property, t.property⟩⟩
      continuous_toFun :=
        ((continuous_subtype_val.comp pLin.continuous).prodMk
          continuous_subtype_val).subtype_mk _
      source' := by
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val pLin.source) hx.symm
      target' := by
        apply Subtype.ext
        exact Prod.ext (congrArg Subtype.val pLin.target) hy.symm }
  have hqheight (t : unitInterval) : (q t).val.2 = t := rfl
  have hqext (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (q.extend t).val = ((pLin.extend t : E), t) := by
    rw [q.extend_extends' ⟨t, ht⟩, pLin.extend_extends' ⟨t, ht⟩]
    rfl
  have hqpl : IsPiecewiseAffineOn (fun t : ℝ => (q.extend t).val)
      (Icc (0 : ℝ) 1) := by
    have hid : IsPiecewiseAffineOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) :=
      isPiecewiseAffineOn_of_affine_of_isHPolytope (AffineMap.id ℝ ℝ) isHPolytope_Icc
    exact (hpLinpl.prod_mk hid).congr (fun t ht => hqext t ht)
  have hqinj : InjOn (fun t : ℝ => (q.extend t).val) (Icc (0 : ℝ) 1) := by
    intro t ht s hs hts
    change (q.extend t).val = (q.extend s).val at hts
    have he := congrArg Prod.snd hts
    rw [hqext t ht, hqext s hs] at he
    exact he
  have hqhomeo := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc : IsHPolytope (Icc (0 : ℝ) 1)).isPolyhedron
    hqpl hqinj.bijOn_image
  obtain ⟨H⟩ := hpLinhom
  have hpq : p.Homotopic q := by
    refine ⟨{
      toFun := fun z => ⟨((H z : E),
        (1 - (z.1 : ℝ)) * (p z.2).val.2 + (z.1 : ℝ) * (z.2 : ℝ)), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · refine ⟨(H z).property, ?_⟩
      have hu := z.1.property
      have ht := z.2.property
      have hp := (p z.2).property.2
      change (1 - (z.1 : ℝ)) * (p z.2).val.2 + (z.1 : ℝ) * (z.2 : ℝ) ∈
        Icc (0 : ℝ) 1
      constructor
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu.2) hp.1)
          (mul_nonneg hu.1 ht.1)
      · calc
          (1 - (z.1 : ℝ)) * (p z.2).val.2 + (z.1 : ℝ) * (z.2 : ℝ) ≤
              (1 - (z.1 : ℝ)) * 1 + (z.1 : ℝ) * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hp.2 (sub_nonneg.mpr hu.2))
              (mul_le_mul_of_nonneg_left ht.2 hu.1)
          _ = 1 := by ring
    · apply Continuous.subtype_mk
      exact (continuous_subtype_val.comp H.continuous).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp (continuous_subtype_val.comp
            (p.continuous.comp continuous_snd)))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp continuous_snd)))
    · intro t
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val (H.apply_zero t)
      · change (1 - (0 : ℝ)) * (p t).val.2 + (0 : ℝ) * (t : ℝ) = (p t).val.2
        ring
    · intro t
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val (H.apply_one t)
      · change (1 - (1 : ℝ)) * (p t).val.2 + (1 : ℝ) * (t : ℝ) = (t : ℝ)
        ring
    · intro u t ht
      rcases ht with h0 | h1
      · have ht0 : t = 0 := h0
        subst t
        apply Subtype.ext
        apply Prod.ext
        · exact (congrArg Subtype.val (H.source u)).trans
            (congrArg (fun z : ↥(S ×ˢ Icc (0 : ℝ) 1) => z.val.1) p.source).symm
        · change (1 - (u : ℝ)) * (p 0).val.2 + (u : ℝ) * (0 : ℝ) = (p 0).val.2
          rw [p.source, hx]
          ring
      · have ht1 : t = 1 := h1
        subst t
        apply Subtype.ext
        apply Prod.ext
        · exact (congrArg Subtype.val (H.target u)).trans
            (congrArg (fun z : ↥(S ×ˢ Icc (0 : ℝ) 1) => z.val.1) p.target).symm
        · change (1 - (u : ℝ)) * (p 1).val.2 + (u : ℝ) * (1 : ℝ) = (p 1).val.2
          rw [p.target, hy]
          ring
  exact ⟨q, hqhomeo, hpq, hqheight⟩

/-- The replacement lives in the same actual annulus and has precisely
the original endpoint values.  No path, winding choice, or embedding
is requested from the caller beyond the original continuous path. -/
theorem exists_actual_crossing
    {S : Set E} (hS : IsPolyhedron S) {A : Set F} {f : E × ℝ → F}
    (hf : IsPLHomeomorphOn f (S ×ˢ Icc (0 : ℝ) 1) A)
    {x y : A} (hx : (hf.homeomorph.symm x).val.2 = 0)
    (hy : (hf.homeomorph.symm y).val.2 = 1) (p : Path x y) :
    ∃ q : Path x y,
      IsPLHomeomorphOn (fun t : ℝ => (q.extend t : F)) (Icc (0 : ℝ) 1)
        ((fun t : ℝ => (q.extend t : F)) '' Icc (0 : ℝ) 1) ∧
      p.Homotopic q ∧
      ∀ t : unitInterval, (hf.homeomorph.symm (q t)).val.2 = t := by
  obtain ⟨q₀, hq₀, hpq₀, hheight⟩ :=
    exists_graph_crossing hS hx hy (p.map hf.homeomorph.symm.continuous)
  let q : Path x y := (q₀.map hf.homeomorph.continuous).cast
    (hf.homeomorph.apply_symm_apply x).symm (hf.homeomorph.apply_symm_apply y).symm
  have hqval (t : unitInterval) : q t = hf.homeomorph (q₀ t) := rfl
  have hqext (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (q.extend t : F) = f (q₀.extend t).val := by
    rw [q.extend_extends' ⟨t, ht⟩, q₀.extend_extends' ⟨t, ht⟩]
    rfl
  have hmap : MapsTo (fun t : ℝ => (q₀.extend t).val) (Icc (0 : ℝ) 1)
      (S ×ˢ Icc (0 : ℝ) 1) := fun t _ => (q₀.extend t).property
  have hpl : IsPiecewiseAffineOn (fun t : ℝ => (q.extend t : F))
      (Icc (0 : ℝ) 1) := by
    have hcomp := hf.isPiecewiseAffineOn.comp hq₀.isPiecewiseAffineOn
    have hmono := hcomp.mono_of_isPolyhedron
      (isHPolytope_Icc : IsHPolytope (Icc (0 : ℝ) 1)).isPolyhedron
      (fun t ht => ⟨ht, hmap ht⟩)
    exact hmono.congr (fun t ht => hqext t ht)
  have hinj : InjOn (fun t : ℝ => (q.extend t : F)) (Icc (0 : ℝ) 1) := by
    intro t ht s hs hts
    change (q.extend t : F) = (q.extend s : F) at hts
    rw [hqext t ht, hqext s hs] at hts
    exact hq₀.bijOn.injOn ht hs (hf.bijOn.injOn (hmap ht) (hmap hs) hts)
  have hhomeo := isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc : IsHPolytope (Icc (0 : ℝ) 1)).isPolyhedron hpl hinj.bijOn_image
  have hpq := (hpq₀.map (⟨hf.homeomorph, hf.homeomorph.continuous⟩ : C(↥(S ×ˢ Icc (0 : ℝ) 1), A))).pathCast
    (hf.homeomorph.apply_symm_apply x).symm (hf.homeomorph.apply_symm_apply y).symm
  have hleft : ((p.map hf.homeomorph.symm.continuous).map hf.homeomorph.continuous).cast
      (hf.homeomorph.apply_symm_apply x).symm
      (hf.homeomorph.apply_symm_apply y).symm = p := by
    apply Path.ext
    funext t
    exact hf.homeomorph.apply_symm_apply (p t)
  rw [hleft] at hpq
  refine ⟨q, hhomeo, hpq, ?_⟩
  intro t
  rw [hqval, hf.homeomorph.symm_apply_apply]
  exact hheight t

end RauzyN4.AnnularCrossingPath
