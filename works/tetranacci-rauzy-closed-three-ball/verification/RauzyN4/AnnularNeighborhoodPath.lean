import RauzyN4.RelativeAnnulusCutBoundary
import RauzyN4.AnnularCrossingPath

/-!
The boundary band containing the original early longitude carries
every relative endpoint path class of the actual annular neighborhood.
This is derived from the actual strong deformation retraction of the
constructed neighborhood.  No product structure on that neighborhood
and no zero-winding assumption are inputs.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNeighborhoodPath

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem exists_path_of_loops
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace A] (i : C(A, X)) (a₀ : A)
    (hloop : ∀ p : Path (i a₀) (i a₀),
      ∃ q : Path a₀ a₀, (q.map i.continuous).Homotopic p)
    {a b : A} (p : Path (i a) (i b)) :
    ∃ q : Path a b, (q.map i.continuous).Homotopic p := by
  let α := PathConnectedSpace.somePath a₀ a
  let β := PathConnectedSpace.somePath a₀ b
  let αX := α.map i.continuous
  let βX := β.map i.continuous
  obtain ⟨ℓ, hℓ⟩ := hloop (αX.trans (p.trans βX.symm))
  let q := α.symm.trans (ℓ.trans β)
  refine ⟨q, Path.Homotopic.Quotient.eq.mp ?_⟩
  have hℓq := Path.Homotopic.Quotient.eq.mpr hℓ
  change Path.Homotopic.Quotient.mk
    ((α.symm.trans (ℓ.trans β)).map i.continuous) = Path.Homotopic.Quotient.mk p
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.mk_trans, hℓq,
    Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm]
  let αQ := Path.Homotopic.Quotient.mk αX
  let βQ := Path.Homotopic.Quotient.mk βX
  let pQ := Path.Homotopic.Quotient.mk p
  change αQ.symm.trans ((αQ.trans (pQ.trans βQ.symm)).trans βQ) = pQ
  calc
    αQ.symm.trans ((αQ.trans (pQ.trans βQ.symm)).trans βQ) =
        (αQ.symm.trans αQ).trans ((pQ.trans βQ.symm).trans βQ) := by
          simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = pQ := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
        Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem exists_loop_in_band
    {N : Geometry.SimplicialComplex ℝ E} {U A : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hAW : A ⊆ C.neighborhood.space)
    (hΓA : f '' (Circle ×ˢ {(0 : ℝ)}) ⊆ A)
    (z₀ : Circle) (a₀ : A) (ha₀ : (a₀ : E) = f (z₀, 0))
    (p : Path (ContinuousMap.inclusion hAW a₀) (ContinuousMap.inclusion hAW a₀)) :
    ∃ q : Path a₀ a₀,
      (q.map (ContinuousMap.inclusion hAW).continuous).Homotopic p := by
  let i := ContinuousMap.inclusion hAW
  let r := Classical.choice C.retract
  let R := RelativeAnnulusCutBoundary.annulusRetraction C hf
  let b₀ : Cylinder := ⟨((z₀ : Fin 3 → ℝ), 0), ⟨z₀.property, le_rfl, zero_le_one⟩⟩
  have haP : (i a₀ : E) ∈ f '' Cylinder := ⟨b₀, b₀.property, ha₀.symm⟩
  have hRbase : R (i a₀) = b₀ := by
    have he : i a₀ = ⟨f b₀, C.core_subset (mem_image_of_mem f b₀.property)⟩ :=
      Subtype.ext ha₀
    rw [he]
    exact RelativeAnnulusCutBoundary.annulusRetraction_fixed C hf b₀
  let c₀ : C(C.neighborhood.space, Cylinder) :=
    ⟨fun x => ⟨((R x).val.1, 0), ⟨(R x).property.1, le_rfl, zero_le_one⟩⟩,
      ((continuous_fst.comp (continuous_subtype_val.comp R.continuous)).prodMk
        continuous_const).subtype_mk _⟩
  let s : C(C.neighborhood.space, A) :=
    ⟨fun x => ⟨f (c₀ x), hΓA ⟨((R x).val.1, 0),
      ⟨(R x).property.1, rfl⟩, rfl⟩⟩,
      (continuous_subtype_val.comp
        (hf.homeomorph.continuous.comp c₀.continuous)).subtype_mk _⟩
  have hsbase : s (i a₀) = a₀ := by
    apply Subtype.ext
    change f ((R (i a₀)).val.1, 0) = (a₀ : E)
    rw [hRbase]
    exact ha₀.symm
  let q : Path a₀ a₀ := (p.map s.continuous).cast hsbase.symm hsbase.symm
  have hradial : (r.retractLoop haP p).Homotopic (q.map i.continuous) := by
    refine ⟨{
      toFun := fun z => ⟨f ((R (p z.2)).val.1,
        (1 - (z.1 : ℝ)) * (R (p z.2)).val.2), C.core_subset ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_
      prop' := ?_ }⟩
    · refine mem_image_of_mem f ⟨(R (p z.2)).property.1, ?_⟩
      have hu := z.1.property
      have ht := (R (p z.2)).property.2
      change (1 - (z.1 : ℝ)) * (R (p z.2)).val.2 ∈ Icc (0 : ℝ) 1
      refine ⟨mul_nonneg (sub_nonneg.mpr hu.2) ht.1, ?_⟩
      calc
        (1 - (z.1 : ℝ)) * (R (p z.2)).val.2 ≤
            1 * (R (p z.2)).val.2 :=
          mul_le_mul_of_nonneg_right (sub_le_self 1 hu.1) ht.1
        _ = (R (p z.2)).val.2 := one_mul _
        _ ≤ 1 := ht.2
    · apply Continuous.subtype_mk
      apply hf.isPiecewiseAffineOn.continuousOn.comp_continuous
      · exact (continuous_fst.comp (continuous_subtype_val.comp
          (R.continuous.comp (p.continuous.comp continuous_snd)))).prodMk
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (continuous_snd.comp (continuous_subtype_val.comp
              (R.continuous.comp (p.continuous.comp continuous_snd)))))
      · intro z
        refine ⟨(R (p z.2)).property.1, ?_⟩
        have hu := z.1.property
        have ht := (R (p z.2)).property.2
        change (1 - (z.1 : ℝ)) * (R (p z.2)).val.2 ∈ Icc (0 : ℝ) 1
        refine ⟨mul_nonneg (sub_nonneg.mpr hu.2) ht.1, ?_⟩
        calc
          (1 - (z.1 : ℝ)) * (R (p z.2)).val.2 ≤
              1 * (R (p z.2)).val.2 :=
            mul_le_mul_of_nonneg_right (sub_le_self 1 hu.1) ht.1
          _ = (R (p z.2)).val.2 := one_mul _
          _ ≤ 1 := ht.2
    · intro t
      apply Subtype.ext
      change f ((R (p t)).val.1, (1 - (0 : ℝ)) * (R (p t)).val.2) =
        ((r.retraction (p t)).val : E)
      rw [sub_zero, one_mul]
      exact congrArg Subtype.val
        (hf.homeomorph.apply_symm_apply (RelativeAnnulusCutBoundary.coreRetraction C (p t)))
    · intro t
      apply Subtype.ext
      change f ((R (p t)).val.1, (1 - (1 : ℝ)) * (R (p t)).val.2) =
        f ((R (p t)).val.1, 0)
      rw [sub_self, zero_mul]
    · intro u t ht
      have hpt : p t = i a₀ := by
        rcases ht with h0 | h1
        · have ht0 : t = 0 := h0
          rw [ht0]
          exact p.source
        · have ht1 : t = 1 := h1
          rw [ht1]
          exact p.target
      have hrt : r.retractLoop haP p t = i a₀ := by
        rcases ht with h0 | h1
        · have ht0 : t = 0 := h0
          rw [ht0]
          exact (r.retractLoop haP p).source
        · have ht1 : t = 1 := h1
          rw [ht1]
          exact (r.retractLoop haP p).target
      apply Subtype.ext
      change f ((R (p t)).val.1, (1 - (u : ℝ)) * (R (p t)).val.2) =
        (r.retractLoop haP p t : E)
      rw [hpt, hRbase, hrt]
      change f ((z₀ : Fin 3 → ℝ), (1 - (u : ℝ)) * 0) = (a₀ : E)
      rw [mul_zero]
      exact ha₀.symm
  exact ⟨q, ((r.homotopic_retractLoop haP p).trans hradial).symm⟩

/-- Every path in the actual neighborhood, whose endpoints lie on the
specified boundary band, has a representative in that same band. -/
theorem exists_path_in_actual_band
    {N : Geometry.SimplicialComplex ℝ E} {U A : Set E}
    {f φ : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hφ : IsPLHomeomorphOn φ Cylinder A)
    (hAW : A ⊆ C.neighborhood.space)
    (hΓA : f '' (Circle ×ˢ {(0 : ℝ)}) ⊆ A)
    {a b : A}
    (p : Path (ContinuousMap.inclusion hAW a) (ContinuousMap.inclusion hAW b)) :
    ∃ q : Path a b,
      (q.map (ContinuousMap.inclusion hAW).continuous).Homotopic p := by
  have hI : IsPathConnected (Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, le_rfl, zero_le_one⟩
  have hA : IsPathConnected A := by
    rw [← hφ.bijOn.image_eq]
    exact (circle_isPLSphere.isPathConnected_one.prod hI).image'
      hφ.isPiecewiseAffineOn.continuousOn
  letI : PathConnectedSpace A := isPathConnected_iff_pathConnectedSpace.mp hA
  obtain ⟨z₀, hz₀⟩ := circle_isPLSphere.nonempty
  let a₀ : A := ⟨f (z₀, 0), hΓA ⟨(z₀, 0), ⟨hz₀, rfl⟩, rfl⟩⟩
  exact exists_path_of_loops (ContinuousMap.inclusion hAW) a₀
    (exists_loop_in_band C hf hAW hΓA ⟨z₀, hz₀⟩ a₀ rfl) p

/-- The relative path representative is made into an actual simple
PL crossing.  Its inclusion into the same constructed neighborhood
is homotopic to the original path, with both endpoints fixed. -/
theorem exists_simple_crossing_matching_path
    {N : Geometry.SimplicialComplex ℝ E} {U A : Set E}
    {f φ : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hφ : IsPLHomeomorphOn φ Cylinder A)
    (hAW : A ⊆ C.neighborhood.space)
    (hΓA : f '' (Circle ×ˢ {(0 : ℝ)}) ⊆ A)
    {a b : A} (ha : (hφ.homeomorph.symm a).val.2 = 0)
    (hb : (hφ.homeomorph.symm b).val.2 = 1)
    (p : Path (ContinuousMap.inclusion hAW a) (ContinuousMap.inclusion hAW b)) :
    ∃ q : Path a b,
      IsPLHomeomorphOn (fun t : ℝ => (q.extend t : E)) (Icc (0 : ℝ) 1)
        ((fun t : ℝ => (q.extend t : E)) '' Icc (0 : ℝ) 1) ∧
      (q.map (ContinuousMap.inclusion hAW).continuous).Homotopic p ∧
      ∀ t : unitInterval, (hφ.homeomorph.symm (q t)).val.2 = t := by
  obtain ⟨pLin, hpLin⟩ := exists_path_in_actual_band C hf hφ hAW hΓA p
  obtain ⟨q, hqpl, hpLinq, hheight⟩ := AnnularCrossingPath.exists_actual_crossing
    circle_isPLSphere.isPolyhedron hφ ha hb pLin
  exact ⟨q, hqpl,
    (hpLinq.map (ContinuousMap.inclusion hAW)).symm.trans hpLin, hheight⟩

end RauzyN4.AnnularNeighborhoodPath
