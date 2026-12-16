import RauzyN4.RelativeAnnulusCutBoundary
import RauzyN4.AnnulusPairedCircleCoordinates

/-!
Essentiality propagates to every actual level of either boundary
trace annulus.  The original core is essential because of the actual
neighborhood retraction; the propagation uses the actual annulus
homotopy and an internally constructed change of circle parameter.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusLevelEssential

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private def levelParam (t : I) : C(Circle, Cylinder) :=
  ⟨fun z => ⟨((z : Fin 3 → ℝ), (t : ℝ)), z.property, t.property⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩

private def mappedLevel {Q W : Set E} {ψ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) (hQW : Q ⊆ W) (t : I) : C(Circle, W) :=
  ((ContinuousMap.inclusion hQW).comp
    (⟨hψ.homeomorph, hψ.homeomorph.continuous⟩ : C(Cylinder, Q))).comp (levelParam t)

private theorem mapped_levels_homotopic
    {Q W : Set E} {ψ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) (hQW : Q ⊆ W) (s t : I) :
    (mappedLevel hψ hQW s).Homotopic (mappedLevel hψ hQW t) := by
  let P : C(Cylinder, W) := (ContinuousMap.inclusion hQW).comp
    (⟨hψ.homeomorph, hψ.homeomorph.continuous⟩ : C(Cylinder, Q))
  let H : C(I × Circle, Cylinder) :=
    ⟨fun p => ⟨((p.2 : Fin 3 → ℝ), (1 - (p.1 : ℝ)) * (s : ℝ) + (p.1 : ℝ) * (t : ℝ)),
        p.2.property,
        (convex_Icc (0 : ℝ) 1) s.property t.property (sub_nonneg.mpr p.1.property.2)
          p.1.property.1 (sub_add_cancel 1 (p.1 : ℝ))⟩,
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const))).subtype_mk _⟩
  refine ⟨{ toContinuousMap := P.comp H, map_zero_left := ?_, map_one_left := ?_ }⟩
  · intro z
    apply congrArg P
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (1 - (0 : ℝ)) * (s : ℝ) + 0 * (t : ℝ) = (s : ℝ)
    ring
  · intro z
    apply congrArg P
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change (1 - (1 : ℝ)) * (s : ℝ) + 1 * (t : ℝ) = (t : ℝ)
    ring

private theorem original_level_nonnull
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder)) (u : I) :
    ¬ (mappedLevel hf C.core_subset u).Nullhomotopic := by
  let r : C(C.neighborhood.space, Circle) :=
    ⟨fun x => ⟨(RelativeAnnulusCutBoundary.annulusRetraction C hf x).val.1,
      (RelativeAnnulusCutBoundary.annulusRetraction C hf x).property.1⟩,
      (continuous_fst.comp (continuous_subtype_val.comp
        (RelativeAnnulusCutBoundary.annulusRetraction C hf).continuous)).subtype_mk _⟩
  have hri : r.comp (mappedLevel hf C.core_subset u) = ContinuousMap.id Circle := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact congrArg (fun p : Cylinder => p.val.1)
      (RelativeAnnulusCutBoundary.annulusRetraction_fixed C hf (levelParam u z))
  intro hnull
  have h := hnull.comp_right r
  rw [hri] at h
  exact RelativeAnnulusCutBoundary.id_stdCircle_not_nullhomotopic h

/-- Every level of an actual trace annulus is essential in the
actual three-dimensional neighborhood, once one of its levels is
identified with an original annulus end (or any original level). -/
theorem not_isPLBall_containing_trace_level
    {N : Geometry.SimplicialComplex ℝ E} {U Q : Set E}
    {f ψ : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) (hQW : Q ⊆ C.neighborhood.space)
    (s u t : I)
    (hlevel : ψ '' (Circle ×ˢ {(s : ℝ)}) = f '' (Circle ×ˢ {(u : ℝ)}))
    {D : Set E} {n : ℕ} (hD : IsPLBall n D)
    (hδD : ψ '' (Circle ×ˢ {(t : ℝ)}) ⊆ D)
    (hDW : D ⊆ C.neighborhood.space) : False := by
  letI : ContractibleSpace D := hD.contractibleSpace
  have hψs : IsPLHomeomorphOn (fun z => ψ (z, (s : ℝ))) Circle
      (f '' (Circle ×ˢ {(u : ℝ)})) := by
    have h := (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const (s : ℝ)).trans
      (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron (s : ℝ))
        (by rintro ⟨z, v⟩ ⟨hz, rfl⟩; exact ⟨hz, s.property⟩))
    rwa [hlevel] at h
  have hfu : IsPLHomeomorphOn (fun z => f (z, (u : ℝ))) Circle
      (f '' (Circle ×ˢ {(u : ℝ)})) :=
    (circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const (u : ℝ)).trans
      (hf.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron (u : ℝ))
        (by rintro ⟨z, v⟩ ⟨hz, rfl⟩; exact ⟨hz, u.property⟩))
  obtain ⟨η, hη, hpair⟩ := AnnulusPairedCircleCoordinates.exists_actual_pairing hψs hfu
  let i : C(Circle, D) :=
    ⟨fun z => ⟨ψ (z, (t : ℝ)), hδD ⟨(z, (t : ℝ)), ⟨z.property, rfl⟩, rfl⟩⟩,
      (continuous_subtype_val.comp
        (hψ.homeomorph.continuous.comp (levelParam t).continuous)).subtype_mk _⟩
  let j : C(D, C.neighborhood.space) := ContinuousMap.inclusion hDW
  have hji : j.comp i = mappedLevel hψ hQW t := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    rfl
  have hi : i.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic D).comp_left i
  have htNull : (mappedLevel hψ hQW t).Nullhomotopic := by
    have h := hi.comp_right j
    rwa [hji] at h
  have hsNull : (mappedLevel hψ hQW s).Nullhomotopic := by
    obtain ⟨x, hx⟩ := htNull
    exact ⟨x, (mapped_levels_homotopic hψ hQW s t).trans hx⟩
  let ηc : C(Circle, Circle) := ⟨hη.homeomorph, hη.homeomorph.continuous⟩
  have hηeq : (mappedLevel hψ hQW s).comp ηc =
      mappedLevel hf C.core_subset u := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hpair z z.property
  have hnull := hsNull.comp_left ηc
  rw [hηeq] at hnull
  exact original_level_nonnull C hf u hnull

theorem trace_level_does_not_bound_disk
    {N : Geometry.SimplicialComplex ℝ E} {U Q T : Set E}
    {f ψ : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) (hQW : Q ⊆ C.neighborhood.space)
    (s u t : I)
    (hlevel : ψ '' (Circle ×ˢ {(s : ℝ)}) = f '' (Circle ×ˢ {(u : ℝ)}))
    (hTW : T ⊆ C.neighborhood.space) :
    ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ T ∧
        r '' stdSimplexBoundary 2 = ψ '' (Circle ×ˢ {(t : ℝ)}) := by
  rintro ⟨D, r, hr, hDT, hrb⟩
  apply not_isPLBall_containing_trace_level C hf hψ hQW s u t hlevel
    (⟨r, hr⟩ : IsPLBall 2 D) (hDW := hDT.trans hTW)
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hrb.symm.subset hx
  exact hr.bijOn.mapsTo hz.1

end RauzyN4.RelativeAnnulusLevelEssential
