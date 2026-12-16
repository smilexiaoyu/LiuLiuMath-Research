import RauzyN4.PinnedLoopCompatible

/-!
A pointwise equal-ended actual PL cylindrical diagram is identified
with the literal standard PL circle times its whole base.  The map
retains every original base point and cyclic parameter value.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CylindricalTrivialProduct

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

private abbrev I : Set ℝ := Icc (0 : ℝ) 1

def loopModel : E × ℝ → (Fin 3 → ℝ) × E := fun p => (stdTriangleLoop p.2, p.1)

/-- The standard circle model is an actual cylindrical diagram on
any polyhedral base; only the two cyclic endpoints are identified. -/
theorem loopModel_isCylindrical {P : Set E} (hP : IsPolyhedron P) :
    IsCylindricalDiagram (loopModel (E := E)) P (stdSimplexBoundary 2 ×ˢ P) := by
  have hend : stdTriangleLoop 0 = stdTriangleLoop 1 := by norm_num [stdTriangleLoop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hswap : IsPiecewiseAffineOn (Prod.swap : E × ℝ → ℝ × E) (P ×ˢ I) :=
      (isPiecewiseAffineOn_of_affine
        (LinearEquiv.prodComm ℝ E ℝ).toLinearMap.toAffineMap isOpen_univ).mono_of_isPolyhedron
          (hP.prod isHPolytope_Icc.isPolyhedron) (subset_univ _)
    have hid : IsPiecewiseAffineOn (id : E → E) P := hP.isPLHomeomorphOn_id.isPiecewiseAffineOn
    have hh := (isPiecewiseAffineOn_stdTriangleLoop.prodMap hid).comp hswap
    have hsub : P ×ˢ I ⊆ Prod.swap ⁻¹' (I ×ˢ P) := fun _ hp => ⟨hp.2, hp.1⟩
    rwa [inter_eq_left.mpr hsub] at hh
  · apply Subset.antisymm
    · rintro y ⟨p, hp, rfl⟩
      exact ⟨stdTriangleLoop_image.subset ⟨p.2, hp.2, rfl⟩, hp.1⟩
    · rintro ⟨z, x⟩ ⟨hz, hx⟩
      obtain ⟨t, ht, htz⟩ := stdTriangleLoop_image.symm.subset hz
      exact ⟨(x, t), ⟨hx, ht⟩, Prod.ext htz rfl⟩
  · apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht1 : t = 1 := ht
      subst t
      exact ⟨(x, 0), ⟨hx, rfl⟩, Prod.ext hend rfl⟩
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      have ht0 : t = 0 := ht
      subst t
      exact ⟨(x, 1), ⟨hx, rfl⟩, Prod.ext hend.symm rfl⟩
  · intro x hx y hy hxy
    have he : x.1 = y.1 := congrArg Prod.snd hxy
    have hloop : stdTriangleLoop x.2 = stdTriangleLoop y.2 := congrArg Prod.fst hxy
    have hh : (stdTriangleLoop x.2, (0 : ℝ)) = (stdTriangleLoop y.2, (0 : ℝ)) :=
      Prod.ext hloop rfl
    rcases isCylindricalDiagram_stdTriangleLoop.eq_or_endpoints
        (0, x.2) ⟨by norm_num, hx.2⟩ (0, y.2) ⟨by norm_num, hy.2⟩ hh with h | h | h
    · have htime : x.2 = y.2 := congrArg (fun p : ℝ × ℝ => p.2) h
      exact Or.inl (Prod.ext he htime)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)

/-- The complete diagram, including every point on its entire
boundary, is retained under the standard circle parameter. -/
theorem exists_parameter_preserving_product
    {P : Set E} (hP : IsPolyhedron P) {S : Set F} {f : E × ℝ → F}
    (hf : IsCylindricalDiagram f P S)
    (hends : ∀ x ∈ P, f (x, 0) = f (x, 1)) :
    ∃ H : (Fin 3 → ℝ) × E → F,
      IsPLHomeomorphOn H (stdSimplexBoundary 2 ×ˢ P) S ∧
      ∀ x ∈ P, ∀ t ∈ I, H (stdTriangleLoop t, x) = f (x, t) := by
  have hend : stdTriangleLoop 0 = stdTriangleLoop 1 := by norm_num [stdTriangleLoop]
  obtain ⟨H, hH, hHf⟩ := exists_isPLHomeomorphOn_of_eq_endMap hP
    (loopModel_isCylindrical hP) hf hP.isPLHomeomorphOn_id
    (fun _ _ => Prod.ext hend rfl) hends
  exact ⟨H, hH, fun x hx t ht => hHf (x, t) ⟨hx, ht⟩⟩

end RauzyN4.CylindricalTrivialProduct
