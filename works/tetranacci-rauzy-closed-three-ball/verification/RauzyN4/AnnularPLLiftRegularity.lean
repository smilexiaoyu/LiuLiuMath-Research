import RauzyN4.PinnedLoopCompatible

/-!
Regularity of an actual continuous lift through a locally injective PL
map.  A small polyhedral neighborhood is chosen inside the actual
injectivity neighborhood, its actual PL inverse is constructed, and
the lift agrees locally with that inverse composed with its projection.
This works for an arbitrary finite polyhedral surface source.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularPLLiftRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {S F E : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual continuous lift of a PL map through a locally injective
PL map is PL, with no disk or simple-connectivity hypothesis. -/
theorem isPiecewiseAffineOn_of_projected_lift
    {P : Set S} {Q : Set F} (hQ : IsPolyhedron Q)
    {p : F → E} (hp : IsPiecewiseAffineOn p Q)
    (hloc : ∀ y ∈ Q, ∃ U ∈ 𝓝[Q] y, InjOn p U)
    {g : S → F} (hg : ContinuousOn g P) (hgQ : MapsTo g P Q)
    (hpg : IsPiecewiseAffineOn (p ∘ g) P) : IsPiecewiseAffineOn g P := by
  intro x hx
  obtain ⟨U, hU, hpinj⟩ := hloc (g x) (hgQ hx)
  obtain ⟨A, hA, hAsub, hAnb⟩ :=
    hQ.isLocallyPolyhedral.exists_isPolyhedron_subset_mem_nhdsWithin (hgQ hx) hU
  have hAQ : A ⊆ Q := hAsub.trans inter_subset_left
  have hAU : A ⊆ U := hAsub.trans inter_subset_right
  have hpA : IsPLHomeomorphOn p A (p '' A) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hA
      (hp.mono_of_isPolyhedron hA hAQ) (hpinj.mono hAU).bijOn_image
  have hgxA : g x ∈ A := mem_of_mem_nhdsWithin (hgQ hx) hAnb
  have hcomp := IsPiecewiseAffineWithinAt.comp
    (f := p ∘ g) (x := x)
    (hpA.isPiecewiseAffineOn_invFunOn (p (g x)) ⟨g x, hgxA, rfl⟩) (hpg x hx)
  have hpre : g ⁻¹' A ∈ 𝓝[P] x :=
    ((hg x hx).tendsto_nhdsWithin hgQ) hAnb
  obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp hpre
  have hlocal := hcomp.inter_of_mem_nhds (hO.mem_nhds hxO)
  have hset : (P ∩ (p ∘ g) ⁻¹' (p '' A)) ∩ O = P ∩ O := by
    apply Subset.antisymm (inter_subset_inter_left _ inter_subset_left)
    rintro z ⟨hzP, hzO⟩
    exact ⟨⟨hzP, g z, hOsub ⟨hzO, hzP⟩, rfl⟩, hzO⟩
  rw [hset] at hlocal
  refine (hlocal.congr ?_).of_inter_of_mem_nhds (hO.mem_nhds hxO)
  rintro z ⟨hzP, hzO⟩
  change g z = Function.invFunOn p A (p (g z))
  exact (hpA.bijOn.invOn_invFunOn.1 (hOsub ⟨hzO, hzP⟩)).symm

/-- Realize the already constructed continuous endpoint lift as an
actual ambient PL map on the same source.  Its actual values, projection,
and any injectivity already proved upstairs are all preserved exactly. -/
theorem exists_piecewiseAffine_realization_of_cover_lift
    {P : Set S} {Q : Set F} {R : Set E} (hQ : IsPolyhedron Q)
    (p : F → E) (hpPL : IsPiecewiseAffineOn p Q)
    (q : Q → R) (hq : IsCoveringMap q) (hqval : ∀ y : Q, (q y : E) = p y)
    {f : S → E} (hf : IsPiecewiseAffineOn f P)
    (ell : C(P, Q)) (hproj : ∀ x : P, p (ell x) = f x) :
    ∃ g : S → F, IsPiecewiseAffineOn g P ∧ MapsTo g P Q ∧
      EqOn (p ∘ g) f P ∧ (∀ x : P, g x = (ell x : F)) ∧
      (Function.Injective ell → InjOn g P) := by
  classical
  let g : S → F := fun x => if hx : x ∈ P then (ell ⟨x, hx⟩ : F) else 0
  have hgval (x : P) : g x = (ell x : F) := by simp only [g, dif_pos x.property]
  have hgQ : MapsTo g P Q := by
    intro x hx
    rw [hgval ⟨x, hx⟩]
    exact (ell ⟨x, hx⟩).property
  have hg : ContinuousOn g P := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (continuous_subtype_val.comp ell.continuous).congr (fun x => (hgval x).symm)
  have hlocal : IsLocallyInjective (Q.domRestrict p) := by
    have heq : Q.domRestrict p = Subtype.val ∘ q := funext fun y => (hqval y).symm
    rw [heq]
    exact hq.isLocalHomeomorph.isLocallyInjective.comp_left Subtype.val_injective
  have hpg : EqOn (p ∘ g) f P := by
    intro x hx
    change p (g x) = f x
    rw [hgval ⟨x, hx⟩]
    exact hproj ⟨x, hx⟩
  refine ⟨g, isPiecewiseAffineOn_of_projected_lift hQ hpPL
    (Covering.isLocallyInjective_domRestrict_iff.mp hlocal) hg hgQ (hf.congr hpg),
    hgQ, hpg, hgval, ?_⟩
  intro hinj x hx z hz heq
  have h := hinj (show ell ⟨x, hx⟩ = ell ⟨z, hz⟩ from
    Subtype.ext ((hgval ⟨x, hx⟩).symm.trans (heq.trans (hgval ⟨z, hz⟩))))
  exact congrArg Subtype.val h

end RauzyN4.AnnularPLLiftRegularity
