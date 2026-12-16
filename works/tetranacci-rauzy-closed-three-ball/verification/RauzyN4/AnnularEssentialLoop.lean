import RauzyN4.AnnulusEssentialLevels
import RauzyN4.AnnularEndNontriviality

/-!
An essential source circle in the actual annulus has a non-null image
whenever its specified late circle has a non-null image.  Consequently
two circles identified pointwise by an actual target map cannot have
one inessential and one essential source component.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularEssentialLoop

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type*} [TopologicalSpace X]

private abbrev CircleSource : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1

/-- The actual annular parametrization, restricted to its carrier. -/
def cylinderMap {A : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h Cylinder A) (f : C(A, X)) : C(I × CircleSource, X) :=
  let param : C(I × CircleSource, Cylinder) :=
    ⟨fun q => ⟨((q.2 : Fin 3 → ℝ), (q.1 : ℝ)), q.2.property, q.1.property⟩,
      ((continuous_subtype_val.comp continuous_snd).prodMk
        (continuous_subtype_val.comp continuous_fst)).subtype_mk _⟩
  let carrier : C(Cylinder, A) :=
    ⟨fun q => ⟨h q, hh.bijOn.mapsTo q.property⟩,
      hh.2.1.continuousOn.domRestrict.subtype_mk _⟩
  f.comp (carrier.comp param)

def levelMap {A : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h Cylinder A) (f : C(A, X)) (t : I) : C(CircleSource, X) :=
  AnnularEndNontriviality.endpoint (cylinderMap hh f) t

/-- Homotopy from any actual level to the actual late end. -/
theorem level_homotopic_late {A : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h Cylinder A) (f : C(A, X)) (a : I) :
    (levelMap hh f a).Homotopic (levelMap hh f 1) := by
  let t : I → I := fun u => ⟨(a : ℝ) + (1 - (a : ℝ)) * (u : ℝ), by
    constructor
    · nlinarith [a.property.1, a.property.2, u.property.1, u.property.2]
    · nlinarith [a.property.1, a.property.2, u.property.1, u.property.2]⟩
  have ht : Continuous t := by
    apply Continuous.subtype_mk
    exact continuous_const.add (continuous_const.mul continuous_subtype_val)
  let H : C(I × CircleSource, X) := (cylinderMap hh f).comp
    ⟨fun q => (t q.1, q.2), (ht.comp continuous_fst).prodMk continuous_snd⟩
  have h0 : AnnularEndNontriviality.endpoint H 0 = levelMap hh f a := by
    ext z
    apply congrArg f
    apply Subtype.ext
    change h ((z : Fin 3 → ℝ), (a : ℝ) + (1 - (a : ℝ)) * 0) = h (z, a)
    rw [mul_zero, add_zero]
  have h1 : AnnularEndNontriviality.endpoint H 1 = levelMap hh f 1 := by
    ext z
    apply congrArg f
    apply Subtype.ext
    change h ((z : Fin 3 → ℝ), (a : ℝ) + (1 - (a : ℝ)) * 1) = h (z, 1)
    congr 1
    exact Prod.ext rfl (by ring)
  have hH := AnnularEndNontriviality.endpoints_homotopic H
  rwa [h0, h1] at hH

/-- The disk is an actual subset of the given source. -/
theorem restriction_null_of_disk
    {A C D : Set E} (f : C(A, X)) (hD : IsPLBall 2 D)
    (hDA : D ⊆ A) (hCD : C ⊆ D) :
    (f.comp (ContinuousMap.inclusion (hCD.trans hDA))).Nullhomotopic := by
  letI : ContractibleSpace D := hD.contractibleSpace
  let b : C(C, D) := ContinuousMap.inclusion hCD
  let g : C(D, X) := f.comp (ContinuousMap.inclusion hDA)
  have hb : b.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic D).comp_left b
  exact hb.comp_right g

/-- Essentiality is the literal failure of a PL disk inside the actual
annulus.  The proof constructs the level parametrization and the
homotopy to the specified late end. -/
theorem restriction_nonnull_of_essential_circle
    {A C : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h Cylinder A) (f : C(A, X))
    (hlate : ¬ (levelMap hh f 1).Nullhomotopic)
    (hC : IsPLSphere 1 C)
    (hCA : C ⊆ A \ (h '' (CircleSource ×ˢ {(0 : ℝ)}) ∪
      h '' (CircleSource ×ˢ {(1 : ℝ)})))
    (hess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' CircleSource = C) :
    ¬ (f.comp (ContinuousMap.inclusion (fun _ hx => (hCA hx).1))).Nullhomotopic := by
  intro hnull
  obtain ⟨g, s, hg, _, hglate, hlevels⟩ :=
    AnnulusEssentialLevels.exists_essential_levels_fix_late hh
      (C := {C}) (finite_singleton C)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hC)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hCA)
      (by intro T hT; rcases mem_singleton_iff.mp hT with rfl; exact hess)
      (by
        intro T hT U hU hTU
        exact (hTU ((mem_singleton_iff.mp hT).trans (mem_singleton_iff.mp hU).symm)).elim)
  obtain ⟨ha, hlevel⟩ := hlevels C (mem_singleton C)
  let a : I := ⟨s C, ha.1.le, ha.2.le⟩
  let param : C(CircleSource, Cylinder) :=
    ⟨fun z => ⟨((z : Fin 3 → ℝ), s C), z.property, ha.1.le, ha.2.le⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let b : C(CircleSource, C) :=
    ⟨fun z => ⟨g ((z : Fin 3 → ℝ), s C),
        hlevel.subset (mem_image_of_mem g ⟨z.property, rfl⟩)⟩,
      (hg.2.1.continuousOn.domRestrict.comp param.continuous).subtype_mk _⟩
  have hnulla : (levelMap hg f a).Nullhomotopic := hnull.comp_left b
  obtain ⟨x, hx⟩ := hnulla
  have hnull1 : (levelMap hg f 1).Nullhomotopic :=
    ⟨x, (level_homotopic_late hg f a).symm.trans hx⟩
  have heq : levelMap hg f 1 = levelMap hh f 1 := by
    ext z
    apply congrArg f
    apply Subtype.ext
    exact hglate z z.property
  exact hlate (heq ▸ hnull1)

/-- A literal homeomorphism pairing the two branch circles carries
nullity from one to the other.  Thus a disk-bounding component forces
the other component also to bound a disk inside the same annulus. -/
theorem paired_circle_bounds_disk_of_one_bounds
    {A C₀ C₁ : Set E} {h : (Fin 3 → ℝ) × ℝ → E}
    (hh : IsPLHomeomorphOn h Cylinder A) (f : C(A, X))
    (hlate : ¬ (levelMap hh f 1).Nullhomotopic)
    (hC₁ : IsPLSphere 1 C₁)
    (hC₀A : C₀ ⊆ A)
    (hC₁A : C₁ ⊆ A \ (h '' (CircleSource ×ˢ {(0 : ℝ)}) ∪
      h '' (CircleSource ×ˢ {(1 : ℝ)})))
    (e : C₁ ≃ₜ C₀)
    (he : ∀ x : C₁, f ⟨(e x : E), hC₀A (e x).property⟩ =
      f ⟨(x : E), (hC₁A x.property).1⟩)
    (hbound : ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' CircleSource = C₀) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' CircleSource = C₁ := by
  by_contra hess
  have hnon := restriction_nonnull_of_essential_circle hh f hlate hC₁ hC₁A hess
  obtain ⟨D, r, hr, hDA, hrb⟩ := hbound
  have hC₀D : C₀ ⊆ D := by
    rw [← hrb]
    rintro y ⟨z, hz, rfl⟩
    exact hr.bijOn.mapsTo hz.1
  have hnull₀ : (f.comp (ContinuousMap.inclusion hC₀A)).Nullhomotopic :=
    restriction_null_of_disk f ⟨r, hr⟩ hDA hC₀D
  have hnull := hnull₀.comp_left (e : C(C₁, C₀))
  have heq : (f.comp (ContinuousMap.inclusion hC₀A)).comp (e : C(C₁, C₀)) =
      f.comp (ContinuousMap.inclusion (fun _ hx => (hC₁A hx).1)) := by
    ext x
    exact he x
  exact hnon (heq ▸ hnull)

/-- The specified non-null based loop supplies the non-nullity of the
whole circle map required above. -/
theorem not_nullhomotopic_of_nonnull_mapped_loop
    {Y : Type*} [TopologicalSpace Y] (f : C(Y, X)) {b : Y} (q : Path b b)
    (hq : ¬ (q.map f.continuous).Homotopic (Path.refl (f b))) : ¬ f.Nullhomotopic := by
  rintro ⟨x, hx⟩
  apply hq
  apply (AnnularEndNontriviality.mapped_loop_null_iff_of_homotopic hx q).mpr
  have heq : q.map (ContinuousMap.const Y x).continuous = Path.refl x := by
    apply Path.ext
    funext t
    rfl
  rw [heq]
  exact Path.Homotopic.refl _

end RauzyN4.AnnularEssentialLoop
