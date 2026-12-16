import RauzyN4.PinnedLoopCompatible
import Mathlib.Topology.MetricSpace.Thickening

/-!
Uniform relative PL approximation inside an open target.  The positive
distance from the compact image to the target complement is produced
inside the proof; it is not an extra geometric input.  The cylinder
consumer fixes both already-PL end maps pointwise.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeOpenPLApproximation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The approximant remains in the specified open target and agrees
exactly with the original map on the specified polyhedral subspace. -/
theorem exists_piecewiseAffine_mapsTo_open_eqOn
    {P Q : Set E} (hP : IsPolyhedron P) (hQ : IsPolyhedron Q)
    (hQP : Q ⊆ P) (hPc : IsCompact P)
    {f : E → F} (hf : ContinuousOn f P) (hfQ : IsPiecewiseAffineOn f Q)
    {U : Set F} (hU : IsOpen U) (hmap : MapsTo f P U) :
    ∃ g : E → F, IsPiecewiseAffineOn g P ∧ EqOn g f Q ∧ MapsTo g P U := by
  obtain ⟨ε, hε, hεU⟩ :=
    (hPc.image_of_continuousOn hf).exists_thickening_subset_open hU
      (by rintro _ ⟨x, hx, rfl⟩; exact hmap hx)
  obtain ⟨g, hg, heq, hdist⟩ :=
    exists_isPiecewiseAffineOn_dist_lt_eqOn hP hQ hQP hPc hf hfQ hε
  refine ⟨g, hg, heq, ?_⟩
  intro x hx
  apply hεU
  exact Metric.mem_thickening_iff.mpr ⟨f x, ⟨x, hx, rfl⟩, hdist x hx⟩

/-- A PL function on a polyhedron remains PL after adjoining a
polyhedral parameter that it ignores. -/
theorem piecewiseAffine_fst
    {S : Set E} {T : Set ℝ} (hS : IsPolyhedron S) (hT : IsPolyhedron T)
    {a : E → F} (ha : IsPiecewiseAffineOn a S) :
    IsPiecewiseAffineOn (fun z : E × ℝ => a z.1) (S ×ˢ T) := by
  have hfst : IsPiecewiseAffineOn (fun z : E × ℝ => z.1) (S ×ˢ T) :=
    ((isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ E ℝ).toAffineMap
      isOpen_univ).congr (fun _ _ => rfl)).mono_of_isPolyhedron
        (hS.prod hT) (subset_univ _)
  have h := ha.comp hfst
  have heq : (S ×ˢ T) ∩ (fun z : E × ℝ => z.1) ⁻¹' S = S ×ˢ T :=
    inter_eq_left.mpr (fun _ hz => hz.1)
  rw [heq] at h
  exact h

/-- An all-interior homotopy between two PL end maps admits an actual
PL cylinder map, with both end maps fixed pointwise and its entire
image in the same open set.  The source may be any compact polyhedron. -/
theorem exists_piecewiseAffine_cylinder_of_homotopy
    {S : Set E} (hS : IsPolyhedron S) {U : Set F} (hU : IsOpen U)
    (a b : E → F) (ha : IsPiecewiseAffineOn a S) (hb : IsPiecewiseAffineOn b S)
    (H : C(I × S, U))
    (h0 : ∀ x : S, (H (0, x)).val = a x)
    (h1 : ∀ x : S, (H (1, x)).val = b x) :
    ∃ G : E × ℝ → F,
      IsPiecewiseAffineOn G (S ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo G (S ×ˢ Icc (0 : ℝ) 1) U ∧
      (∀ x ∈ S, G (x, 0) = a x) ∧
      (∀ x ∈ S, G (x, 1) = b x) := by
  let P : Set (E × ℝ) := S ×ˢ Icc (0 : ℝ) 1
  let Q0 : Set (E × ℝ) := S ×ˢ ({0} : Set ℝ)
  let Q1 : Set (E × ℝ) := S ×ˢ ({1} : Set ℝ)
  have hP : IsPolyhedron P := hS.prod isHPolytope_Icc.isPolyhedron
  have hT0 : IsPolyhedron ({0} : Set ℝ) := by
    simpa using (isHPolytope_Icc : IsHPolytope (Icc (0 : ℝ) 0)).isPolyhedron
  have hT1 : IsPolyhedron ({1} : Set ℝ) := by
    simpa using (isHPolytope_Icc : IsHPolytope (Icc (1 : ℝ) 1)).isPolyhedron
  have hQ0 : IsPolyhedron Q0 := hS.prod hT0
  have hQ1 : IsPolyhedron Q1 := hS.prod hT1
  let e : C(P, I × S) :=
    ⟨fun z => (⟨z.val.2, z.property.2⟩, ⟨z.val.1, z.property.1⟩),
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
        ((continuous_fst.comp continuous_subtype_val).subtype_mk _)⟩
  let f : E × ℝ → F := fun z =>
    if hz : z ∈ P then (H (e ⟨z, hz⟩)).val else 0
  have hfval (z : P) : f z = (H (e z)).val := by simp [f, z.property]
  have hf : ContinuousOn f P := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : P.domRestrict f = fun z => (H (e z)).val := funext hfval
    rw [hres]
    exact continuous_subtype_val.comp (H.continuous.comp e.continuous)
  have hfmap : MapsTo f P U := by
    intro z hz
    rw [hfval ⟨z, hz⟩]
    exact (H (e ⟨z, hz⟩)).property
  have hf0 (x : E) (hx : x ∈ S) : f (x, 0) = a x := by
    have hxP : (x, (0 : ℝ)) ∈ P := ⟨hx, by norm_num⟩
    exact (hfval ⟨(x, 0), hxP⟩).trans (h0 ⟨x, hx⟩)
  have hf1 (x : E) (hx : x ∈ S) : f (x, 1) = b x := by
    have hxP : (x, (1 : ℝ)) ∈ P := ⟨hx, by norm_num⟩
    exact (hfval ⟨(x, 1), hxP⟩).trans (h1 ⟨x, hx⟩)
  have hfQ0 : IsPiecewiseAffineOn f Q0 :=
    (piecewiseAffine_fst hS hT0 ha).congr (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht0 : t = 0 := mem_singleton_iff.mp ht
      subst t
      exact hf0 x hx)
  have hfQ1 : IsPiecewiseAffineOn f Q1 :=
    (piecewiseAffine_fst hS hT1 hb).congr (by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      have ht1 : t = 1 := mem_singleton_iff.mp ht
      subst t
      exact hf1 x hx)
  have hQP : Q0 ∪ Q1 ⊆ P := by
    rintro ⟨x, t⟩ (⟨hx, ht⟩ | ⟨hx, ht⟩)
    · have ht0 : t = 0 := mem_singleton_iff.mp ht
      exact ⟨hx, by rw [ht0]; norm_num⟩
    · have ht1 : t = 1 := mem_singleton_iff.mp ht
      exact ⟨hx, by rw [ht1]; norm_num⟩
  obtain ⟨G, hG, hGeq, hGmap⟩ :=
    exists_piecewiseAffine_mapsTo_open_eqOn hP (hQ0.union hQ1) hQP hP.isCompact hf
      (hfQ0.union_of_isClosed hfQ1 hQ0.isClosed hQ1.isClosed) hU hfmap
  refine ⟨G, hG, hGmap, ?_, ?_⟩
  · intro x hx
    have hxQ : (x, (0 : ℝ)) ∈ Q0 ∪ Q1 := Or.inl ⟨hx, by simp⟩
    exact (hGeq hxQ).trans (hf0 x hx)
  · intro x hx
    have hxQ : (x, (1 : ℝ)) ∈ Q0 ∪ Q1 := Or.inr ⟨hx, by simp⟩
    exact (hGeq hxQ).trans (hf1 x hx)

end RauzyN4.RelativeOpenPLApproximation
