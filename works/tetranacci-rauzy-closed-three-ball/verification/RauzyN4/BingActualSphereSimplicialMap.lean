import RauzyN4.BingR148PullbackFaces
import RauzyN4.BingOriginalSphereRetraction
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialApproximation
import Mathlib.Topology.Homotopy.Affine

noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingActualSphereSimplicialMap
open BingOriginalSphereRetraction BingOriginalFineSideFaces BingR148PullbackFaces

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Coordinates in the *specified* subdivided parameter sphere. -/
def targetCoordinates {X : Type*} [TopologicalSpace X] (A : AdjacentFaces)
    (g : C(X, S2)) : C(X, A.R.space) :=
  (⟨(parameter A.R A.subdivision).symm, (parameter A.R A.subdivision).symm.continuous⟩ :
    C(S2, A.R.space)).comp g

/-- One finite vertex assignment on the actual inner sphere, subordinate pointwise to the smallest
target simplex carrying the input label. Source and target simplices may have different dimensions. -/
structure Approximation {δ : ℝ} (s : Stage δ) (A : AdjacentFaces) (g : C(s.P.space, S2)) where
  R : Geometry.SimplicialComplex ℝ E
  subdivision : IsSubdivision R s.P
  finiteFaces : R.faces.Finite
  φ : E → SourceSpace
  faces : ∀ u ∈ R.faces, u.image φ ∈ A.R.faces
  carrier : ∀ x : s.P.space, simplicialMap R φ x.val ∈
    convexHull ℝ ((carrierFace A.R ((targetCoordinates A g x).val) : Finset SourceSpace) : Set SourceSpace)

theorem exists_approximation {δ : ℝ} (s : Stage δ) (A : AdjacentFaces)
    (g : C(s.P.space, S2)) : Nonempty (Approximation s A g) := by
  let : Finite s.P.faces := s.finite_faces.to_subtype
  let : Finite A.R.faces := A.facesFinite.to_subtype
  let F := targetCoordinates A g
  let f (x : E) : SourceSpace := if hx : x ∈ s.P.space then (F ⟨x,hx⟩).val else 0
  have hfv (x : s.P.space) : f x.val = (F x).val := by simp only [f, dif_pos x.property]
  have hf : ContinuousOn f s.P.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : s.P.space.domRestrict f = fun x => (F x).val := funext hfv
    rw [hres]
    exact continuous_subtype_val.comp F.continuous
  have hfm : MapsTo f s.P.space A.R.space := by
    intro x hx
    rw [hfv ⟨x, hx⟩]
    exact (F ⟨x,hx⟩).property
  obtain ⟨R, φ, hR, hfin, hfaces, hcarrier⟩ :=
    exists_isSubdivision_simplicialApproximation s.P A.R hf hfm
  have him (u : Finset E) : @Finset.image E SourceSpace (Classical.decEq _) φ u = u.image φ :=
    congrArg (fun d : DecidableEq SourceSpace => @Finset.image E SourceSpace d φ u) (Subsingleton.elim _ _)
  exact ⟨⟨R, hR, hfin, φ, fun u hu => him u ▸ hfaces u hu, fun x => by
    simpa only [hfv x] using hcarrier x.val x.property⟩⟩

namespace Approximation
variable {δ : ℝ} {s : Stage δ} {A : AdjacentFaces} {g : C(s.P.space, S2)}
variable (D : Approximation s A g)

theorem finiteVertices : D.R.vertices.Finite ∧ A.R.vertices.Finite :=
  ⟨Set.Finite.preimage Finset.singleton_injective.injOn D.finiteFaces,
    Set.Finite.preimage Finset.singleton_injective.injOn A.facesFinite⟩

def vertexMap (v : D.R.vertices) : A.R.vertices :=
  ⟨D.φ v, by
    have hv := D.faces {v.val} v.property
    change {D.φ v.val} ∈ A.R.faces
    simpa only [Finset.image_singleton] using hv⟩

theorem vertexMap_finite_range : (range D.vertexMap).Finite := by
  let : Finite D.R.vertices := D.finiteVertices.1.to_subtype
  exact Set.finite_range _

/-- The interpolated coordinates of every point of the original inner sphere. -/
def Q : C(s.P.space, A.R.space) where
  toFun x := ⟨simplicialMap D.R D.φ x.val,
    A.R.convexHull_subset_space (carrierFace_mem (targetCoordinates A g x).property) (D.carrier x)⟩
  continuous_toFun := by
    let : Finite D.R.faces := D.finiteFaces.to_subtype
    have hh : ContinuousOn (simplicialMap D.R D.φ) s.P.space := by
      rw [← D.subdivision.space_eq]
      exact (isPiecewiseAffineOn_simplicialMap _ _).continuousOn
    exact hh.domRestrict.subtype_mk _

def q : C(s.P.space, S2) :=
  (⟨parameter A.R A.subdivision, (parameter A.R A.subdivision).continuous⟩ :
    C(A.R.space, S2)).comp D.Q

/-- A label already lying on a closed target simplex retains that particular simplex. -/
theorem q_preserves_trace (x : s.P.space) (t : A.R.faces) (hx : g x ∈ A.trace t) :
    D.q x ∈ A.trace t := by
  let b := targetCoordinates A g x
  have heq : parameter A.R A.subdivision b = g x := (parameter A.R A.subdivision).apply_symm_apply _
  have hb : b.val ∈ convexHull ℝ (t.val : Set SourceSpace) :=
    (A.mem_trace_iff t b).mp (heq.symm ▸ hx)
  exact (A.mem_trace_iff t (D.Q x)).mpr
    (convexHull_mono (Finset.coe_subset.mpr (carrierFace_subset b.property t.property hb)) (D.carrier x))

/-- The interpolation in target barycentric coordinates stays in the label's carrier. -/
theorem coordTrack_carrier (t : unitInterval) (x : s.P.space) :
    AffineMap.lineMap (targetCoordinates A g x).val (D.Q x).val (t : ℝ) ∈
      convexHull ℝ ((carrierFace A.R ((targetCoordinates A g x).val) : Finset SourceSpace) : Set SourceSpace) :=
  (convex_convexHull ℝ _).lineMap_mem
    (mem_convexHull_carrierFace (targetCoordinates A g x).property) (D.carrier x) t.property

def coordTrack : C(unitInterval × s.P.space, A.R.space) where
  toFun z := ⟨AffineMap.lineMap (targetCoordinates A g z.2).val (D.Q z.2).val (z.1 : ℝ),
    A.R.convexHull_subset_space (carrierFace_mem (targetCoordinates A g z.2).property)
      (D.coordTrack_carrier z.1 z.2)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    have ht : Continuous (fun z : unitInterval × s.P.space => (z.1 : ℝ)) :=
      continuous_subtype_val.comp continuous_fst
    have hF := continuous_subtype_val.comp ((targetCoordinates A g).continuous.comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × s.P.space → s.P.space)))
    have hQ := continuous_subtype_val.comp (D.Q.continuous.comp
      (continuous_snd : Continuous (Prod.snd : unitInterval × s.P.space → s.P.space)))
    exact ((continuous_const.sub ht).smul hF).add (ht.smul hQ)

/-- A carrier-respecting homotopy from the same original label to its finite simplicial model. -/
def comparison : g.Homotopy D.q where
  toContinuousMap := (⟨parameter A.R A.subdivision, (parameter A.R A.subdivision).continuous⟩ :
    C(A.R.space, S2)).comp D.coordTrack
  map_zero_left x := by
    change parameter A.R A.subdivision (D.coordTrack (0,x)) = g x
    have hh : D.coordTrack (0,x) = targetCoordinates A g x := by
      apply Subtype.ext
      change AffineMap.lineMap _ _ (0 : ℝ) = _
      simp
    rw [hh]
    exact (parameter A.R A.subdivision).apply_symm_apply _
  map_one_left x := by
    change parameter A.R A.subdivision (D.coordTrack (1,x)) = parameter A.R A.subdivision (D.Q x)
    congr 1
    apply Subtype.ext
    change AffineMap.lineMap _ _ (1 : ℝ) = _
    simp

theorem comparison_near {ε : ℝ} (hmesh : ∀ (u : A.R.faces) (x y : A.R.space),
    x.val ∈ convexHull ℝ (u.val : Set SourceSpace) → y.val ∈ convexHull ℝ (u.val : Set SourceSpace) →
    dist (e (parameter A.R A.subdivision x)) (e (parameter A.R A.subdivision y)) < ε)
    (t : unitInterval) (x : s.P.space) : dist (e (D.comparison (t,x))) (e (g x)) < ε := by
  let b := targetCoordinates A g x
  have hb : parameter A.R A.subdivision b = g x := (parameter A.R A.subdivision).apply_symm_apply _
  exact hb ▸ hmesh ⟨carrierFace A.R b.val, carrierFace_mem b.property⟩ (D.coordTrack (t,x)) b
    (D.coordTrack_carrier t x) (mem_convexHull_carrierFace b.property)

end Approximation

/-- Both the finite vertex map and its physical error relative to the fixed ambient retraction are
obtained for any stage. The two distinguished faces are returned in that very target subdivision. -/
theorem exists_retraction_approximation {δ ε : ℝ} (s : Stage δ) (hε : 0 < ε) :
    ∃ (A : AdjacentFaces) (D : Approximation s A s.label),
      (∀ u ∈ A.R.faces, diam (convexHull ℝ (u : Set SourceSpace)) < ε) ∧
      (∀ (t : unitInterval) (x : s.P.space),
        dist (e (D.comparison (t,x))) (s.retract ⟨x.val, s.sphere_subset x.property⟩) < ε) ∧
      ∀ x : s.P.space, dist (e (D.q x)) (s.retract ⟨x.val,s.sphere_subset x.property⟩) < ε := by
  obtain ⟨A, hmesh, hphysical⟩ := exists_adjacent_faces hε
  obtain ⟨D⟩ := exists_approximation s A s.label
  have H (t : unitInterval) (x : s.P.space) :
      dist (e (D.comparison (t,x))) (s.retract ⟨x.val,s.sphere_subset x.property⟩) < ε :=
    D.comparison_near hphysical t x
  exact ⟨A, D, hmesh, H, fun x => by simpa only [ContinuousMap.Homotopy.apply_one] using H 1 x⟩

end RauzyN4.BingActualSphereSimplicialMap
