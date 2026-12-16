import RauzyN4.AnnularLiftRelativeGeometry

/-!
The same source loop is null at one end of an actual annulus exactly
when it is null at the other end, after any continuous projection.
The proof uses free homotopy, so the two endpoint basepoints need not
coincide.  In particular the early non-null hypothesis is produced
from the specified late non-null loop rather than supplied separately.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularEndNontriviality

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Nullity of the image of the same based source loop is invariant
under an unbased homotopy of its target maps. -/
theorem mapped_loop_null_iff_of_homotopic
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    {f g : C(Y, X)} (h : f.Homotopic g) {b : Y} (q : Path b b) :
    (q.map f.continuous).Homotopic (Path.refl (f b)) ↔
      (q.map g.continuous).Homotopic (Path.refl (g b)) := by
  have hfree := h.comp (ContinuousMap.Homotopic.refl (pathToCircle q))
  rw [← pathToCircle_natural f b q, ← pathToCircle_natural g b q] at hfree
  constructor
  · intro hq
    exact (pathToCircle_nullhomotopic_iff (q.map g.continuous)).mp
      (FreeLoop.nullhomotopic_of_homotopic hfree
        ((pathToCircle_nullhomotopic_iff (q.map f.continuous)).mpr hq))
  · intro hq
    exact (pathToCircle_nullhomotopic_iff (q.map f.continuous)).mp
      (FreeLoop.nullhomotopic_of_homotopic hfree.symm
        ((pathToCircle_nullhomotopic_iff (q.map g.continuous)).mpr hq))

def endpoint {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (H : C(I × Y, X)) (t : I) : C(Y, X) :=
  ⟨fun y => H (t, y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩

/-- The homotopy is the given whole cylinder, not an additional witness. -/
theorem endpoints_homotopic
    {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (H : C(I × Y, X)) : (endpoint H 0).Homotopic (endpoint H 1) :=
  ⟨{
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl
  }⟩

section ActualSource

open AnnularLiftRelativeGeometry

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Geometry.SimplicialComplex ℝ E}
  {J : Geometry.SimplicialComplex ℝ F}
  {A : Geometry.SimplicialComplex ℝ (F × ℝ)} [Finite A.faces]
  {φ : F × ℝ → E}

/-- The map of the literal source cylinder into the literal target. -/
def actualCylinder (R : SimplicialAnnulusData K J A φ) : C(I × J.space, K.space) :=
  let f : C(A.space, K.space) :=
    ⟨fun x => ⟨simplicialMap A φ x, simplicialMap_mapsTo A K φ R.faces x.property⟩,
      (isPiecewiseAffineOn_simplicialMap A φ).continuousOn.domRestrict.subtype_mk _⟩
  f.comp (AnnularCoverLift.cylinderParam A R.space_eq : C(I × J.space, A.space))

def actualEnd (R : SimplicialAnnulusData K J A φ) (t : I) : C(J.space, K.space) :=
  endpoint (actualCylinder R) t

theorem actualEnd_val (R : SimplicialAnnulusData K J A φ) (t : I) (x : J.space) :
    (actualEnd R t x : E) = simplicialMap A φ ((x : F), (t : ℝ)) := rfl

/-- For a whole-source actual projection, early and late nullity are
equivalent.  No equality of their target basepoints is assumed. -/
theorem projected_end_loop_null_iff
    {X : Type*} [TopologicalSpace X]
    (R : SimplicialAnnulusData K J A φ) (P : C(K.space, X))
    {b : J.space} (q : Path b b) :
    (q.map (P.comp (actualEnd R 0)).continuous).Homotopic
        (Path.refl (P (actualEnd R 0 b))) ↔
      (q.map (P.comp (actualEnd R 1)).continuous).Homotopic
        (Path.refl (P (actualEnd R 1 b))) :=
  mapped_loop_null_iff_of_homotopic
    ((ContinuousMap.Homotopic.refl P).comp (endpoints_homotopic (actualCylinder R))) q

/-- The early non-null statement is internally obtained from the
specified late non-null loop after the same actual projection. -/
theorem projected_early_nonnull_of_late
    {X : Type*} [TopologicalSpace X]
    (R : SimplicialAnnulusData K J A φ) (P : C(K.space, X))
    {b : J.space} (q : Path b b)
    (hlate : ¬ (q.map (P.comp (actualEnd R 1)).continuous).Homotopic
      (Path.refl (P (actualEnd R 1 b)))) :
    ¬ (q.map (P.comp (actualEnd R 0)).continuous).Homotopic
      (Path.refl (P (actualEnd R 0 b))) :=
  fun hearly => hlate ((projected_end_loop_null_iff R P q).mp hearly)

/-- An actual PL projection restricted to its actual carrier. -/
def projectionMap
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {T : Set G}
    (π : E → G) (hπ : IsPiecewiseAffineOn π K.space)
    (hπT : MapsTo π K.space T) : C(K.space, T) :=
  ⟨fun x => ⟨π x, hπT x.property⟩, hπ.continuousOn.domRestrict.subtype_mk _⟩

/-- The form used for the actual PL projection produced by the tower. -/
theorem early_nonnull_of_late_of_pl_projection
    {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [TopologicalSpace X] {T : Set G}
    (R : SimplicialAnnulusData K J A φ)
    (π : E → G) (hπ : IsPiecewiseAffineOn π K.space)
    (hπT : MapsTo π K.space T) (f : C(T, X))
    {b : J.space} (q : Path b b)
    (hlate : ¬ (q.map ((f.comp (projectionMap π hπ hπT)).comp
      (actualEnd R 1)).continuous).Homotopic
        (Path.refl (f (projectionMap π hπ hπT (actualEnd R 1 b))))) :
    ¬ (q.map ((f.comp (projectionMap π hπ hπT)).comp
      (actualEnd R 0)).continuous).Homotopic
        (Path.refl (f (projectionMap π hπ hπT (actualEnd R 0 b)))) :=
  projected_early_nonnull_of_late R (f.comp (projectionMap π hπ hπT)) q hlate

end ActualSource
end RauzyN4.AnnularEndNontriviality
