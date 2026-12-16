import RauzyN4.PinnedLoopCompatible
import Mathlib.Topology.Homotopy.Lifting

/-!
Covering homotopy lifting with the entire prescribed late boundary
lift fixed pointwise.  No simple-connectivity of the annular source is
used.  For a finite triangulation of an actual cylinder, the paid
finite-source lifting theorem then produces its actual simplicial lift.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCoverLift

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

/-- A covering lifts an actual whole annular homotopy once a continuous
lift of its late end is given; that late lift is preserved pointwise. -/
theorem exists_lift_fixed_late
    {S M Y : Type*} [TopologicalSpace S] [TopologicalSpace M] [TopologicalSpace Y]
    {p : Y → M} (hp : IsCoveringMap p) (H : C(I × S, M))
    (ell : C(S, Y)) (hell : ∀ x, p (ell x) = H (1, x)) :
    ∃ L : C(I × S, Y),
      (∀ q, p (L q) = H q) ∧ (∀ x, L (1, x) = ell x) := by
  let r : C(I × S, I × S) :=
    ⟨fun q => (unitInterval.symm q.1, q.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩
  have hrr (q : I × S) : r (r q) = q :=
    Prod.ext (unitInterval.symm_symm q.1) rfl
  let Hrev : C(I × S, M) := H.comp r
  have hzero : ∀ x, Hrev (0, x) = p (ell x) := by
    intro x
    change H (unitInterval.symm 0, x) = p (ell x)
    rw [unitInterval.symm_zero]
    exact (hell x).symm
  let Lrev : C(I × S, Y) := hp.liftHomotopy Hrev ell hzero
  have hproj (q : I × S) : p (Lrev q) = Hrev q :=
    congrFun (hp.liftHomotopy_lifts Hrev ell hzero) q
  refine ⟨Lrev.comp r, ?_, ?_⟩
  · intro q
    change p (Lrev (r q)) = H q
    rw [hproj]
    change H (r (r q)) = H q
    rw [hrr]
  · intro x
    change Lrev (unitInterval.symm 1, x) = ell x
    rw [unitInterval.symm_one]
    exact hp.liftHomotopy_zero Hrev ell hzero x

section FiniteCylinder

variable {E F X : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X]

/-- The literal parameter homeomorphism for a finite complex whose
carrier is the actual source cylinder.  No annulus equivalence is
requested from the caller. -/
def cylinderParam
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) {S : Set F}
    (hA : A.space = S ×ˢ Icc (0 : ℝ) 1) : I × S ≃ₜ A.space where
  toFun q := ⟨(q.2.val, q.1.val), hA.symm.subset ⟨q.2.property, q.1.property⟩⟩
  invFun x :=
    (⟨x.val.2, (hA.subset x.property).2⟩, ⟨x.val.1, (hA.subset x.property).1⟩)
  left_inv q := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)

/-- Actual simplicial lifting of a finite triangulated cylinder,
preserving its specified continuous late lift exactly.  The source is
not assumed to be a disk or simply connected. -/
theorem exists_simplicial_cylinder_lift_fixed_late
    (K : Geometry.SimplicialComplex ℝ E) (p : X → K.space)
    [Finite (coveringVertex K p)] (hp : IsCoveringMap p)
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    {S : Set F} (hA : A.space = S ×ˢ Icc (0 : ℝ) 1)
    (φ : F × ℝ → E) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    (ell : C(S, X))
    (hell : ∀ x : S, (p (ell x) : E) =
      simplicialMap A φ (cylinderParam A hA (1, x))) :
    ∃ (ψ : F × ℝ → EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p))))
      (hψ : ∀ s ∈ A.faces, s.image ψ ∈ (coveringComplex K p).faces),
      (∀ v ∈ A.vertices, coveringBaseVertex K p (ψ v) = φ v) ∧
      EqOn (coveringBaseMap K p ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
      ∀ x : S, coveringSpaceHomeomorph K p hp
        ⟨simplicialMap A ψ (cylinderParam A hA (1, x)),
          simplicialMap_mapsTo A (coveringComplex K p) ψ hψ
            (cylinderParam A hA (1, x)).property⟩ = ell x := by
  let e := cylinderParam A hA
  let f : C(A.space, K.space) :=
    ⟨fun x => ⟨simplicialMap A φ x, simplicialMap_mapsTo A K φ hφ x.property⟩,
      (isPiecewiseAffineOn_simplicialMap A φ).continuousOn.domRestrict.subtype_mk _⟩
  let H : C(I × S, K.space) := f.comp (e : C(I × S, A.space))
  have hseed : ∀ x, p (ell x) = H (1, x) := by
    intro x
    apply Subtype.ext
    exact hell x
  obtain ⟨L, hL, hLlate⟩ := exists_lift_fixed_late hp H ell hseed
  let g : C(A.space, X) := L.comp (e.symm : C(A.space, I × S))
  have hg : ∀ x : A.space, (p (g x) : E) = simplicialMap A φ x := by
    intro x
    have h := hL (e.symm x)
    change p (L (e.symm x)) = f (e (e.symm x)) at h
    rw [e.apply_symm_apply] at h
    exact congrArg Subtype.val h
  obtain ⟨ψ, hψ, hbase, hproj, hreal⟩ :=
    exists_simplicialMap_lift_of_continuousMap K p A φ hφ hp g hg
  refine ⟨ψ, hψ, hbase, hproj, ?_⟩
  intro x
  refine (hreal (e (1, x))).trans ?_
  change L (e.symm (e (1, x))) = ell x
  rw [e.symm_apply_apply]
  exact hLlate x

end FiniteCylinder

end RauzyN4.AnnularCoverLift
