import RauzyN4.AnnularBettiCover
import RauzyN4.AnnularLiftRelativeGeometry
import RauzyN4.RelativePLImageNeighborhood
import RauzyN4.RelativeImageCoverComplexity

/-!
One actual annular tower step.  A high first mod-two Betti number
internally produces a connected geometric double cover, a proper
simplicial annulus with the same source and clean late collar, and a
strictly smaller finite vertex-collision complexity.
-/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.PiecewiseLinear.NormalSystem

namespace RauzyN4.AnnularCoverStep

open AnnularLiftRelativeGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance coverEuclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

local instance finiteCocycleCoveringVertex
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

local instance finiteNeighborhoodFaces
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K B : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K B) :
    Finite T.complex.faces := T.finite_faces.to_subtype

theorem exists_strict_relative_cover_step
    {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hBK : B.faces ⊆ K.faces)
    (T : DerivedNeighborhoodTriangulation K B)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (A : Geometry.SimplicialComplex ℝ (F × ℝ)) [Finite A.faces]
    (hAconn : IsConnected A.space) (φ : F × ℝ → E)
    (R : SimplicialAnnulusData T.complex J A φ)
    (hfaces : ∀ s ∈ A.faces, s.image φ ∈ B.faces)
    (himage : B.space = simplicialMap A φ '' A.space)
    (hbetti : 2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of T.complex.space) 1) :
    ∃ ε : SimplicialBoolCocycle T.complex,
      ¬ ε.IsCoboundary ∧
      let p := ε.toBoolCocycle.toFiberBundleCore.proj
      let L := coveringComplex T.complex p
      L.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 L ∧ IsConnected L.space ∧
      IsCoveringMap ((coveringBaseMap_mapsTo T.complex p).restrict
        (coveringBaseMap T.complex p) L.space T.complex.space) ∧
      (∀ y : T.complex.space,
        (((coveringBaseMap_mapsTo T.complex p).restrict
          (coveringBaseMap T.complex p) L.space T.complex.space) ⁻¹' {y}).encard = 2) ∧
      ∃ (ψ : F × ℝ → EuclideanSpace ℝ (Fin (Nat.card (coveringVertex T.complex p))))
        (R' : SimplicialAnnulusData L J A ψ),
        EqOn (coveringBaseMap T.complex p ∘ simplicialMap A ψ) (simplicialMap A φ) A.space ∧
        R'.cleanLevel = R.cleanLevel ∧ simplicialComplexity A ψ < simplicialComplexity A φ := by
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  have hN : IsCombinatorialManifoldWithBoundary 3 T.complex :=
    T.isCombinatorialManifoldWithBoundary hK
  have hconn : IsConnected T.complex.space :=
    RelativePLImageNeighborhood.connected_relative_neighborhood K B hBK T A φ himage hAconn
  let _ : ConnectedSpace T.complex.space := isConnected_iff_connectedSpace.mp hconn
  let e := AnnularCoverLift.cylinderParam A R.space_eq
  let f : C(A.space, T.complex.space) :=
    ⟨fun x => ⟨simplicialMap A φ x, simplicialMap_mapsTo A T.complex φ R.faces x.property⟩,
      (isPiecewiseAffineOn_simplicialMap A φ).continuousOn.domRestrict.subtype_mk _⟩
  let c : C(I × loopCircle, I × J.space) :=
    ⟨fun q => (q.1, R.sourceCircle q.2),
      continuous_fst.prodMk (R.sourceCircle.continuous.comp continuous_snd)⟩
  let H : C(I × loopCircle, T.complex.space) :=
    f.comp ((e : C(I × J.space, A.space)).comp c)
  obtain ⟨ε, hε, _, _, _, ell₀, _, _, _, hell₀⟩ :=
    AnnularBettiCover.exists_connected_double_cover_lifting_annulus T.complex hbetti H
  let p := ε.toBoolCocycle.toFiberBundleCore.proj
  let ell : C(J.space, ε.toBoolCocycle.toFiberBundleCore.TotalSpace) :=
    ell₀.comp (R.sourceCircle.symm : C(J.space, loopCircle))
  have hell (x : J.space) : (p (ell x) : E) =
      simplicialMap A φ (AnnularCoverLift.cylinderParam A R.space_eq (1, x)) := by
    have h := congrArg Subtype.val (hell₀ (R.sourceCircle.symm x))
    change (p (ell x) : E) = simplicialMap A φ
      (e (1, R.sourceCircle (R.sourceCircle.symm x))) at h
    rw [R.sourceCircle.apply_symm_apply] at h
    exact h
  obtain ⟨hLfin, hL, hLconn, hcover, _, hcard, ψ, R', hproj, hlevel, _⟩ :=
    exists_connected_double_cover_relative_annulus T.complex hN hconn ε hε J A φ R ell hell
  let L := coveringComplex T.complex p
  have hstrict : simplicialComplexity A ψ < simplicialComplexity A φ :=
    RelativeImageCoverComplexity.complexity_lt_of_connected_double_cover K B hBK T L A
      hAconn.nonempty φ ψ (coveringBaseMap T.complex p) hfaces himage
      (simplicialMap_mapsTo A L ψ R'.faces) (fun x hx => hproj hx)
      (coveringBaseMap_mapsTo T.complex p) hcover hcard hLconn.2
  exact ⟨ε, hε, hLfin, hL, hLconn, hcover, hcard, ψ, R', hproj, hlevel, hstrict⟩

end RauzyN4.AnnularCoverStep
