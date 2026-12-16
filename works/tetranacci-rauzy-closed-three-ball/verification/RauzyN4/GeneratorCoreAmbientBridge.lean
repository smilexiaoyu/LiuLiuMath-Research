import RauzyN4.HandleReconstructionCertified

/-! The existing n4 generator core, transported through the actual stable chart.
This module pays ambient surjectivity from the already constructed core. The
coordinate map is the literal inclusion, checked on original based loops. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.GeneratorCoreAmbientBridge

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

section Homeomorphism

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Surjectivity of the literal inclusion is preserved by the actual ambient
homeomorphism. The square is checked on representatives of original loops. -/
theorem inclusion_pi1_surjective_image
    (e : X ≃ₜ Y) {S U : Set X} (hSU : S ⊆ U) (x : S)
    (hs : Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion hSU) x)) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (Set.image_mono hSU)) ((e.image S) x)) := by
  let f : C(S, U) := ContinuousMap.inclusion hSU
  let f' : C(e '' S, e '' U) := ContinuousMap.inclusion (Set.image_mono hSU)
  let es : C(S, e '' S) := ⟨e.image S, (e.image S).continuous⟩
  let eu : C(U, e '' U) := ⟨e.image U, (e.image U).continuous⟩
  have hu : Function.Surjective (FundamentalGroup.map eu (f x)) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      (e.image U).symm.toHomotopyEquiv eu
      (fun z => (e.image U).symm_apply_apply z) (f x)).2
  have naturality (a : FundamentalGroup S x) :
      FundamentalGroup.map f' (es x) (FundamentalGroup.map es x a) =
        FundamentalGroup.map eu (f x) (FundamentalGroup.map f x a) := by
    obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective a
    change Path.Homotopic.Quotient.mk ((p.map es.continuous).map f'.continuous) =
      Path.Homotopic.Quotient.mk ((p.map f.continuous).map eu.continuous)
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    rfl
  intro g
  obtain ⟨a, ha⟩ := hu g
  obtain ⟨z, hz⟩ := hs a
  refine ⟨FundamentalGroup.map es x z, ?_⟩
  calc
    FundamentalGroup.map f' (es x) (FundamentalGroup.map es x z) =
        FundamentalGroup.map eu (f x) (FundamentalGroup.map f x z) := naturality z
    _ = FundamentalGroup.map eu (f x) a := congrArg (FundamentalGroup.map eu (f x)) hz
    _ = g := ha

end Homeomorphism

/-- Surjectivity moves along an actual source path. Both the source and target
change-basepoint maps use that same path and its actual image. -/
theorem surjective_map_at_path_target
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} (q : Path x y)
    (hs : Function.Surjective (FundamentalGroup.map f x)) :
    Function.Surjective (FundamentalGroup.map f y) := by
  let A := fundamentalGroupChangeBasepoint q
  let B := fundamentalGroupChangeBasepoint (q.map f.continuous)
  intro g
  obtain ⟨a, ha⟩ := hs (B g)
  refine ⟨A.symm a, ?_⟩
  apply B.injective
  change B (FundamentalGroup.map f y (A.symm a)) = B g
  rw [fundamentalGroupChangeBasepoint_map]
  change FundamentalGroup.map f x (A (A.symm a)) = B g
  rw [A.apply_symm_apply]
  exact ha

open RelativeSurfaceGeometry OrdinaryPLCore

theorem stableChart_image_plCarrier
    (N : Geometry.SimplicialComplex ℝ R3Coordinates) :
    stableChart '' plCarrier N = N.space := by
  ext y
  simp [plCarrier]

variable {U : Set stablePlane} {b : U}

def coordinateInside (C : GeneratorCore U b) : C.complex.space ⊆ stableChart '' U := by
  rw [← stableChart_image_plCarrier C.complex]
  exact Set.image_mono C.inside

def coordinateBase (C : GeneratorCore U b) : C.complex.space :=
  ⟨stableChart b.val, by
    rw [← stableChart_image_plCarrier C.complex]
    exact ⟨b.val, C.base_mem, rfl⟩⟩

/-- The given actual generator core already supplies surjectivity in the
coordinates used by the proper-disk and handle theorems. No new ambient
surjectivity premise is requested. -/
theorem coordinate_generates (C : GeneratorCore U b) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (coordinateInside C)) (coordinateBase C)) := by
  have h := inclusion_pi1_surjective_image stableChart C.inside
    (⟨b.val, C.base_mem⟩ : plCarrier C.complex) C.generates
  have transport (S : Set R3Coordinates) (hSU : S ⊆ stableChart '' U)
      (hx : stableChart b.val ∈ S) (hS : S = C.complex.space)
      (hs : Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion hSU) ⟨stableChart b.val, hx⟩)) :
      Function.Surjective (FundamentalGroup.map
        (ContinuousMap.inclusion (coordinateInside C)) (coordinateBase C)) := by
    subst S
    exact hs
  exact transport _ (Set.image_mono C.inside) _
    (stableChart_image_plCarrier C.complex) h

/-- The same concrete core is connected in the coordinates consumed by the
compression theorem. -/
theorem coordinate_connected (C : GeneratorCore U b) :
    IsConnected C.complex.space := by
  have h := C.connected.image stableChart stableChart.continuous.continuousOn
  rwa [stableChart_image_plCarrier C.complex] at h

/-- Any selected actual cut-component basepoint may be used. The original
core anchor need not survive a particular proper-disk cut. -/
theorem coordinate_generates_at (C : GeneratorCore U b)
    (x : C.complex.space) :
    Function.Surjective (FundamentalGroup.map
      (ContinuousMap.inclusion (coordinateInside C)) x) := by
  letI : Finite C.complex.faces := C.finite_faces.to_subtype
  letI : LocallyPathConnectedSpace C.complex.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex C.complex
  letI : ConnectedSpace C.complex.space :=
    isConnected_iff_connectedSpace.mp (coordinate_connected C)
  letI : PathConnectedSpace C.complex.space :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  exact surjective_map_at_path_target (ContinuousMap.inclusion (coordinateInside C))
    (PathConnectedSpace.somePath (coordinateBase C) x) (coordinate_generates C)

def chartImageToOriginal (U : Set stablePlane) : C(stableChart '' U, U) where
  toFun y := ⟨stableChart.symm y.val, by
    obtain ⟨z, hz, he⟩ := y.property
    simpa only [← he, stableChart.symm_apply_apply] using hz⟩
  continuous_toFun :=
    (stableChart.symm.continuous.comp continuous_subtype_val).subtype_mk _

/-- The map back to the original captured U is the actual chart inverse on
the original coordinate core. -/
def coreToOriginal (C : GeneratorCore U b) : C(C.complex.space, U) :=
  (chartImageToOriginal U).comp (ContinuousMap.inclusion (coordinateInside C))

theorem coreToOriginal_apply (C : GeneratorCore U b) (x : C.complex.space) :
    (coreToOriginal C x).val = stableChart.symm x.val := rfl

/-- Full generation in the original U, at any chosen actual core point.
The target is not an abstract isomorphic replacement group. -/
theorem original_generates_at (C : GeneratorCore U b) (x : C.complex.space) :
    Function.Surjective (FundamentalGroup.map (coreToOriginal C) x) := by
  let i : C(C.complex.space, stableChart '' U) :=
    ContinuousMap.inclusion (coordinateInside C)
  let j := chartImageToOriginal U
  have hi : Function.Surjective (FundamentalGroup.map i x) :=
    coordinate_generates_at C x
  have hj : Function.Surjective (FundamentalGroup.map j (i x)) :=
    (bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      (stableChart.image U).toHomotopyEquiv j
      (fun z => Subtype.ext (stableChart.apply_symm_apply z.val)) (i x)).2
  have hcomp : (FundamentalGroup.map j (i x)).comp (FundamentalGroup.map i x) =
      FundamentalGroup.map (coreToOriginal C) x := by
    ext z
    exact Path.Homotopic.Quotient.map_comp.symm
  rw [← hcomp]
  exact hj.comp hi

/-- A concrete path from the fixed original anchor to any selected source
point. The path is produced inside the original core, then mapped by the
actual chart inverse, so later stages need no independently supplied path. -/
def originalAnchorPath (C : GeneratorCore U b) (x : C.complex.space) :
    Path b (coreToOriginal C x) := by
  letI : Finite C.complex.faces := C.finite_faces.to_subtype
  letI : LocallyPathConnectedSpace C.complex.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex C.complex
  letI : ConnectedSpace C.complex.space :=
    isConnected_iff_connectedSpace.mp (coordinate_connected C)
  letI : PathConnectedSpace C.complex.space :=
    PathConnectedSpace.of_locallyPathConnectedSpace
  let q : Path (coordinateBase C) x := PathConnectedSpace.somePath _ _
  exact {
    toFun := fun t => coreToOriginal C (q t)
    continuous_toFun := (coreToOriginal C).continuous.comp q.continuous
    source' := by
      rw [q.source]
      apply Subtype.ext
      exact stableChart.symm_apply_apply b.val
    target' := congrArg (coreToOriginal C) q.target }

end RauzyN4.GeneratorCoreAmbientBridge
