import RauzyN4.RelativeAnnulusBoundaryTrace
import RauzyN4.RelativeAnnulusLevelEssential
import RauzyN4.RelativeAnnulusCutIntersection
import RauzyN4.AnnulusInnerBand
import RauzyN4.AnnulusBandComplement

/-!
The actual cut made around a proper embedded annulus has two actual
annular seam pieces.  All coordinates, finite trace complexes,
essential-circle facts and literal carrier equalities are produced
internally from the same constructed cut.  This is a surface/seam
theorem; it does not identify the three-dimensional neighborhood as
a product.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativeAnnulusSeam

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

/-- Actual coordinates constructed on the trace and the re-gluing
seam.  `complementMap` supplies one single transverse arc through
the first seam, the second trace and the second seam. -/
structure Coordinates
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U) where
  trace0 : Geometry.SimplicialComplex ℝ E
  trace1 : Geometry.SimplicialComplex ℝ E
  complement : Geometry.SimplicialComplex ℝ E
  finite_trace0 : trace0.faces.Finite
  finite_trace1 : trace1.faces.Finite
  finite_complement : complement.faces.Finite
  trace0_manifold : IsCombinatorialManifoldWithBoundary 2 trace0
  trace1_manifold : IsCombinatorialManifoldWithBoundary 2 trace1
  complement_manifold : IsCombinatorialManifoldWithBoundary 2 complement
  complement_connected : IsConnected complement.space
  trace0Map : (Fin 3 → ℝ) × ℝ → E
  trace1Map : (Fin 3 → ℝ) × ℝ → E
  complementMap : (Fin 3 → ℝ) × ℝ → E
  seam0Map : (Fin 3 → ℝ) × ℝ → E
  seam1Map : (Fin 3 → ℝ) × ℝ → E
  core0Level : ℝ
  core1Level : ℝ
  lowerLevel : ℝ
  upperLevel : ℝ
  trace0_product : IsPLHomeomorphOn trace0Map Cylinder trace0.space
  trace1_product : IsPLHomeomorphOn trace1Map Cylinder trace1.space
  complement_product : IsPLHomeomorphOn complementMap Cylinder complement.space
  trace_disjoint : Disjoint trace0.space trace1.space
  trace_union : C.boundaryTrace.space = trace0.space ∪ trace1.space
  trace0_boundary : trace0.space ⊆
    (boundaryComplex 3 C.neighborhood).space ∩ (boundaryComplex 3 N).space
  trace1_boundary : trace1.space ⊆
    (boundaryComplex 3 C.neighborhood).space ∩ (boundaryComplex 3 N).space
  core0Level_mem : core0Level ∈ Ioo (0 : ℝ) 1
  core1Level_mem : core1Level ∈ Ioo (0 : ℝ) 1
  core0_eq : trace0Map '' (Circle ×ˢ {core0Level}) = f '' (Circle ×ˢ {(0 : ℝ)})
  core1_eq : trace1Map '' (Circle ×ˢ {core1Level}) = f '' (Circle ×ˢ {(1 : ℝ)})
  complement_space : complement.space =
    closure ((boundaryComplex 3 C.neighborhood).space \ trace0.space)
  complement_cover : trace0.space ∪ complement.space = (boundaryComplex 3 C.neighborhood).space
  complement_meet : trace0.space ∩ complement.space =
    complementMap '' (Circle ×ˢ {(0 : ℝ)}) ∪ complementMap '' (Circle ×ˢ {(1 : ℝ)})
  complement_lower : complementMap '' (Circle ×ˢ {(0 : ℝ)}) =
    trace0Map '' (Circle ×ˢ {(0 : ℝ)})
  complement_upper : complementMap '' (Circle ×ˢ {(1 : ℝ)}) =
    trace0Map '' (Circle ×ˢ {(1 : ℝ)})
  lower_pos : 0 < lowerLevel
  levels_lt : lowerLevel < upperLevel
  upper_lt_one : upperLevel < 1
  trace1_band : trace1.space = complementMap '' (Circle ×ˢ Icc lowerLevel upperLevel)
  trace1_boundary_levels : (boundaryComplex 2 trace1).space =
    complementMap '' (Circle ×ˢ {lowerLevel}) ∪ complementMap '' (Circle ×ˢ {upperLevel})
  seam0_product : IsPLHomeomorphOn seam0Map Cylinder
    (complementMap '' (Circle ×ˢ Icc (0 : ℝ) lowerLevel))
  seam1_product : IsPLHomeomorphOn seam1Map Cylinder
    (complementMap '' (Circle ×ˢ Icc upperLevel (1 : ℝ)))
  seam_eq : C.neighborhood.space ∩ C.remainder.space =
    complementMap '' (Circle ×ˢ Icc (0 : ℝ) lowerLevel) ∪
      complementMap '' (Circle ×ˢ Icc upperLevel (1 : ℝ))
  seam_disjoint : Disjoint (complementMap '' (Circle ×ˢ Icc (0 : ℝ) lowerLevel))
    (complementMap '' (Circle ×ˢ Icc upperLevel (1 : ℝ)))
  seam0_trace0 : (complementMap '' (Circle ×ˢ Icc (0 : ℝ) lowerLevel)) ∩ trace0.space =
    complementMap '' (Circle ×ˢ {(0 : ℝ)})
  seam1_trace0 : (complementMap '' (Circle ×ˢ Icc upperLevel (1 : ℝ))) ∩ trace0.space =
    complementMap '' (Circle ×ˢ {(1 : ℝ)})
  seam0_trace1 : (complementMap '' (Circle ×ˢ Icc (0 : ℝ) lowerLevel)) ∩ trace1.space =
    complementMap '' (Circle ×ˢ {lowerLevel})
  seam1_trace1 : (complementMap '' (Circle ×ˢ Icc upperLevel (1 : ℝ))) ∩ trace1.space =
    complementMap '' (Circle ×ˢ {upperLevel})
  seam0_endpoints : ∀ z ∈ Circle,
    seam0Map (z, 0) = complementMap (z, 0) ∧
      seam0Map (z, 1) = complementMap (z, lowerLevel)
  seam1_endpoints : ∀ z ∈ Circle,
    seam1Map (z, 0) = complementMap (z, upperLevel) ∧
      seam1Map (z, 1) = complementMap (z, 1)

/-- Construct all actual seam data from the proper annulus and its
actual cut.  Essentiality of all trace circles is paid internally by
the actual deformation retraction to the original annulus. -/
theorem exists_coordinates
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    Nonempty (Coordinates C) := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  let B := boundaryComplex 3 C.neighborhood
  letI : Finite B.faces := (boundaryComplex_faces_finite 3 C.neighborhood).to_subtype
  obtain ⟨hB, hBc, hBo, hBχ⟩ :=
    RelativeAnnulusCutBoundary.actual_boundary_connected_orientable_euler_zero N hN hNor C hf hproper
  obtain ⟨Q₀, Q₁, hQ₀fin, hQ₁fin, hQ₀, hQ₁, hdis, hunion, hQ₀bd, hQ₁bd,
    φ₀, φ₁, s₀, s₁, hφ₀, hφ₁, hs₀, hs₁, hcore₀, hcore₁⟩ :=
    RelativeAnnulusBoundaryTrace.exists_two_actual_annular_traces N hN hNor C hf hproper
  letI : Finite Q₀.faces := hQ₀fin.to_subtype
  letI : Finite Q₁.faces := hQ₁fin.to_subtype
  have hBW : B.space ⊆ C.neighborhood.space := boundaryComplex_space_subset 3 C.neighborhood
  have hQ₁W : Q₁.space ⊆ C.neighborhood.space := fun _ hx => hBW (hQ₁bd hx).1
  have hess₀ : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ B.space ∧
        r '' stdSimplexBoundary 2 = f '' (Circle ×ˢ {(0 : ℝ)}) :=
    RelativeAnnulusCutBoundary.level_does_not_bound_disk_in_neighborhood_boundary C hf
      ⟨le_rfl, zero_le_one⟩
  have hess₁ : ∀ t ∈ ({0, 1} : Set ℝ),
      ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ B.space ∧
          r '' stdSimplexBoundary 2 = φ₁ '' (Circle ×ˢ {t}) := by
    intro t ht
    rcases ht with rfl | rfl
    · exact RelativeAnnulusLevelEssential.trace_level_does_not_bound_disk C hf hφ₁ hQ₁W
        ⟨s₁, hs₁.1.le, hs₁.2.le⟩ ⟨1, zero_le_one, le_rfl⟩
        ⟨0, le_rfl, zero_le_one⟩ hcore₁ hBW
    · exact RelativeAnnulusLevelEssential.trace_level_does_not_bound_disk C hf hφ₁ hQ₁W
        ⟨s₁, hs₁.1.le, hs₁.2.le⟩ ⟨1, zero_le_one, le_rfl⟩
        ⟨1, zero_le_one, le_rfl⟩ hcore₁ hBW
  obtain ⟨R, hRfin, g, a, b, hR, hRc, hRsp, hg, hg0, hg1, hmeet, hcover,
    ha, hab, hb, hband, hQ₁boundary, _⟩ :=
    AnnulusInnerBand.exists_actual_middle_band B Q₁ hB hBc hBo hBχ hφ₀ hφ₁
      (fun _ hx => (hQ₀bd hx).1) (fun _ hx => (hQ₁bd hx).1) hdis
      hs₀ hcore₀ hess₀ hess₁
  letI : Finite R.faces := hRfin.to_subtype
  obtain ⟨k₀, k₁, hk₀, hk₁, hclosedSeam, hseamdis, hS₀Q₀, hS₁Q₀, hS₀Q₁, hS₁Q₁,
    hk₀ends, hk₁ends⟩ :=
    AnnulusBandComplement.exists_two_actual_outer_annuli hg hmeet hcover ha hab hb hband
  have hdiff : B.space \ (Q₀.space ∪ Q₁.space) = B.space \ (boundaryComplex 3 N).space := by
    rw [← hunion]
    apply Subset.antisymm
    · rintro x ⟨hxB, hxQ⟩
      exact ⟨hxB, fun hxN => hxQ (C.boundary_trace.subset ⟨hBW hxB, hxN⟩)⟩
    · rintro x ⟨hxB, hxN⟩
      exact ⟨hxB, fun hxQ => hxN (C.boundary_trace.symm.subset hxQ).2⟩
  have hseam : C.neighborhood.space ∩ C.remainder.space =
      g '' (Circle ×ˢ Icc (0 : ℝ) a) ∪ g '' (Circle ×ˢ Icc b (1 : ℝ)) := by
    rw [RelativeAnnulusCutIntersection.actual_seam_eq N hN C, ← hdiff]
    exact hclosedSeam
  exact ⟨{
    trace0 := Q₀
    trace1 := Q₁
    complement := R
    finite_trace0 := hQ₀fin
    finite_trace1 := hQ₁fin
    finite_complement := hRfin
    trace0_manifold := hQ₀
    trace1_manifold := hQ₁
    complement_manifold := hR
    complement_connected := hRc
    trace0Map := φ₀
    trace1Map := φ₁
    complementMap := g
    seam0Map := k₀
    seam1Map := k₁
    core0Level := s₀
    core1Level := s₁
    lowerLevel := a
    upperLevel := b
    trace0_product := hφ₀
    trace1_product := hφ₁
    complement_product := hg
    trace_disjoint := hdis
    trace_union := hunion
    trace0_boundary := hQ₀bd
    trace1_boundary := hQ₁bd
    core0Level_mem := hs₀
    core1Level_mem := hs₁
    core0_eq := hcore₀
    core1_eq := hcore₁
    complement_space := hRsp
    complement_cover := hcover
    complement_meet := hmeet
    complement_lower := hg0
    complement_upper := hg1
    lower_pos := ha
    levels_lt := hab
    upper_lt_one := hb
    trace1_band := hband
    trace1_boundary_levels := hQ₁boundary
    seam0_product := hk₀
    seam1_product := hk₁
    seam_eq := hseam
    seam_disjoint := hseamdis
    seam0_trace0 := hS₀Q₀
    seam1_trace0 := hS₁Q₀
    seam0_trace1 := hS₀Q₁
    seam1_trace1 := hS₁Q₁
    seam0_endpoints := hk₀ends
    seam1_endpoints := hk₁ends
  }⟩

theorem Coordinates.crossing_arc
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    (S : Coordinates C) {z : Fin 3 → ℝ} (hz : z ∈ Circle) :
    IsPLHomeomorphOn (fun t : ℝ => S.complementMap (z, t)) (Icc (0 : ℝ) 1)
      ((fun t : ℝ => S.complementMap (z, t)) '' Icc (0 : ℝ) 1) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, S.complementMap (z, t) ∈ S.trace0.space ↔ t = 0 ∨ t = 1) :=
  AnnulusBandComplement.actual_crossing_arc S.complement_product S.complement_meet hz

/-- The transverse arc's endpoints have the prescribed actual zero
and one heights in the first trace coordinates. -/
theorem Coordinates.crossing_endpoint_heights
    {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
    {f : (Fin 3 → ℝ) × ℝ → E}
    {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
    (S : Coordinates C) {z : Fin 3 → ℝ} (hz : z ∈ Circle) :
    (Function.invFunOn S.trace0Map Cylinder (S.complementMap (z, 0))).2 = 0 ∧
    (Function.invFunOn S.trace0Map Cylinder (S.complementMap (z, 1))).2 = 1 := by
  constructor
  · obtain ⟨p, hp, hpg⟩ := S.complement_lower.subset ⟨(z, 0), ⟨hz, rfl⟩, rfl⟩
    have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
    rw [← hpg, S.trace0_product.bijOn.invOn_invFunOn.1 hpC]
    exact hp.2
  · obtain ⟨p, hp, hpg⟩ := S.complement_upper.subset ⟨(z, 1), ⟨hz, rfl⟩, rfl⟩
    have hpC : p ∈ Cylinder := ⟨hp.1, hp.2.symm ▸ ⟨zero_le_one, le_rfl⟩⟩
    rw [← hpg, S.trace0_product.bijOn.invOn_invFunOn.1 hpC]
    exact hp.2

end RauzyN4.RelativeAnnulusSeam
