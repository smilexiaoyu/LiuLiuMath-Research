import RauzyN4.AnnularTowerTermination

/-!
Actual marked boundary neighborhoods along an annular tower.  A
derived neighborhood has additional side boundary, so its whole
boundary must not be identified with the earlier boundary.  The
common boundary is proved to be a neighborhood of the actual end
trace, and actual covers pull such neighborhoods back.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularBoundaryBuffer

open AnnularLiftRelativeGeometry AnnularTowerTermination

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance ambientDecidableEq (E : Type) (n : ℕ) :
    DecidableEq (TowerAmbient E n) := Classical.decEq _

local instance euclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

local instance finiteNeighborhoodFaces
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K B : Geometry.SimplicialComplex ℝ G) (T : DerivedNeighborhoodTriangulation K B) :
    Finite T.complex.faces := T.finite_faces.to_subtype

local instance finiteCocycleCoveringVertex
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (K : Geometry.SimplicialComplex ℝ G) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

/-- For any actual derived-neighborhood realization, the previous
boundary is a relative neighborhood of the exact image end trace in
the new boundary.  The proof uses actual local coincidence of the two
three-manifold carriers. -/
theorem common_boundary_mem
    (K B : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hBK : B.faces ⊆ K.faces)
    (T : DerivedNeighborhoodTriangulation K B)
    {C V : Set E} (hCB : C ⊆ B.space)
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] C) :
    (boundaryComplex 3 K).space ∩ V ∈
      𝓝ˢ[(boundaryComplex 3 T.complex).space] C := by
  have hT := T.isCombinatorialManifoldWithBoundary hK
  have hTK : T.complex.space ⊆ K.space :=
    T.space_eq.subset.trans (derivedNeighborhood_space_subset K B)
  let O : Set E := (closure (K.space \ T.complex.space))ᶜ
  have hO : IsOpen O := isClosed_closure.isOpen_compl
  have hBO : B.space ⊆ O := by
    intro x hx hxcl
    have hnhds : T.complex.space ∈ 𝓝[K.space] x := by
      rw [T.space_eq]
      exact derivedNeighborhood_mem_nhdsWithin hBK hx
    obtain ⟨V, hV, hVT⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hnhds
    obtain ⟨y, hyV, hyK, hyT⟩ := mem_closure_iff_nhds.mp hxcl V hV
    exact hyT (hVT ⟨hyV, hyK⟩)
  have hOT : O ∩ K.space ⊆ T.complex.space := by
    rintro x ⟨hxO, hxK⟩
    by_contra hxT
    exact hxO (subset_closure ⟨hxK, hxT⟩)
  obtain ⟨U, hU, hCU, hUV⟩ := mem_nhdsSetWithin.mp hV
  refine mem_nhdsSetWithin.mpr ⟨O ∩ U, hO.inter hU,
    fun x hx => ⟨hBO (hCB hx), hCU hx⟩, ?_⟩
  rintro x ⟨⟨hxO, hxU⟩, hxB⟩
  have hxT : x ∈ T.complex.space := boundaryComplex_space_subset 3 T.complex hxB
  have hnhds : T.complex.space ∈ 𝓝[K.space] x :=
    Filter.mem_of_superset (inter_mem_nhdsWithin K.space (hO.mem_nhds hxO))
      (fun _ hx => hOT ⟨hx.2, hx.1⟩)
  have hxKbd : x ∈ (boundaryComplex 3 K).space :=
    (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin K T.complex hK hT
      hTK hxT hnhds).mp hxB
  exact ⟨hxKbd, hUV ⟨hxU, hxKbd⟩⟩

/-- Pull back a marked boundary neighborhood through the actual
geometric covering projection.  The upstairs trace is any actual
subset mapping to the downstairs trace. -/
theorem covering_boundary_mem
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {Y : Type*} [TopologicalSpace Y] (p : Y → K.space)
    [Finite (coveringVertex K p)] (hp : IsCoveringMap p)
    {C V : Set E} (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] C)
    {C' : Set (EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p))))}
    (hC' : C' ⊆ (coveringComplex K p).space ∩ (coveringBaseMap K p) ⁻¹' C) :
    (coveringBaseMap K p) ⁻¹' V ∈
      𝓝ˢ[(boundaryComplex 3 (coveringComplex K p)).space] C' := by
  let L := coveringComplex K p
  letI : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
  have hL := isCombinatorialManifoldWithBoundary_coveringComplex K p hp hK
  have hq := isPiecewiseAffineOn_coveringBaseMap K p
  have hpre := hq.preimage_boundaryComplex_eq_of_isCoveringMap L K hL hK
    (coveringBaseMap_mapsTo K p) (isCoveringMap_coveringBaseMap_restrict K p hp)
  have hVlift := hq.continuousOn.preimage_mem_nhdsSetWithin hV
  rw [hpre] at hVlift
  exact nhdsSetWithin_mono_left hC' hVlift

variable {J : Geometry.SimplicialComplex ℝ F} [Finite J.faces]
  {A : Geometry.SimplicialComplex ℝ (F × ℝ)} [Finite A.faces]

/-- The two actual end images of a literal tower stage. -/
def endTrace (s : Stage E J A) : Set (TowerAmbient E s.dimension) :=
  simplicialMap A s.vertexMap '' (J.space ×ˢ ({0, 1} : Set ℝ))

theorem ends_subset_source (s : Stage E J A) :
    J.space ×ˢ ({0, 1} : Set ℝ) ⊆ A.space := by
  rintro z ⟨hz, h0 | h1⟩
  · exact s.annulus.space_eq.symm.subset ⟨hz, h0.symm ▸ ⟨le_rfl, zero_le_one⟩⟩
  · exact s.annulus.space_eq.symm.subset ⟨hz, h1.symm ▸ ⟨zero_le_one, le_rfl⟩⟩

/-- Every actual step internally constructs a marked boundary buffer
which maps to the previous buffer. -/
theorem step_boundary_buffer {s u : Stage E J A}
    {ρ : TowerAmbient E u.dimension → TowerAmbient E s.dimension}
    (hs : IsActualStep J A s u ρ)
    {V : Set (TowerAmbient E s.dimension)}
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 s.complex).space] (endTrace s)) :
    ∃ W : Set (TowerAmbient E u.dimension),
      W ∈ 𝓝ˢ[(boundaryComplex 3 u.complex).space] (endTrace u) ∧ MapsTo ρ W V := by
  rcases hs with hnb | hcov
  · obtain ⟨n, K, hfin, hK, φ, R, B, hBK, T, R₀, hfaces, himage,
        hlevel, hse, hue, hρ⟩ := hnb
    subst s
    subst u
    have hρeq := eq_of_heq hρ
    subst ρ
    letI : Finite K.faces := hfin.to_subtype
    have hCB : endTrace (⟨n, K, φ, R⟩ : Stage E J A) ⊆ B.space := by
      rw [himage]
      exact image_mono (ends_subset_source ⟨n, K, φ, R⟩)
    exact ⟨(boundaryComplex 3 K).space ∩ V,
      common_boundary_mem K B hK hBK T hCB hV, fun _ hx => hx.2⟩
  · obtain ⟨n, K, hfin, hK, hconn, φ, R, ε, hε, ψ, R₁, hproj,
        hlevel, hstrict, hse, hue, hρ⟩ := hcov
    subst s
    subst u
    have hρeq := eq_of_heq hρ
    subst ρ
    letI : Finite K.faces := hfin.to_subtype
    let p := ε.toBoolCocycle.toFiberBundleCore.proj
    have hC' : endTrace (⟨Nat.card (coveringVertex K p) + 1,
          coveringComplex K p, ψ, R₁⟩ : Stage E J A) ⊆
        (coveringComplex K p).space ∩ (coveringBaseMap K p) ⁻¹'
          endTrace (⟨n, K, φ, R⟩ : Stage E J A) := by
      rintro y ⟨x, hx, rfl⟩
      have hxA := ends_subset_source (⟨n, K, φ, R⟩ : Stage E J A) hx
      refine ⟨simplicialMap_mapsTo A (coveringComplex K p) ψ R₁.faces hxA, ?_⟩
      exact ⟨x, hx, (hproj hxA).symm⟩
    exact ⟨(coveringBaseMap K p) ⁻¹' V,
      covering_boundary_mem K hK p ε.isCoveringMap hV hC', fun _ hx => hx⟩

/-- Arbitrarily prescribed original boundary buffers lift through the
actual finite tower.  The final buffer maps wholly into the original
one, not just at the previous source-map points. -/
theorem ActualTower.exists_boundary_buffer
    {s t : Stage E J A}
    {π : TowerAmbient E t.dimension → TowerAmbient E s.dimension}
    (ht : ActualTower J A s t π)
    {V : Set (TowerAmbient E s.dimension)}
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 s.complex).space] (endTrace s)) :
    ∃ W : Set (TowerAmbient E t.dimension),
      W ∈ 𝓝ˢ[(boundaryComplex 3 t.complex).space] (endTrace t) ∧ MapsTo π W V := by
  induction ht with
  | refl s => exact ⟨V, hV, fun _ hx => hx⟩
  | @step s u ρ hstep t π next ih =>
    obtain ⟨U, hU, hρU⟩ := step_boundary_buffer hstep hV
    obtain ⟨W, hW, hπW⟩ := ih hU
    exact ⟨W, hW, fun _ hx => hρU (hπW hx)⟩

end RauzyN4.AnnularBoundaryBuffer
