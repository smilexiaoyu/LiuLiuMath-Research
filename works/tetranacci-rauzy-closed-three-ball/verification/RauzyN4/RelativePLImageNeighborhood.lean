import RauzyN4.PinnedLoopCompatible

/-!
The actual finite image and its relative derived neighborhood for a PL
map of an arbitrary finite polyhedron.  The source is not required to
be a disk.  In particular this construction applies to an annulus with
its two end circles as the specified boundary subpolyhedron.

The original map is retained pointwise on the entire source, so an
already constructed clean end collar is retained as well.  The proof
adapts the paid source-normal derived-neighborhood construction, with
a compatible subdivision of the specified subpolyhedron replacing
the disk-specific ambient frontier argument.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RelativePLImageNeighborhood

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

local instance finiteTriangulationFaces
    (K A : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K A) :
    Finite T.complex.faces := T.finite_faces.to_subtype

/-- The map and both its actual finite image and actual boundary trace
are constructed internally.  Properness is with respect to the
intrinsic boundary of the target three-manifold. -/
theorem exists_finite_relative_image_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    {P B : Set F} (hP : IsPolyhedron P) (hB : IsPolyhedron B) (hBP : B ⊆ P)
    {f : F → E} (hf : IsPiecewiseAffineOn f P) (hmap : MapsTo f P K.space)
    (hproper : P ∩ f ⁻¹' (boundaryComplex 3 K).space = B)
    {V : Set E} (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (f '' B)) :
    ∃ (D : Geometry.SimplicialComplex ℝ F)
      (L A C : Geometry.SimplicialComplex ℝ E)
      (T : DerivedNeighborhoodTriangulation L A),
      D.faces.Finite ∧ L.faces.Finite ∧ A.faces.Finite ∧ C.faces.Finite ∧
      D.space = P ∧ (restrict D B).space = B ∧ IsSubdivision L K ∧
      A.faces ⊆ L.faces ∧ C.faces ⊆ A.faces ∧
      (∀ s ∈ D.faces, s.image f ∈ A.faces) ∧
      EqOn (simplicialMap D f) f P ∧
      A.space = f '' P ∧ C.space = f '' B ∧
      IsCombinatorialManifoldWithBoundary 3 T.complex ∧
      C.faces ⊆ (boundaryComplex 3 T.complex).faces ∧
      A.space ∩ (boundaryComplex 3 T.complex).space = C.space ∧
      P ∩ f ⁻¹' (boundaryComplex 3 T.complex).space = B ∧
      (derivedNeighborhood (boundaryComplex 3 T.complex) C).space ⊆
        (boundaryComplex 3 K).space ∩ V := by
  obtain ⟨D₀, hD₀fin, hD₀space⟩ := hP.exists_simplicialComplex
  let _ : Finite D₀.faces := hD₀fin.to_subtype
  obtain ⟨D₁, hD₁, hD₁fin, hB₁⟩ :=
    exists_isSubdivision_restrict_space D₀ hB (hD₀space.symm ▸ hBP)
  let _ : Finite D₁.faces := hD₁fin.to_subtype
  have hD₁space : D₁.space = P := hD₁.space_eq.trans hD₀space
  have hfD : IsPiecewiseAffineOn f D₁.space := hD₁space.symm ▸ hf
  obtain ⟨D, L, hDfin, hLfin, hD, hL, hfaces, hfg⟩ :=
    hfD.exists_isSubdivision_simplicialMap D₁ K (hD₁space.symm ▸ hmap)
  let _ : Finite D.faces := hDfin.to_subtype
  let _ : Finite L.faces := hLfin.to_subtype
  have hDspace : D.space = P := hD.space_eq.trans hD₁space
  have hBspace : (restrict D B).space = B := by
    have h := (hD.restrict (restrict D₁ B) (restrict_faces_subset D₁ B)).space_eq
    rwa [hB₁] at h
  have hLmanifold := hK.of_isSubdivision hL
  have hid : IsPLHomeomorphOn id K.space L.space := by
    rw [hL.space_eq]
    exact (isPolyhedron_space K).isPLHomeomorphOn_id
  have hLbd : (boundaryComplex 3 L).space = (boundaryComplex 3 K).space := by
    simpa only [image_id] using boundaryComplex_space_of_isPLHomeomorphOn K L hK hid
  have heq : EqOn (simplicialMap D f) f P := hD₁space ▸ hfg
  have hproperL : P ∩ (simplicialMap D f) ⁻¹' (boundaryComplex 3 L).space = B := by
    rw [hLbd, ← hproper]
    ext x
    apply and_congr_right
    intro hx
    change simplicialMap D f x ∈ (boundaryComplex 3 K).space ↔
      f x ∈ (boundaryComplex 3 K).space
    rw [heq hx]
  obtain ⟨A, hAfin, hAL, hAfaces, hAspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap D L f hfaces
  let Q := restrict D B
  let _ : Finite Q.faces :=
    ((Set.toFinite D.faces).subset (restrict_faces_subset D B)).to_subtype
  obtain ⟨C, hCfin, hCL, hCfaces, hCspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap Q L f
      (fun s hs => hfaces s (restrict_faces_subset D B hs))
  have hCA : C.faces ⊆ A.faces := by
    rw [hCfaces, hAfaces]
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, restrict_faces_subset D B hs, rfl⟩
  have hCspace' : C.space = simplicialMap D f '' B := by
    have h := (simplicialMap_eqOn_of_faces_subset D Q
      (restrict_faces_subset D B) f).image_eq
    change simplicialMap D f '' (restrict D B).space =
      simplicialMap Q f '' (restrict D B).space at h
    rw [hBspace] at h
    have hCspace0 : C.space = simplicialMap Q f '' B := by
      simpa only [show Q.space = B from hBspace] using hCspace
    exact hCspace0.trans h.symm
  have hAimage : A.space = f '' P := by
    rw [hAspace, hDspace]
    exact heq.image_eq
  have hCimage : C.space = f '' B := hCspace'.trans (heq.mono hBP).image_eq
  have htrace : A.space ∩ (boundaryComplex 3 L).space = C.space := by
    rw [hAspace, hDspace, hCspace']
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hxb⟩
      exact ⟨x, hproperL.subset ⟨hx, hxb⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨x, hBP hx, rfl⟩, (hproperL.superset hx).2⟩
  have hVC : V ∈ 𝓝ˢ[(boundaryComplex 3 L).space] C.space := by
    rw [hLbd, hCimage]
    exact hV
  obtain ⟨T, hCT, hTV⟩ := hLmanifold.exists_derivedNeighborhoodTriangulation_boundary_mem
    L A C hAL hCA htrace hVC
  have htraceT : A.space ∩ (boundaryComplex 3 T.complex).space = C.space :=
    (T.inter_boundaryComplex_space hLmanifold hAL).trans htrace
  have hproperT : P ∩ f ⁻¹' (boundaryComplex 3 T.complex).space = B := by
    rw [← hproper]
    ext x
    apply and_congr_right
    intro hx
    change f x ∈ (boundaryComplex 3 T.complex).space ↔
      f x ∈ (boundaryComplex 3 K).space
    rw [← hLbd]
    exact T.mem_boundaryComplex_iff hLmanifold hAL
      (hAimage.symm ▸ mem_image_of_mem f hx)
  refine ⟨D, L, A, C, T, hDfin, hLfin, hAfin, hCfin, hDspace, hBspace, hL,
    hAL, hCA, ?_, heq, hAimage, hCimage,
    T.isCombinatorialManifoldWithBoundary hLmanifold, hCT, htraceT, hproperT,
    fun x hx => ⟨hLbd ▸ (hTV hx).1, (hTV hx).2⟩⟩
  intro s hs
  rw [hAfaces]
  exact ⟨s, hs, rfl⟩

/-- Once the source map is simplicial, the next relative neighborhood
keeps the exact same source complex.  Thus the finite complexity used
in a covering tower is not changed by a new source subdivision. -/
theorem exists_same_source_relative_image_neighborhood
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (D Q : Geometry.SimplicialComplex ℝ F) [Finite D.faces]
    (hQD : Q.faces ⊆ D.faces) (f : F → E)
    (hfaces : ∀ s ∈ D.faces, s.image f ∈ K.faces)
    (hproper : D.space ∩ (simplicialMap D f) ⁻¹' (boundaryComplex 3 K).space = Q.space)
    {V : Set E}
    (hV : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] (simplicialMap D f '' Q.space)) :
    ∃ (A C : Geometry.SimplicialComplex ℝ E) (T : DerivedNeighborhoodTriangulation K A),
      A.faces.Finite ∧ C.faces.Finite ∧ A.faces ⊆ K.faces ∧ C.faces ⊆ A.faces ∧
      (∀ s ∈ D.faces, s.image f ∈ A.faces) ∧
      A.space = simplicialMap D f '' D.space ∧
      C.space = simplicialMap D f '' Q.space ∧
      IsCombinatorialManifoldWithBoundary 3 T.complex ∧
      C.faces ⊆ (boundaryComplex 3 T.complex).faces ∧
      A.space ∩ (boundaryComplex 3 T.complex).space = C.space ∧
      D.space ∩ (simplicialMap D f) ⁻¹' (boundaryComplex 3 T.complex).space = Q.space ∧
      (derivedNeighborhood (boundaryComplex 3 T.complex) C).space ⊆
        (boundaryComplex 3 K).space ∩ V := by
  let _ : Finite Q.faces := ((Set.toFinite D.faces).subset hQD).to_subtype
  obtain ⟨A, hAfin, hAK, hAfaces, hAspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap D K f hfaces
  obtain ⟨C, hCfin, hCK, hCfaces, hCspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap Q K f
      (fun s hs => hfaces s (hQD hs))
  have hCA : C.faces ⊆ A.faces := by
    rw [hCfaces, hAfaces]
    rintro t ⟨s, hs, rfl⟩
    exact ⟨s, hQD hs, rfl⟩
  have hCspace' : C.space = simplicialMap D f '' Q.space :=
    hCspace.trans (simplicialMap_eqOn_of_faces_subset D Q hQD f).image_eq.symm
  have htrace : A.space ∩ (boundaryComplex 3 K).space = C.space := by
    rw [hAspace, hCspace']
    apply Subset.antisymm
    · rintro y ⟨⟨x, hx, rfl⟩, hxb⟩
      exact ⟨x, hproper.subset ⟨hx, hxb⟩, rfl⟩
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨⟨x, space_mono_of_faces_subset hQD hx, rfl⟩, (hproper.superset hx).2⟩
  have hVC : V ∈ 𝓝ˢ[(boundaryComplex 3 K).space] C.space := by
    rw [hCspace']
    exact hV
  obtain ⟨T, hCT, hTV⟩ := hK.exists_derivedNeighborhoodTriangulation_boundary_mem
    K A C hAK hCA htrace hVC
  have htraceT : A.space ∩ (boundaryComplex 3 T.complex).space = C.space :=
    (T.inter_boundaryComplex_space hK hAK).trans htrace
  have hproperT : D.space ∩ (simplicialMap D f) ⁻¹'
      (boundaryComplex 3 T.complex).space = Q.space := by
    rw [← hproper]
    ext x
    apply and_congr_right
    intro hx
    exact T.mem_boundaryComplex_iff hK hAK
      (hAspace.symm ▸ mem_image_of_mem (simplicialMap D f) hx)
  refine ⟨A, C, T, hAfin, hCfin, hAK, hCA, ?_, hAspace, hCspace',
    T.isCombinatorialManifoldWithBoundary hK, hCT, htraceT, hproperT, hTV⟩
  intro s hs
  rw [hAfaces]
  exact ⟨s, hs, rfl⟩

theorem connected_relative_neighborhood
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hAK : A.faces ⊆ K.faces) (T : DerivedNeighborhoodTriangulation K A)
    (D : Geometry.SimplicialComplex ℝ F) [Finite D.faces] (f : F → E)
    (himage : A.space = simplicialMap D f '' D.space) (hconn : IsConnected D.space) :
    IsConnected T.complex.space := by
  let _ : Finite A.faces := ((Set.toFinite K.faces).subset hAK).to_subtype
  rw [T.space_eq]
  apply isConnected_derivedNeighborhood_space hAK
  rw [himage]
  exact hconn.image _ (isPiecewiseAffineOn_simplicialMap D f).continuousOn

theorem orientable_relative_neighborhood
    {E₀ : Type} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
    (K A : Geometry.SimplicialComplex ℝ E₀) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    (T : DerivedNeighborhoodTriangulation K A) : IsOrientable 3 T.complex := by
  let _ : Finite T.complex.faces := T.finite_faces.to_subtype
  let _ : Finite (derivedNeighborhood K A).faces :=
    (derivedNeighborhood_faces_finite K A).to_subtype
  exact IsOrientable.of_space_subset (derivedNeighborhood K A) T.complex
    T.space_eq.subset (hK.derivedNeighborhood A)
    (T.isCombinatorialManifoldWithBoundary hK) (IsOrientable.derivedNeighborhood hK hor)

end RauzyN4.RelativePLImageNeighborhood
