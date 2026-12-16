import RauzyN4.CoordinateSeamBoundaryGerm

/-!
An actual split three-manifold and an actual proper marked disk have
one internally produced Euclidean coordinate model.  The model retains
the two literal side sets and both whole rim parameters.  Properness
of the seam is only claimed as a germ at the two marked endpoints.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.CoordinateSplitDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local notation "E3" => EuclideanSpace ℝ (Fin 3)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

local instance : DecidableEq E := Classical.decEq _
local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (d : DecidableEq G) (n : ℕ) (K : Geometry.SimplicialComplex ℝ G) :
    @boundaryComplex G _ _ d n K = @boundaryComplex G _ _ (Classical.decEq G) n K :=
  congrArg (fun d' : DecidableEq G => @boundaryComplex G _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq G))

private theorem image_inter_of_injOn
    {V W : Type*} {f : V → W} {U S T : Set V}
    (hf : InjOn f U) (hS : S ⊆ U) (hT : T ⊆ U) :
    f '' (S ∩ T) = f '' S ∩ f '' T := by
  apply Subset.antisymm
  · rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx.1, rfl⟩, ⟨x, hx.2, rfl⟩⟩
  · rintro z ⟨⟨x, hx, rfl⟩, ⟨y, hy, hyx⟩⟩
    have he : y = x := hf (hT hy) (hS hx) hyx
    exact ⟨x, ⟨hx, he ▸ hy⟩, rfl⟩

structure Data (K F : Geometry.SimplicialComplex ℝ E)
    (Q X Y A B : Set E) (r : (Fin 3 → ℝ) → E) (α β : ℝ → E) (x y : E) where
  coordinates : DiskSeamCoordinates.Data K F Q
  carrier : Geometry.SimplicialComplex ℝ E3
  finite_carrier : carrier.faces.Finite
  carrier_space : carrier.space = coordinates.model
  carrier_ball : IsPLBall 3 carrier.space
  first_polyhedron : IsPolyhedron
    (coordinates.chart '' (coordinates.neighborhood.space ∩ X))
  second_polyhedron : IsPolyhedron
    (coordinates.chart '' (coordinates.neighborhood.space ∩ Y))
  sides_cover : carrier.space =
    coordinates.chart '' (coordinates.neighborhood.space ∩ X) ∪
      coordinates.chart '' (coordinates.neighborhood.space ∩ Y)
  sides_inter :
    coordinates.chart '' (coordinates.neighborhood.space ∩ X) ∩
      coordinates.chart '' (coordinates.neighborhood.space ∩ Y) =
        coordinates.modelSeam.space
  embedding : IsPLHomeomorphOn (coordinates.chart ∘ r)
    (stdSimplex ℝ (Fin 3)) (coordinates.chart '' Q)
  subset : coordinates.chart '' Q ⊆ carrier.space
  proper : (coordinates.chart '' Q) ∩ (boundaryComplex 3 carrier).space =
    (coordinates.chart ∘ r) '' stdSimplexBoundary 2
  first_embedding : IsPLHomeomorphOn (coordinates.chart ∘ α)
    (Icc (0 : ℝ) 1) (coordinates.chart '' A)
  second_embedding : IsPLHomeomorphOn (coordinates.chart ∘ β)
    (Icc (0 : ℝ) 1) (coordinates.chart '' B)
  rim : (coordinates.chart ∘ r) '' stdSimplexBoundary 2 =
    coordinates.chart '' A ∪ coordinates.chart '' B
  first_side : coordinates.chart '' A ⊆
    coordinates.chart '' (coordinates.neighborhood.space ∩ X)
  second_side : coordinates.chart '' B ⊆
    coordinates.chart '' (coordinates.neighborhood.space ∩ Y)
  endpoints_distinct : coordinates.chart x ≠ coordinates.chart y
  first_zero : (coordinates.chart ∘ α) 0 = coordinates.chart x
  first_one : (coordinates.chart ∘ α) 1 = coordinates.chart y
  second_zero : (coordinates.chart ∘ β) 0 = coordinates.chart x
  second_one : (coordinates.chart ∘ β) 1 = coordinates.chart y
  first_seam : (coordinates.chart '' A) ∩ coordinates.modelSeam.space =
    {coordinates.chart x, coordinates.chart y}
  second_seam : (coordinates.chart '' B) ∩ coordinates.modelSeam.space =
    {coordinates.chart x, coordinates.chart y}
  endpoint0_boundary : coordinates.chart x ∈ (boundaryComplex 2 coordinates.modelSeam).space
  endpoint1_boundary : coordinates.chart y ∈ (boundaryComplex 2 coordinates.modelSeam).space
  endpoint0_proper : ∀ᶠ z in 𝓝 (coordinates.chart x),
    (z ∈ coordinates.modelSeam.space ∧ z ∈ (boundaryComplex 3 carrier).space) ↔
      z ∈ (boundaryComplex 2 coordinates.modelSeam).space
  endpoint1_proper : ∀ᶠ z in 𝓝 (coordinates.chart y),
    (z ∈ coordinates.modelSeam.space ∧ z ∈ (boundaryComplex 3 carrier).space) ↔
      z ∈ (boundaryComplex 2 coordinates.modelSeam).space

/-- No Euclidean ball, chart, side model, compatible triangulation,
or boundary germ is an input to this producer. -/
theorem exists_actual_model
    (K F : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite F.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hF : IsCombinatorialManifoldWithBoundary 2 F)
    {X Y : Set E} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    (hcover : K.space = X ∪ Y) (hmeet : X ∩ Y = F.space)
    (hFproper : F.space ∩ (boundaryComplex 3 K).space = (boundaryComplex 2 F).space)
    {Q : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q) (hQK : Q ⊆ K.space)
    (hQproper : Q ∩ (boundaryComplex 3 K).space = r '' stdSimplexBoundary 2)
    {A B : Set E} {α β : ℝ → E}
    (hα : IsPLHomeomorphOn α (Icc (0 : ℝ) 1) A)
    (hβ : IsPLHomeomorphOn β (Icc (0 : ℝ) 1) B)
    (hrim : r '' stdSimplexBoundary 2 = A ∪ B)
    (hAX : A ⊆ X) (hBY : B ⊆ Y)
    {x y : E} (hxy : x ≠ y)
    (hα0 : α 0 = x) (hα1 : α 1 = y) (hβ0 : β 0 = x) (hβ1 : β 1 = y)
    (hAF : A ∩ F.space = {x, y}) (hBF : B ∩ F.space = {x, y})
    (hxFbd : x ∈ (boundaryComplex 2 F).space)
    (hyFbd : y ∈ (boundaryComplex 2 F).space) :
    Nonempty (Data K F Q X Y A B r α β x y) := by
  classical
  have hFK : F.space ⊆ K.space := fun z hz =>
    hcover.symm.subset (Or.inl (hmeet.symm.subset hz).1)
  have hQ : IsPLBall 2 Q := ⟨r, hr⟩
  have hAQ : A ⊆ Q := fun z hz =>
    (hQproper.symm.subset (hrim.symm.subset (Or.inl hz))).1
  have hBQ : B ⊆ Q := fun z hz =>
    (hQproper.symm.subset (hrim.symm.subset (Or.inr hz))).1
  have hxQ : x ∈ Q := hAQ (hα0 ▸ hα.bijOn.mapsTo (by norm_num))
  have hyQ : y ∈ Q := hAQ (hα1 ▸ hα.bijOn.mapsTo (by norm_num))
  have hxF : x ∈ F.space := boundaryComplex_space_subset 2 F hxFbd
  have hyF : y ∈ F.space := boundaryComplex_space_subset 2 F hyFbd
  obtain ⟨C⟩ := DiskSeamCoordinates.exists_actual_coordinates K F hK hF hFK hQ hQK
  letI : Finite C.neighborhood.faces := C.neighborhood_finite.to_subtype
  letI : Finite C.trace.faces := C.trace_finite.to_subtype
  letI : Finite C.modelSeam.faces := C.modelSeam_finite.to_subtype
  obtain ⟨M, hMfin, hMspace⟩ := C.model_ball.isPolyhedron.exists_simplicialComplex
  letI : Finite M.faces := hMfin.to_subtype
  have hLN : C.trace.space ⊆ C.neighborhood.space :=
    fun _ hz => (C.trace_eq.symm.subset hz).1
  have hAN := hAQ.trans C.disk_subset
  have hBN := hBQ.trans C.disk_subset
  have hQchart := C.chart_pl.restrict hQ.isPolyhedron C.disk_subset
  have hApoly := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hα).isPolyhedron
  have hBpoly := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hβ).isPolyhedron
  have hAchart := C.chart_pl.restrict hApoly hAN
  have hBchart := C.chart_pl.restrict hBpoly hBN
  have hLchart : IsPLHomeomorphOn C.chart C.trace.space C.modelSeam.space := by
    rw [C.modelSeam_space]
    exact C.chart_pl.restrict (isPolyhedron_space C.trace) hLN
  have hNchart : IsPLHomeomorphOn C.chart C.neighborhood.space M.space := by
    rw [hMspace]
    exact C.chart_pl
  have hMb : (boundaryComplex 3 M).space =
      C.chart '' (boundaryComplex 3 C.neighborhood).space :=
    boundaryComplex_space_of_isPLHomeomorphOn C.neighborhood M
      C.neighborhood_ball.isCombinatorialManifoldWithBoundary hNchart
  have hLb : (boundaryComplex 2 C.modelSeam).space =
      C.chart '' (boundaryComplex 2 C.trace).space :=
    boundaryComplex_space_of_isPLHomeomorphOn C.trace C.modelSeam C.trace_manifold hLchart
  have hXpoly := (isPolyhedron_space C.neighborhood).inter hX
  have hYpoly := (isPolyhedron_space C.neighborhood).inter hY
  have hXchart := C.chart_pl.restrict hXpoly inter_subset_left
  have hYchart := C.chart_pl.restrict hYpoly inter_subset_left
  have hcov : M.space = C.chart '' (C.neighborhood.space ∩ X) ∪
      C.chart '' (C.neighborhood.space ∩ Y) := by
    rw [hMspace, ← C.chart_pl.image_eq, ← image_union, ← inter_union_distrib_left,
      ← hcover, inter_eq_left.mpr C.neighborhood_subset]
  have hmeet' : C.chart '' (C.neighborhood.space ∩ X) ∩
      C.chart '' (C.neighborhood.space ∩ Y) = C.modelSeam.space := by
    rw [← image_inter_of_injOn C.chart_pl.bijOn.injOn inter_subset_left inter_subset_left]
    have he : (C.neighborhood.space ∩ X) ∩ (C.neighborhood.space ∩ Y) =
        C.neighborhood.space ∩ (X ∩ Y) := by ext z; simp only [mem_inter_iff]; tauto
    rw [he, hmeet, C.trace_eq, ← C.modelSeam_space]
  have hprop : (C.chart '' Q) ∩ (boundaryComplex 3 M).space =
      (C.chart ∘ r) '' stdSimplexBoundary 2 := by
    rw [hMb, ← image_inter_of_injOn C.chart_pl.bijOn.injOn C.disk_subset
      (boundaryComplex_space_subset 3 C.neighborhood)]
    have he : Q ∩ (boundaryComplex 3 C.neighborhood).space =
        Q ∩ (boundaryComplex 3 K).space := by
      ext z
      constructor
      · intro hz
        exact ⟨hz.1, (C.boundary_germ z hz.1).mp hz.2⟩
      · intro hz
        exact ⟨hz.1, (C.boundary_germ z hz.1).mpr hz.2⟩
    rw [he, hQproper, image_comp]
  have harcF (T : Set E) (hTN : T ⊆ C.neighborhood.space)
      (hTF : T ∩ F.space = {x, y}) :
      (C.chart '' T) ∩ C.modelSeam.space = {C.chart x, C.chart y} := by
    rw [C.modelSeam_space, ← image_inter_of_injOn C.chart_pl.bijOn.injOn hTN hLN]
    have he : T ∩ C.trace.space = T ∩ F.space := by
      rw [← C.trace_eq]
      ext z
      constructor
      · exact fun hz => ⟨hz.1, hz.2.2⟩
      · exact fun hz => ⟨hz.1, hTN hz.1, hz.2⟩
    rw [he, hTF, image_pair]
  have hpt (z : E) (hzQ : z ∈ Q) (hzFbd : z ∈ (boundaryComplex 2 F).space) :
      C.chart z ∈ (boundaryComplex 2 C.modelSeam).space := by
    rw [hLb]
    exact ⟨z, (C.trace_boundary_germ z
      ⟨hzQ, boundaryComplex_space_subset 2 F hzFbd⟩).mpr hzFbd, rfl⟩
  refine ⟨{
    coordinates := C
    carrier := M
    finite_carrier := hMfin
    carrier_space := hMspace
    carrier_ball := hMspace.symm ▸ C.model_ball
    first_polyhedron := hXchart.isPiecewiseAffineOn.isPolyhedron_image hXpoly
    second_polyhedron := hYchart.isPiecewiseAffineOn.isPolyhedron_image hYpoly
    sides_cover := hcov
    sides_inter := hmeet'
    embedding := hr.trans hQchart
    subset := ?_
    proper := hprop
    first_embedding := hα.trans hAchart
    second_embedding := hβ.trans hBchart
    rim := ?_
    first_side := ?_
    second_side := ?_
    endpoints_distinct := fun he => hxy (C.chart_pl.bijOn.injOn
      (C.disk_subset hxQ) (C.disk_subset hyQ) he)
    first_zero := congrArg C.chart hα0
    first_one := congrArg C.chart hα1
    second_zero := congrArg C.chart hβ0
    second_one := congrArg C.chart hβ1
    first_seam := harcF A hAN hAF
    second_seam := harcF B hBN hBF
    endpoint0_boundary := hpt x hxQ hxFbd
    endpoint1_boundary := hpt y hyQ hyFbd
    endpoint0_proper := by
      simpa only [boundaryComplex_eq_canonical] using
        CoordinateSeamBoundaryGerm.coordinate_seam_proper_germ
          K F hK hF hFK hFproper C M hMspace x ⟨hxQ, hxF⟩
    endpoint1_proper := by
      simpa only [boundaryComplex_eq_canonical] using
        CoordinateSeamBoundaryGerm.coordinate_seam_proper_germ
          K F hK hF hFK hFproper C M hMspace y ⟨hyQ, hyF⟩ }⟩
  · rintro z ⟨w, hw, rfl⟩
    exact hMspace.symm.subset (C.chart_pl.bijOn.mapsTo (C.disk_subset hw))
  · rw [image_comp, hrim, image_union]
  · exact image_mono (fun z hz => ⟨hAN hz, hAX hz⟩)
  · exact image_mono (fun z hz => ⟨hBN hz, hBY hz⟩)

end RauzyN4.CoordinateSplitDisk
