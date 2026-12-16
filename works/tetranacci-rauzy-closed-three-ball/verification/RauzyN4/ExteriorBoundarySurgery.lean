import RauzyN4.OriginalBoundaryLocalH1Certified

/-!
# The entire actual boundary of the same exterior compression

The input is the accepted `ActualExteriorHandleData d`.  Every cap and
rim below is a literal image of `d.prism`; the result surface has carrier
`frontier d.complex.space`.  The construction retains every untouched old
boundary component. It does not identify connectivity of the three-dimensional union with connectivity
of its two-dimensional boundary surgery.
-/

noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ExteriorBoundarySurgery

set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D U : Set E} {r : (Fin 3 → ℝ) → E}

abbrev CompressionData := ExteriorHandleGoal.ActualExteriorHandleData N D U r

/-- The actual exterior ball meets the old frontier in precisely its lateral
wall. This follows from its stronger intersection with the entire old core. -/
theorem boundary_trace
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    d.ball ∩ frontier N.space = d.wall := by
  apply Subset.antisymm
  · rintro x ⟨hxB, hxF⟩
    exact d.intersection_eq.subset
      ⟨hxB, (isPolyhedron_space N).isClosed.frontier_subset hxF⟩
  · intro x hx
    exact ⟨(d.intersection_eq.symm.subset hx).1, d.wall_in_core_boundary hx⟩

def cap (d : CompressionData (N := N) (D := D) (U := U) (r := r)) (t : ℝ) : Set E :=
  d.prism '' (stdSimplex ℝ (Fin 3) ×ˢ {t})

def rim (d : CompressionData (N := N) (D := D) (U := U) (r := r)) (t : ℝ) : Set E :=
  d.prism '' (stdSimplexBoundary 2 ×ˢ {t})

def capMap (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (t : ℝ) : (Fin 3 → ℝ) → E := fun x => d.prism (x, t)

private theorem image_product_singleton (f : (Fin 3 → ℝ) × ℝ → E)
    (A : Set (Fin 3 → ℝ)) (t : ℝ) :
    f '' (A ×ˢ {t}) = (fun x => f (x, t)) '' A := by
  ext y
  constructor
  · rintro ⟨⟨x, s⟩, ⟨hx, hs⟩, hxy⟩
    have hs : s = t := hs
    subst s
    exact ⟨x, hx, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨(x, t), ⟨hx, rfl⟩, hxy⟩

private theorem model_circle : IsPLSphere 1 (stdSimplexBoundary 2) := by
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

theorem wall_homeomorph (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    IsPLHomeomorphOn d.prism
      (stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1) d.wall := by
  rw [d.wall_eq]
  exact d.prism_homeomorph.restrict
    (model_circle.isPolyhedron.prod (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).isPolyhedron)
    (prod_mono (fun _ hx => hx.1) Subset.rfl)

theorem cap_homeomorph (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
    IsPLHomeomorphOn (capMap d t) (stdSimplex ℝ (Fin 3)) (cap d t) :=
  InteriorCompressionGeometry.simplexPrism_slice d.prism_homeomorph t ht

theorem cap_subset_ball (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : cap d t ⊆ d.ball := by
  rintro y ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩
  exact d.prism_homeomorph.bijOn.mapsTo ⟨hx, hs.symm ▸ ht⟩

theorem rim_eq_image (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (t : ℝ) : rim d t = capMap d t '' stdSimplexBoundary 2 :=
  image_product_singleton d.prism _ t

theorem wall_inter_cap (d : CompressionData (N := N) (D := D) (U := U) (r := r))
    (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : d.wall ∩ cap d t = rim d t := by
  rw [d.wall_eq]
  apply Subset.antisymm
  · rintro y ⟨⟨z, hz, hzy⟩, ⟨w, hw, hwy⟩⟩
    have hzP : z ∈ stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := ⟨hz.1.1, hz.2⟩
    have hwP : w ∈ stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hw.1, hw.2.symm ▸ ht⟩
    have hzw := d.prism_homeomorph.bijOn.injOn hzP hwP (hzy.trans hwy.symm)
    exact ⟨z, ⟨hz.1, hzw.symm ▸ hw.2⟩, hzy⟩
  · rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, ⟨hz.1, hz.2.symm ▸ ht⟩, rfl⟩,
      ⟨z, ⟨hz.1.1, hz.2⟩, rfl⟩⟩

/-- The open lateral annulus is the same closed wall with both actual endpoint
rims removed. All images use the original exterior prism. -/
theorem open_wall_eq_wall_sdiff_rims
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    d.prism '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1) =
      d.wall \ (rim d (-1) ∪ rim d 1) := by
  let P := stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1
  let A := stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1
  let T := stdSimplexBoundary 2 ×ˢ ({-1, 1} : Set ℝ)
  have hAP : A ⊆ P := fun _ hx => ⟨hx.1.1, hx.2⟩
  have hTP : T ⊆ P := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    refine ⟨hx.1, ?_⟩
    rcases ht with ht | ht <;> rw [ht] <;> norm_num
  have hmodel : A \ T = stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1 := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨⟨hx, ht⟩, hn⟩
      have ht₀ : t ≠ -1 := fun he => hn ⟨hx, Or.inl he⟩
      have ht₁ : t ≠ 1 := fun he => hn ⟨hx, Or.inr he⟩
      exact ⟨hx, lt_of_le_of_ne ht.1 (Ne.symm ht₀), lt_of_le_of_ne ht.2 ht₁⟩
    · rintro ⟨hx, ht⟩
      refine ⟨⟨hx, ht.1.le, ht.2.le⟩, ?_⟩
      rintro ⟨_, ht₀ | ht₁⟩
      · exact ht.1.ne ht₀.symm
      · exact ht.2.ne ht₁
  have himage : d.prism '' (A \ T) = d.prism '' A \ d.prism '' T := by
    rw [(d.prism_homeomorph.bijOn.injOn.mono hAP).image_sdiff,
      d.prism_homeomorph.bijOn.injOn.image_inter hAP hTP]
    ext x
    simp only [mem_sdiff, mem_inter_iff]
    tauto
  rw [← hmodel, himage]
  change d.prism '' A \ d.prism '' T = _
  rw [show d.prism '' A = d.wall from d.wall_eq.symm]
  simp only [T, rim, ← image_union, ← prod_union, singleton_union]

/-- The centered annulus omitted from the old record is reconstructed from
its very same prism, using the inverse of the zero slice.  The last formula
preserves every parameter subset, in particular both actual endpoint rims. -/
theorem exists_centered_boundary_collar
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    IsPLSphere 1 (r '' stdSimplexBoundary 2) ∧
    ∃ ρ : E × ℝ → E,
      IsPLHomeomorphOn ρ ((r '' stdSimplexBoundary 2) ×ˢ Icc (-1 : ℝ) 1) d.wall ∧
      (∀ x ∈ r '' stdSimplexBoundary 2, ρ (x, 0) = x) ∧
      (∀ T : Set ℝ, ρ '' ((r '' stdSimplexBoundary 2) ×ˢ T) =
        d.prism '' (stdSimplexBoundary 2 ×ˢ T)) := by
  let e : (Fin 3 → ℝ) → E := fun x => d.prism (x, 0)
  let J : Set E := e '' stdSimplexBoundary 2
  have he : IsPLHomeomorphOn e (stdSimplexBoundary 2) J := by
    have hconst := model_circle.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)
    have hsub : stdSimplexBoundary 2 ×ˢ {(0 : ℝ)} ⊆
        stdSimplexBoundary 2 ×ˢ Icc (-1 : ℝ) 1 := by
      rintro ⟨x, t⟩ ⟨hx, ht⟩
      exact ⟨hx, ht.symm ▸ (by norm_num : (0 : ℝ) ∈ Icc (-1 : ℝ) 1)⟩
    have hrestr := (wall_homeomorph d).restrict
      (model_circle.isPolyhedron.prod (isHPolytope_singleton (0 : ℝ)).isPolyhedron) hsub
    have h := hconst.trans hrestr
    rw [image_product_singleton] at h
    exact h
  have hJeq : J = r '' stdSimplexBoundary 2 := by
    apply image_congr
    intro x hx
    exact d.central_disk x hx.1
  let ρ : E × ℝ → E := d.prism ∘ Prod.map (Function.invFunOn e (stdSimplexBoundary 2)) id
  have hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) d.wall :=
    (he.symm.prodMap (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1)).isPolyhedron.isPLHomeomorphOn_id).trans
      (wall_homeomorph d)
  have hzero : ∀ x ∈ J, ρ (x, 0) = x := by
    rintro x ⟨y, hy, rfl⟩
    change d.prism (Function.invFunOn e (stdSimplexBoundary 2) (e y), 0) = e y
    rw [he.bijOn.invOn_invFunOn.1 hy]
  have himage (T : Set ℝ) : ρ '' (J ×ˢ T) =
      d.prism '' (stdSimplexBoundary 2 ×ˢ T) := by
    apply Subset.antisymm
    · rintro y ⟨z, hz, rfl⟩
      exact ⟨(Function.invFunOn e (stdSimplexBoundary 2) z.1, z.2),
        ⟨he.symm.bijOn.mapsTo hz.1, hz.2⟩, rfl⟩
    · rintro y ⟨z, hz, rfl⟩
      refine ⟨(e z.1, z.2), ⟨he.bijOn.mapsTo hz.1, hz.2⟩, ?_⟩
      change d.prism (Function.invFunOn e (stdSimplexBoundary 2) (e z.1), z.2) = d.prism z
      rw [he.bijOn.invOn_invFunOn.1 hz.1]
  refine ⟨hJeq ▸ model_circle.of_isPLHomeomorphOn he, ρ, ?_, ?_, ?_⟩
  · rwa [← hJeq]
  · rwa [← hJeq]
  · intro T
    rw [← hJeq]
    exact himage T

/-- The two caps and the entire annulus complement, all from the same `d`. -/
structure ActualBoundaryAnnulusData
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) where
  remainder : Geometry.SimplicialComplex ℝ E
  finite_faces : remainder.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 2 remainder
  space_eq : remainder.space = closure (frontier N.space \ d.wall)
  cover : d.wall ∪ remainder.space = frontier N.space
  trace : d.wall ∩ remainder.space = rim d (-1) ∪ rim d 1
  boundary_eq : (boundaryComplex 2 remainder).space = rim d (-1) ∪ rim d 1
  cap_minus_meet : remainder.space ∩ cap d (-1) = rim d (-1)
  cap_plus_meet : remainder.space ∩ cap d 1 = rim d 1
  actual_frontier : frontier d.complex.space = remainder.space ∪ cap d (-1) ∪ cap d 1

/-- Manifold and exact cap intersection data are proved, not assumed. -/
theorem exists_actual_boundary_annulus_data
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    Nonempty (ActualBoundaryAnnulusData d) := by
  let F := boundaryComplex 3 N
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  have hF : IsCombinatorialManifold 2 F := isCombinatorialManifold_boundaryComplex N hN
  have hFspace : F.space = frontier N.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN).symm
  have hWF : d.wall ⊆ F.space := by
    rw [hFspace]
    exact fun _ hx => ((boundary_trace d).symm.subset hx).2
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAspace, hRspace, hAbd, hRbd, hmeet, hcover⟩ :=
    hF.exists_annulus_complement F model_circle (by norm_num : (-1 : ℝ) < 1)
      (wall_homeomorph d) hWF
  have hspace : R.space = closure (frontier N.space \ d.wall) := by
    simpa only [hFspace] using hRspace
  have htrace : d.wall ∩ R.space = rim d (-1) ∪ rim d 1 := by
    rw [hAspace] at hmeet
    simpa only [rim, ← image_union, ← prod_union, singleton_union] using hmeet
  have hboundary : (boundaryComplex 2 R).space = rim d (-1) ∪ rim d 1 := by
    simpa only [rim, ← image_union, ← prod_union, singleton_union] using hRbd
  have hRF : R.space ⊆ frontier N.space := by
    rw [hspace]
    exact closure_minimal sdiff_subset isClosed_frontier
  have capmeet (t : ℝ) (ht : t ∈ ({-1, 1} : Set ℝ)) :
      R.space ∩ cap d t = rim d t := by
    have htI : t ∈ Icc (-1 : ℝ) 1 := by
      rcases ht with ht | ht <;> rw [ht] <;> norm_num
    apply Subset.antisymm
    · rintro x ⟨hxR, hxC⟩
      have hxW : x ∈ d.wall :=
        (boundary_trace d).subset ⟨cap_subset_ball d t htI hxC, hRF hxR⟩
      exact (wall_inter_cap d t htI).subset ⟨hxW, hxC⟩
    · intro x hx
      have hxpair : x ∈ rim d (-1) ∪ rim d 1 := by
        rcases ht with ht | ht
        · exact Or.inl (ht ▸ hx)
        · exact Or.inr (ht ▸ hx)
      exact ⟨(htrace.symm.subset hxpair).2, ((wall_inter_cap d t htI).symm.subset hx).2⟩
  have hopen : frontier N.space \
      d.prism '' (stdSimplexBoundary 2 ×ˢ Ioo (-1 : ℝ) 1) = R.space := by
    have hcover' : d.wall ∪ R.space = frontier N.space := by
      simpa only [hAspace, hFspace] using hcover
    rw [open_wall_eq_wall_sdiff_rims, ← hcover', ← htrace]
    ext x
    simp only [mem_sdiff, mem_union, mem_inter_iff]
    tauto
  refine ⟨{
    remainder := R
    finite_faces := hRfin
    manifold := hR
    space_eq := hspace
    cover := ?_
    trace := htrace
    boundary_eq := hboundary
    cap_minus_meet := capmeet (-1) (by simp)
    cap_plus_meet := capmeet 1 (by simp)
    actual_frontier := ?_ }⟩
  · simpa only [hAspace, hFspace] using hcover
  · rw [d.union_eq, d.frontier_eq, hopen]
    simp only [cap, union_assoc, ← image_union, ← prod_union, singleton_union]

/-- A literal face-level `SurfaceSplitAndCap` is built for the entire old
boundary, with the entire new carrier equal to `frontier d.complex.space`.
The original boundary may have many components; no unaffected component is discarded. -/
theorem exists_actual_boundary_surface_split_and_cap
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (d : CompressionData (N := N) (D := D) (U := U) (r := r)) :
    ∃ (source split result : Geometry.SimplicialComplex ℝ E)
      (hsourcefin : source.faces.Finite) (hsplitfin : split.faces.Finite)
      (hresultfin : result.faces.Finite),
      letI := hsourcefin.to_subtype
      letI := hsplitfin.to_subtype
      letI := hresultfin.to_subtype
      IsSubdivision source (boundaryComplex 3 N) ∧
      IsCombinatorialManifold 2 source ∧
      IsCombinatorialManifoldWithBoundary 2 split ∧
      IsCombinatorialManifold 2 result ∧
      source.space = frontier N.space ∧
      split.space = closure (frontier N.space \ d.wall) ∧
      result.space = frontier d.complex.space ∧
      Nonempty (SurfaceSplitAndCap source split result) := by
  let F := boundaryComplex 3 N
  letI : Finite F.faces := (boundaryComplex_faces_finite 3 N).to_subtype
  have hF : IsCombinatorialManifold 2 F := isCombinatorialManifold_boundaryComplex N hN
  have hFspace : F.space = frontier N.space :=
    (frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN).symm
  obtain ⟨a⟩ := exists_actual_boundary_annulus_data hN hdim d
  letI : Finite a.remainder.faces := a.finite_faces.to_subtype
  obtain ⟨hJ, ρ, hρ, hzero, himage⟩ := exists_centered_boundary_collar d
  have hcover : d.wall ∪ a.remainder.space = F.space := a.cover.trans hFspace.symm
  have htrace : d.wall ∩ a.remainder.space =
      ρ '' ((r '' stdSimplexBoundary 2) ×ˢ ({-1, 1} : Set ℝ)) := by
    rw [himage]
    simpa only [rim, ← image_union, ← prod_union, singleton_union] using a.trace
  obtain ⟨source, split, hsourcefin, hsplitfin, hsource, hsplit, hsplitman, ⟨hdata⟩⟩ :=
    exists_surface_split_along_polygon_of_annulus_complement F a.remainder a.manifold
      hJ hρ hcover htrace
  letI : Finite source.faces := hsourcefin.to_subtype
  letI : Finite split.faces := hsplitfin.to_subtype
  have hm₀ : split.space ∩ cap d (-1) = capMap d (-1) '' stdSimplexBoundary 2 := by
    rw [hsplit.space_eq, a.cap_minus_meet, rim_eq_image]
  have hm₁ : split.space ∩ cap d 1 = capMap d 1 '' stdSimplexBoundary 2 := by
    rw [hsplit.space_eq, a.cap_plus_meet, rim_eq_image]
  have hbd : (boundaryComplex 2 split).space =
      capMap d (-1) '' stdSimplexBoundary 2 ∪ capMap d 1 '' stdSimplexBoundary 2 := by
    rw [boundaryComplex_space_of_isSubdivision a.remainder split a.manifold hsplit,
      a.boundary_eq, rim_eq_image, rim_eq_image]
  obtain ⟨split', result, hsplit'fin, hresultfin, hsplit', hresult, hresultspace, hcapdata⟩ :=
    SurfaceSplitAlongPolygon.exists_surface_split_and_cap_of_disk_pair source split hdata hsplitman
      (cap_homeomorph d (-1) (by norm_num)) (cap_homeomorph d 1 (by norm_num))
      (InteriorCompressionGeometry.simplexPrism_caps_disjoint d.prism_homeomorph)
      hm₀ hm₁ hbd
  letI : Finite split'.faces := hsplit'fin.to_subtype
  letI : Finite result.faces := hresultfin.to_subtype
  refine ⟨source, split', result, hsourcefin, hsplit'fin, hresultfin,
    hsource, hF.of_isSubdivision hsource, hsplitman.of_isSubdivision hsplit', hresult,
    hsource.space_eq.trans hFspace, ?_, ?_, hcapdata⟩
  · exact hsplit'.space_eq.trans (hsplit.space_eq.trans a.space_eq)
  · rw [hresultspace, hsplit.space_eq]
    exact a.actual_frontier.symm

end RauzyN4.ExteriorBoundarySurgery
