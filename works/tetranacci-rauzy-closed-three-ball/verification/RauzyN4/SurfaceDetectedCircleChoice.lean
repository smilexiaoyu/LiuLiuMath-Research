import RauzyN4.SurfaceIntrinsicPositivePush
import RauzyN4.SurfaceDetectedNonseparation
import RauzyN4.AnnularDetectedCircleChoice

/-!
Actual interior nonseparating detected-circle choice in a compact
orientable finite surface with at most one boundary component.  The
input loop may be arbitrary and continuous.  The intrinsic push, small
PL approximation, finite image graph, simple cycle, rational detector,
fundamental-group injection, and nonseparating complement are all
produced in the same original surface.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceDetectedCircleChoice

open AnnularHomologicalGraphCycle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

/-- The homotopy and all values stay in the original surface.  The
positive push and the distance needed for boundary avoidance are
selected internally. -/
theorem exists_interior_pl_homotopic
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (f : C(J.space, K.space)) :
    ∃ (g : F → E) (hg : IsPiecewiseAffineOn g J.space)
      (hmap : MapsTo g J.space K.space),
      (∀ x ∈ J.space, g x ∉ (boundaryComplex 2 K).space) ∧
      f.Homotopic (PLLoopEssentialCircle.mapInto g hg hmap) := by
  obtain ⟨r, hr₀, hrpos⟩ := SurfaceIntrinsicPositivePush.exists_positive_push K hK hor
  let Φ : C(J.space, K.space) :=
    ⟨fun x => r (1, f x), r.continuous.comp (continuous_const.prodMk f.continuous)⟩
  have hpush : f.Homotopic Φ := by
    refine ⟨{ toFun := fun q => r (q.1, f q.2)
              continuous_toFun := r.continuous.comp
                (continuous_fst.prodMk (f.continuous.comp continuous_snd))
              map_zero_left := ?_
              map_one_left := ?_ }⟩
    · intro x
      exact hr₀ (f x)
    · intro x
      rfl
  let v : F → E := fun x => if hx : x ∈ J.space then (Φ ⟨x, hx⟩).val else 0
  have hvval (x : J.space) : v x = (Φ x).val := by simp only [v, dif_pos x.property]
  have hv : ContinuousOn v J.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : J.space.domRestrict v = fun x => (Φ x).val := funext hvval
    rw [heq]
    exact continuous_subtype_val.comp Φ.continuous
  have hvmap : MapsTo v J.space K.space := by
    intro x hx
    rw [hvval ⟨x, hx⟩]
    exact (Φ ⟨x, hx⟩).property
  have hvavoid : v '' J.space ⊆ ((boundaryComplex 2 K).space)ᶜ := by
    rintro y ⟨x, hx, rfl⟩
    rw [hvval ⟨x, hx⟩]
    exact hrpos 1 zero_lt_one (f ⟨x, hx⟩)
  letI : Finite (boundaryComplex 2 K).faces := (boundaryComplex_faces_finite 2 K).to_subtype
  have hcompact : IsCompact (v '' J.space) :=
    (isPolyhedron_space J).isCompact.image_of_continuousOn hv
  obtain ⟨ε, hε, hεavoid⟩ := hcompact.exists_thickening_subset_open
    (isPolyhedron_space (boundaryComplex 2 K)).isClosed.isOpen_compl hvavoid
  obtain ⟨g, hg, hgmap, hdist, hhom⟩ :=
    exists_isPiecewiseAffineOn_mapsTo_dist_lt_homotopic J K hv hvmap hε
  have hgavoid (x : F) (hx : x ∈ J.space) : g x ∉ (boundaryComplex 2 K).space :=
    hεavoid (Metric.mem_thickening_iff.mpr ⟨v x, mem_image_of_mem v hx, hdist x hx⟩)
  have hvΦ : (⟨fun x : J.space => (⟨v x, hvmap x.property⟩ : K.space),
      hv.domRestrict.subtype_mk _⟩ : C(J.space, K.space)) = Φ := by
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (hvval x)
  rw [hvΦ] at hhom
  change Φ.Homotopic (PLLoopEssentialCircle.mapInto g hg hgmap) at hhom
  exact ⟨g, hg, hgmap, hgavoid, hpush.trans hhom⟩

variable {X : Type} [TopologicalSpace X]

/-- The chosen actual PL circle is disjoint from the original boundary,
and the detector and injection refer to its literal original inclusion. -/
theorem exists_interior_detected_circle_of_continuous_loop
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (f : C(K.space, X)) {x : K.space} (q : Path x x)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map f.continuous) ≠ 0) :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 K).space ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map
          (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩).continuous) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩) z) := by
  let C := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite C.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hCcircle : IsPLSphere 1 C.space := isPLSphere_simplexBoundary_std 1
  have hC : IsCombinatorialManifold 1 C := hCcircle.isCombinatorialManifold
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hCcircle
  let F₀ : C(C.space, K.space) := (pathToCircle q).comp (e.symm : C(C.space, loopCircle))
  let p : Path (e 0) (e 0) := circleGeneratorPath.map e.continuous
  have hbase : F₀ (e 0) = x := by
    change pathToCircle q (e.symm (e 0)) = x
    rw [e.symm_apply_apply, pathToCircle_zero]
  have hpmap : (((p.map F₀.continuous).map f.continuous).cast
      (congrArg f hbase).symm (congrArg f hbase).symm) = q.map f.continuous := by
    apply Path.ext
    funext t
    change f (F₀ (e ((t : ℝ) : loopCircle))) = f (q t)
    apply congrArg f
    change pathToCircle q (e.symm (e ((t : ℝ) : loopCircle))) = q t
    rw [e.symm_apply_apply, pathToCircle_coe]
  have hpnon : pathClass (k := ℚ) ((p.map F₀.continuous).map f.continuous) ≠ 0 := by
    intro hzero
    have hcast : pathClass (k := ℚ)
        (((p.map F₀.continuous).map f.continuous).cast
          (congrArg f hbase).symm (congrArg f hbase).symm) = 0 := by
      rw [pathClass_cast]
      exact hzero
    rw [hpmap] at hcast
    exact hq ((pathClass_eq_zero_iff _).mp hcast)
  obtain ⟨g, hg, hgmap, hgavoid, H⟩ := exists_interior_pl_homotopic K hK hor C F₀
  let G : C(C.space, K.space) := PLLoopEssentialCircle.mapInto g hg hgmap
  obtain ⟨H⟩ := H
  have hpG : fieldLoopHomologyClass (k := ℚ) (p.map (f.comp G).continuous) ≠ 0 := by
    intro hzero
    have hz : pathClass (k := ℚ) ((p.map G.continuous).map f.continuous) = 0 := by
      have h := (pathClass_eq_zero_iff _).mpr hzero
      simpa only [Path.map_map, ContinuousMap.coe_comp] using h
    exact hpnon ((AnnularDetectedCircleChoice.pathClass_map_homotopy_after H f p).trans hz)
  obtain ⟨J, hJK, hJ, hJimage, y, r, hr, hinj⟩ :=
    AnnularHomologicalPLCircle.exists_detected_circle_in_actual_image
      hC hCcircle.isConnected_one g hg hgmap K.space (subset_refl _) f p hpG
  have hJbd : Disjoint J (boundaryComplex 2 K).space := by
    apply Set.disjoint_left.mpr
    intro z hz hzb
    obtain ⟨w, hw, rfl⟩ := hJimage hz
    exact hgavoid w hw hzb
  exact ⟨J, hJK, hJ, hJbd, y, r, hr, hinj⟩

theorem exists_nonseparating_detected_circle_of_continuous_loop
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsPreconnected K.space)
    (hbdconn : IsPreconnected (boundaryComplex 2 K).space)
    (f : C(K.space, X)) {x : K.space} (q : Path x x)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map f.continuous) ≠ 0) :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 K).space ∧ IsPreconnected (K.space \ J) ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map
          (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩).continuous) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (f.comp ⟨Set.inclusion hJK, continuous_inclusion hJK⟩) z) := by
  obtain ⟨J, hJK, hJ, hJbd, y, r, hr, hi⟩ :=
    exists_interior_detected_circle_of_continuous_loop K hK hor f q hq
  exact ⟨J, hJK, hJ, hJbd,
    SurfaceDetectedNonseparation.isPreconnected_complement_of_detected_circle
      K hK hor hconn hbdconn hJ hJK hJbd f r hr,
    y, r, hr, hi⟩

/-- Nontrivial rational first homology alone supplies the input loop;
connectedness and all geometric choices refer to the actual surface. -/
theorem exists_nonseparating_detected_circle_of_nontrivial_homology
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    (hconn : IsConnected K.space)
    (hbdconn : IsPreconnected (boundaryComplex 2 K).space)
    [Nontrivial ((fieldSingularChains (k := ℚ) (X := K.space)).homology 1)] :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      Disjoint J (boundaryComplex 2 K).space ∧ IsPreconnected (K.space \ J) ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map (continuous_inclusion hJK)) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)) z) := by
  letI : PathConnectedSpace K.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace K hconn)
  obtain ⟨x⟩ := (inferInstance : Nonempty K.space)
  obtain ⟨q, hq⟩ :=
    AnnularHomologicalWalkTransport.exists_nonzero_loop_of_nontrivial_homology (k := ℚ) x
  have hq' : fieldLoopHomologyClass (k := ℚ)
      (q.map (ContinuousMap.id K.space).continuous) ≠ 0 := by
    have heq : q.map (ContinuousMap.id K.space).continuous = q := by
      apply Path.ext
      rfl
    rwa [heq]
  obtain ⟨J, hJK, hJ, hJbd, hJnonsep, y, r, hr, hi⟩ :=
    exists_nonseparating_detected_circle_of_continuous_loop
      K hK hor hconn.isPreconnected hbdconn (ContinuousMap.id K.space) q hq'
  exact ⟨J, hJK, hJ, hJbd, hJnonsep, y, r, hr, hi⟩

end RauzyN4.SurfaceDetectedCircleChoice
