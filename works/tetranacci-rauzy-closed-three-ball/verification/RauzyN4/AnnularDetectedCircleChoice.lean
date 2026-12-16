import RauzyN4.AnnularHomologicalPLCircle

/-!
Choose an actual π₁-injective PL circle from a nonzero rational first
homology loop of a finite polyhedron.  The input loop is arbitrary and
continuous.  It is represented on an actual standard polygon, approximated
simplicially in the actual target complex, and compared by the explicit
carrier-face straight homotopy before the finite-graph extraction.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDetectedCircleChoice

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

open AnnularHomologicalGraphCycle

/-- Homotopic maps have the same detected value on every source loop.
The basepoint track cancels in C₁ / im ∂₂, so it need not be fixed. -/
theorem pathClass_map_homotopy_after
    {k X Y Z : Type} [Field k]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {F G : C(X, Y)} (H : F.Homotopy G) (f : C(Y, Z))
    {x : X} (p : Path x x) :
    pathClass (k := k) ((p.map F.continuous).map f.continuous) =
      pathClass (k := k) ((p.map G.continuous).map f.continuous) := by
  have h := pathClass_homotopic (k := k)
    ((Path.Homotopic.map_trans_evalAt H p).map f)
  rw [Path.map_trans, Path.map_trans, pathClass_trans, pathClass_trans] at h
  apply add_right_cancel
  exact h.trans (add_comm _ _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- No PL regularity or graph representative of the input loop is
assumed.  The actual selected circle has an injective π₁ map at every
basepoint, with a nonzero homology loop retained as evidence. -/
theorem exists_detected_circle_of_continuous_loop
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    {X : Type} [TopologicalSpace X] (f : C(K.space, X))
    {x : K.space} (q : Path x x)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map f.continuous) ≠ 0) :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map
          (f.comp ⟨inclusion hJK, continuous_inclusion hJK⟩).continuous) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (f.comp ⟨inclusion hJK, continuous_inclusion hJK⟩) z) := by
  let C := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite C.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hCcircle : IsPLSphere 1 C.space := isPLSphere_simplexBoundary_std 1
  have hC : IsCombinatorialManifold 1 C := hCcircle.isCombinatorialManifold
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hCcircle
  let F : C(C.space, K.space) := (pathToCircle q).comp (e.symm : C(C.space, loopCircle))
  let p : Path (e 0) (e 0) := circleGeneratorPath.map e.continuous
  have hbase : F (e 0) = x := by
    change pathToCircle q (e.symm (e 0)) = x
    rw [e.symm_apply_apply, pathToCircle_zero]
  have hpmap : (((p.map F.continuous).map f.continuous).cast
      (congrArg f hbase).symm (congrArg f hbase).symm) = q.map f.continuous := by
    apply Path.ext
    funext t
    change f (F (e ((t : ℝ) : loopCircle))) = f (q t)
    apply congrArg f
    change pathToCircle q (e.symm (e ((t : ℝ) : loopCircle))) = q t
    rw [e.symm_apply_apply, pathToCircle_coe]
  have hpnon : pathClass (k := ℚ) ((p.map F.continuous).map f.continuous) ≠ 0 := by
    intro hzero
    have hcast : pathClass (k := ℚ)
        (((p.map F.continuous).map f.continuous).cast
          (congrArg f hbase).symm (congrArg f hbase).symm) = 0 := by
      rw [pathClass_cast]
      exact hzero
    rw [hpmap] at hcast
    exact hq ((pathClass_eq_zero_iff _).mp hcast)
  let v : (Fin 3 → ℝ) → E := fun z =>
    if hz : z ∈ C.space then (F ⟨z, hz⟩ : E) else 0
  have hv (z : C.space) : v z = (F z : E) := by
    simp only [v, dif_pos z.property]
  have hvcont : ContinuousOn v C.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp F.continuous).congr fun z => (hv z).symm
  have hvmap : MapsTo v C.space K.space := by
    intro z hz
    rw [hv ⟨z, hz⟩]
    exact (F ⟨z, hz⟩).property
  obtain ⟨A, φ, hAC, hAfin, hfaces, hclose⟩ :=
    exists_isSubdivision_simplicialApproximation C K hvcont hvmap
  letI : Finite A.faces := hAfin.to_subtype
  let g : (Fin 3 → ℝ) → E := simplicialMap A φ
  have hg : IsPiecewiseAffineOn g C.space := by
    rw [← hAC.space_eq]
    exact isPiecewiseAffineOn_simplicialMap A φ
  have hgmap : MapsTo g C.space K.space := by
    rw [← hAC.space_eq]
    exact simplicialMap_mapsTo A K φ hfaces
  let G : C(C.space, K.space) := PLLoopEssentialCircle.mapInto g hg hgmap
  have hmem : ∀ z : unitInterval × C.space,
      (1 - (z.1 : ℝ)) • (F z.2 : E) + (z.1 : ℝ) • g z.2 ∈ K.space := by
    intro z
    apply K.convexHull_subset_space (carrierFace_mem (F z.2).property)
    have hgface : g z.2 ∈ convexHull ℝ
        ((carrierFace K (F z.2) : Finset E) : Set E) := by
      have h := hclose z.2 z.2.property
      rw [hv z.2] at h
      exact h
    exact (convex_convexHull ℝ _) (mem_convexHull_carrierFace (F z.2).property)
      hgface (by linarith [z.1.2.2]) z.1.2.1 (by ring)
  let H : F.Homotopy G :=
    { toFun := fun z =>
        ⟨(1 - (z.1 : ℝ)) • (F z.2 : E) + (z.1 : ℝ) • g z.2, hmem z⟩
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          ((continuous_subtype_val.comp F.continuous).comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            ((continuousOn_iff_continuous_domRestrict.mp hg.continuousOn).comp continuous_snd))
      map_zero_left := by intro z; apply Subtype.ext; simp
      map_one_left := by intro z; apply Subtype.ext; simp [G, PLLoopEssentialCircle.mapInto] }
  have hpG : fieldLoopHomologyClass (k := ℚ)
      (p.map (f.comp G).continuous) ≠ 0 := by
    intro hzero
    have hz : pathClass (k := ℚ) ((p.map G.continuous).map f.continuous) = 0 := by
      have h := (pathClass_eq_zero_iff _).mpr hzero
      simpa only [Path.map_map, ContinuousMap.coe_comp] using h
    exact hpnon ((pathClass_map_homotopy_after H f p).trans hz)
  obtain ⟨J, hJK, hJ, hJimage, y, r, hr, hinj⟩ :=
    AnnularHomologicalPLCircle.exists_detected_circle_in_actual_image
      hC hCcircle.isConnected_one g hg hgmap K.space (subset_refl _) f p hpG
  exact ⟨J, hJK, hJ, y, r, hr, hinj⟩

/-- Positive first rational homology of an actual finite connected
polyhedron yields an actual PL circle with injective inclusion on π₁. -/
theorem exists_detected_circle_of_nontrivial_homology
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    [PathConnectedSpace K.space]
    [Nontrivial ((fieldSingularChains (k := ℚ) (X := K.space)).homology 1)] :
    ∃ (J : Set E) (hJK : J ⊆ K.space), IsPLSphere 1 J ∧
      ∃ (y : J) (r : Path y y),
        fieldLoopHomologyClass (k := ℚ) (r.map (continuous_inclusion hJK)) ≠ 0 ∧
        ∀ z : J, Function.Injective (FundamentalGroup.map
          (⟨inclusion hJK, continuous_inclusion hJK⟩ : C(J, K.space)) z) := by
  obtain ⟨x⟩ := (inferInstance : Nonempty K.space)
  obtain ⟨q, hq⟩ :=
    AnnularHomologicalWalkTransport.exists_nonzero_loop_of_nontrivial_homology (k := ℚ) x
  have hq' : fieldLoopHomologyClass (k := ℚ)
      (q.map (ContinuousMap.id K.space).continuous) ≠ 0 := by
    have heq : q.map (ContinuousMap.id K.space).continuous = q := by
      apply Path.ext
      rfl
    rwa [heq]
  obtain ⟨J, hJK, hJ, y, r, hr, hinj⟩ :=
    exists_detected_circle_of_continuous_loop K (ContinuousMap.id K.space) q hq'
  exact ⟨J, hJK, hJ, y, r, hr, hinj⟩

end RauzyN4.AnnularDetectedCircleChoice
