import RauzyN4.SimplicialFreeLoopWalk

/-!
Every specified continuous free loop in a finite geometric complex has
a closed edge-walk representative in THAT SAME complex.  Only the
source circle is subdivided.  The straight-line homotopy stays in the
carrier simplex of each point of the original loop.

This is the missing consumer for the annular cocycle choice: it removes
the external `hrep` input for the original late loop.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ContinuousFreeLoopWalk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : Geometry.SimplicialComplex ℝ E} [Finite K.faces]

/-- The representative is produced for the specified original loop,
without assuming nontriviality, piecewise linearity, or a simple image.
The target triangulation and the loop are kept fixed. -/
theorem exists_closedWalk_representative (γ : freeLoop K.space) :
    ∃ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      γ.Homotopic (pathToCircle (walkPath p)) := by
  let A : Geometry.SimplicialComplex ℝ (Fin 3 → ℝ) :=
    simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite A.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hAspace : A.space = stdSimplexBoundary 2 := simplexBoundary_stdVertices_space 1
  have hstd : IsPolyhedron (stdSimplexBoundary 2) := by
    rw [← hAspace]
    exact isPolyhedron_space A
  have hAsp : IsPLSphere 1 A.space := by
    rw [hAspace]
    exact ⟨id, hstd.isPLHomeomorphOn_id⟩
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hAsp
  let Φ : C(A.space, K.space) := γ.comp (e.symm : C(A.space, loopCircle))
  let f : (Fin 3 → ℝ) → E := fun x =>
    if hx : x ∈ A.space then (Φ ⟨x, hx⟩ : E) else 0
  have hfval (x : A.space) : f x = (Φ x : E) := by
    dsimp only [f]
    rw [dif_pos x.property]
  have hf : ContinuousOn f A.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hres : A.space.domRestrict f = fun x => (Φ x : E) := funext hfval
    rw [hres]
    exact continuous_subtype_val.comp Φ.continuous
  have hmap : MapsTo f A.space K.space := by
    intro x hx
    rw [hfval ⟨x, hx⟩]
    exact (Φ ⟨x, hx⟩).property
  obtain ⟨B, φ, hB, hBfin, hφ, hclose⟩ :=
    exists_isSubdivision_simplicialApproximation A K hf hmap
  letI : Finite B.faces := hBfin.to_subtype
  have hBsp : IsPLSphere 1 B.space := by rw [hB.space_eq]; exact hAsp
  let δ : freeLoop B.space :=
    (⟨inclusion hB.space_eq.symm.subset,
      continuous_inclusion hB.space_eq.symm.subset⟩ : C(A.space, B.space)).comp
        (e : C(loopCircle, A.space))
  let G : freeLoop K.space := (SimplicialWalkTransport.mapSpace φ hφ).comp δ
  have hfe (θ : loopCircle) : f (e θ) = (γ θ : E) := by
    rw [hfval]
    change (γ (e.symm (e θ)) : E) = (γ θ : E)
    rw [e.symm_apply_apply]
  have hGclose (θ : loopCircle) : (G θ : E) ∈
      convexHull ℝ ((carrierFace K (γ θ : E) : Finset E) : Set E) := by
    change simplicialMap B φ (e θ) ∈
      convexHull ℝ ((carrierFace K (γ θ : E) : Finset E) : Set E)
    rw [← hfe θ]
    exact hclose (e θ) (e θ).property
  have hγc : Continuous (fun θ => (γ θ : E)) :=
    continuous_subtype_val.comp γ.continuous
  have hGc : Continuous (fun θ => (G θ : E)) :=
    continuous_subtype_val.comp G.continuous
  have hhom : γ.Homotopic G := by
    refine ⟨{
      toFun := fun q =>
        ⟨(1 - (q.1 : ℝ)) • (γ q.2 : E) + (q.1 : ℝ) • (G q.2 : E), ?_⟩
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · exact K.convexHull_subset_space (carrierFace_mem (γ q.2).property)
        ((convex_convexHull ℝ _)
          (mem_convexHull_carrierFace (γ q.2).property) (hGclose q.2)
          (sub_nonneg.mpr q.1.property.2) q.1.property.1 (by ring))
    · apply Continuous.subtype_mk
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (hγc.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul (hGc.comp continuous_snd))
    · intro θ
      apply Subtype.ext
      change (1 - (0 : ℝ)) • (γ θ : E) + (0 : ℝ) • (G θ : E) = (γ θ : E)
      simp only [sub_zero, one_smul, zero_smul, add_zero]
    · intro θ
      apply Subtype.ext
      change (1 - (1 : ℝ)) • (γ θ : E) + (1 : ℝ) • (G θ : E) = (G θ : E)
      simp only [sub_self, zero_smul, one_smul, zero_add]
  obtain ⟨u, p, hp⟩ := SimplicialFreeLoopWalk.exists_closedWalk_representative
    hBsp.isCombinatorialManifold hBsp.isConnected φ hφ δ
  exact ⟨u, p, hhom.trans hp⟩

end RauzyN4.ContinuousFreeLoopWalk
