import RauzyN4.SimplicialWalkTransport

/-!
Produce a closed edge-walk representative of any free loop mapped from
a finite source circle through an actual simplicial map.  Neither a
representative nor a choice of its winding number is supplied.  The
source generating cycle, the integer power, the change of basepoint,
and collapsed target edges are handled inside the proof.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SimplicialFreeLoopWalk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

theorem conjugate_free_loop {X : Type*} [TopologicalSpace X] {x y : X}
    (p : Path x y) (q : Path y y) :
    (pathToCircle (p.trans (q.trans p.symm))).Homotopic (pathToCircle q) := by
  apply (pathToCircle_trans_homotopic_comm p (q.trans p.symm)).trans
  apply pathToCircle_homotopic
  exact (Path.Homotopic.trans_assoc q p.symm p).trans
    (((Path.Homotopic.refl q).hcomp (Path.Homotopic.symm_trans p)).trans
      (Path.Homotopic.trans_refl q))

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Geometry.SimplicialComplex ℝ E} [Finite A.faces]
  {K : Geometry.SimplicialComplex ℝ F}

/-- The actual mapped free loop has an actual edge-walk representative
in the literal target complex. -/
theorem exists_closedWalk_representative
    (hA : IsCombinatorialManifold 1 A) (hconn : IsConnected A.space)
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    (δ : freeLoop A.space) :
    ∃ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ((SimplicialWalkTransport.mapSpace φ hφ).comp δ).Homotopic
        (pathToCircle (walkPath p)) := by
  obtain ⟨v, γ, hcyc, hspan, hgen⟩ := exists_cycle_generating_loops hA hconn
  letI : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace A hconn)
  let q := circleToPath (⟨δ, rfl⟩ : basedCircleLoop (δ 0))
  let r : Path (vertexPoint A v) (δ 0) := PathConnectedSpace.somePath _ _
  have hqδ : pathToCircle q = δ :=
    congrArg Subtype.val ((basedPathCircleHomeomorph (δ 0)).apply_symm_apply ⟨δ, rfl⟩)
  obtain ⟨k, hk⟩ := hgen (r.trans (q.trans r.symm))
  let σ := closedWalkZPow γ k
  have hconj : (pathToCircle (r.trans (q.trans r.symm))).Homotopic δ := by
    have hc := conjugate_free_loop r q
    rwa [hqδ] at hc
  have hsrc : δ.Homotopic (pathToCircle (walkPath σ)) :=
    hconj.symm.trans (pathToCircle_homotopic
      (hk.trans (walkPath_closedWalkZPow γ k).symm))
  obtain ⟨p, hp⟩ := SimplicialWalkTransport.exists_walk_homotopic_map φ hφ σ
  have hcast :
      pathToCircle (((walkPath σ).map (SimplicialWalkTransport.mapSpace φ hφ).continuous).cast
        (SimplicialWalkTransport.mapSpace_vertex φ hφ v).symm
        (SimplicialWalkTransport.mapSpace_vertex φ hφ v).symm) =
      (SimplicialWalkTransport.mapSpace φ hφ).comp (pathToCircle (walkPath σ)) := by
    apply ContinuousMap.ext
    intro θ
    obtain ⟨t, rfl⟩ := unitInterval_to_loopCircle_surjective θ
    simp only [ContinuousMap.comp_apply, pathToCircle_coe]
    rfl
  have hp' := pathToCircle_homotopic hp
  rw [hcast] at hp'
  exact ⟨SimplicialWalkTransport.mapVertex φ hφ v, p,
    ((ContinuousMap.Homotopic.refl (SimplicialWalkTransport.mapSpace φ hφ)).comp hsrc).trans
      hp'.symm⟩

end RauzyN4.SimplicialFreeLoopWalk
