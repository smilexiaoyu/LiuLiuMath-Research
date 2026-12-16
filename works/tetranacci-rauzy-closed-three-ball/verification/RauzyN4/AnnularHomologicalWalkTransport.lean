import RauzyN4.AnnularHomologicalGraphCycle
import RauzyN4.SimplicialWalkTransport

/-!
An actual PL simplicial circle map carries any nonzero homology loop
to a target closed edge walk with nonzero homology.  The source generator,
target walk, basepoint changes, and path homotopies are constructed inside
the proof.  The detector is the actual field singular chain quotient.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularHomologicalWalkTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open AnnularHomologicalGraphCycle

variable {k X : Type} [Field k] [TopologicalSpace X]

/-- A nontrivial first field homology group supplies an actual based
loop with nonzero class, using the proved Hurewicz spanning theorem. -/
theorem exists_nonzero_loop_of_nontrivial_homology [PathConnectedSpace X]
    [Nontrivial ((fieldSingularChains (k := k) (X := X)).homology 1)] (x : X) :
    ∃ p : Path x x, fieldLoopHomologyClass (k := k) p ≠ 0 := by
  by_contra h
  have hzero : ∀ p : Path x x, fieldLoopHomologyClass (k := k) p = 0 := by
    intro p
    by_contra hp
    exact h ⟨p, hp⟩
  have hall : ∀ a : FundamentalGroup X x, (fieldHurewiczOne (k := k) x a).toAdd = 0 := by
    intro a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p => exact hzero p
  have hle : Submodule.span k
      (Set.range (fun a => (fieldHurewiczOne (k := k) x a).toAdd)) ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, rfl⟩
    exact hall a
  rw [fieldHurewiczOne_span_range] at hle
  exact top_ne_bot (le_antisymm hle bot_le)

theorem zero_all_loops_of_zero_generator {Y : Type} [TopologicalSpace Y]
    (f : C(X, Y)) {x y : X} {p : Path x x}
    (hgen : ∀ q : Path x x, ∃ n : ℤ, q.Homotopic (loopZPow p n))
    (hp : pathClass (k := k) (p.map f.continuous) = 0)
    (hy : Joined x y) (q : Path y y) :
    pathClass (k := k) (q.map f.continuous) = 0 := by
  obtain ⟨r⟩ := hy
  obtain ⟨n, hn⟩ := hgen ((r.trans q).trans r.symm)
  have h := pathClass_homotopic (k := k) (hn.map f)
  rw [Path.map_trans, Path.map_trans, ← Path.map_symm, pathClass_conjugate,
    loopZPow_map, pathClass_loopZPow, hp, zsmul_zero] at h
  exact h

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Geometry.SimplicialComplex ℝ E} {K : Geometry.SimplicialComplex ℝ F}

/-- This transports the nonzero detector, including collapsed source
edges, and does not assume an edge-walk representative as input. -/
theorem exists_nonzero_closedWalk [Finite A.faces]
    (hA : IsCombinatorialManifold 1 A) (hconn : IsConnected A.space)
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    (f : C(K.space, X)) {y : A.space} (q : Path y y)
    (hq : fieldLoopHomologyClass (k := k)
      (q.map (f.comp (SimplicialWalkTransport.mapSpace φ hφ)).continuous) ≠ 0) :
    ∃ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      fieldLoopHomologyClass (k := k) ((walkPath p).map f.continuous) ≠ 0 := by
  obtain ⟨v, γ, hcyc, hspan, hgen⟩ := exists_cycle_generating_loops hA hconn
  obtain ⟨p, hp⟩ := SimplicialWalkTransport.exists_walk_homotopic_map φ hφ γ
  refine ⟨SimplicialWalkTransport.mapVertex φ hφ v, p, ?_⟩
  intro hzero
  have hpzero := (pathClass_eq_zero_iff _).mpr hzero
  have hmap := pathClass_homotopic (k := k) (hp.map f)
  have hcastzero : pathClass (k := k)
      (((walkPath γ).map
        (f.comp (SimplicialWalkTransport.mapSpace φ hφ)).continuous).cast
          (congrArg f (SimplicialWalkTransport.mapSpace_vertex φ hφ v)).symm
          (congrArg f (SimplicialWalkTransport.mapSpace_vertex φ hφ v)).symm) = 0 :=
    hmap.symm.trans hpzero
  rw [pathClass_cast] at hcastzero
  letI : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace A hconn)
  exact hq ((pathClass_eq_zero_iff _).mp
    (zero_all_loops_of_zero_generator
      (f.comp (SimplicialWalkTransport.mapSpace φ hφ)) hgen hcastzero
      ⟨PathConnectedSpace.somePath _ y⟩ q))

end RauzyN4.AnnularHomologicalWalkTransport
