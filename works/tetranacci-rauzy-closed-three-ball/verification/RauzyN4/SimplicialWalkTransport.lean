import RauzyN4.PinnedLoopCompatible

/-!
Push geometric edge walks through an actual simplicial map, including
maps which collapse some edges to vertices.  The resulting target walk
is constructed and its realization is homotopic to the mapped source
walk.  No edge-walk representative is assumed as an input.

The final lemma applies this to the generating cycle of a finite source
circle.  A non-null loop in the source therefore produces a non-null
closed walk in the literal target complex.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SimplicialWalkTransport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {A : Geometry.SimplicialComplex ℝ E} {K : Geometry.SimplicialComplex ℝ F}

def mapVertex (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    (u : A.vertices) : K.vertices :=
  ⟨φ u, by
    change ({φ (u : E)} : Finset F) ∈ K.faces
    simpa only [Finset.image_singleton] using hφ {(u : E)} u.property⟩

def mapSpace [FiniteDimensional ℝ E] [Finite A.faces]
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces) : C(A.space, K.space) :=
  { toFun := fun x => ⟨simplicialMap A φ x, simplicialMap_mapsTo A K φ hφ x.property⟩
    continuous_toFun :=
      (continuousOn_iff_continuous_restrict.mp
        (isPiecewiseAffineOn_simplicialMap A φ).continuousOn).subtype_mk _ }

theorem mapSpace_vertex [FiniteDimensional ℝ E] [Finite A.faces]
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces) (u : A.vertices) :
    mapSpace φ hφ (vertexPoint A u) = vertexPoint K (mapVertex φ hφ u) := by
  apply Subtype.ext
  change simplicialMap A φ ((vertexPoint A u : A.space) : E) =
    ((vertexPoint K (mapVertex φ hφ u) : K.space) : F)
  rw [vertexPoint_coe u, vertexPoint_coe (mapVertex φ hφ u)]
  exact simplicialMap_vertex A φ u.property

theorem simplicialMap_edgePath_apply [FiniteDimensional ℝ E]
    (φ : E → F) {u v : A.vertices} (h : (SimplicialComplex.edgeGraph A).Adj u v)
    (t : unitInterval) :
    simplicialMap A φ ((edgePath h t : A.space) : E) =
      (1 - (t : ℝ)) • φ u + (t : ℝ) • φ v := by
  obtain ⟨B, hB⟩ := exists_affineMap_eqOn_simplicialMap A φ (pair_mem_faces h)
  have hu : (u : E) ∈ convexHull ℝ (({(u : E), (v : E)} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hv : (v : E) ∈ convexHull ℝ (({(u : E), (v : E)} : Finset E) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have ht : ((edgePath h t : A.space) : E) ∈
      convexHull ℝ (({(u : E), (v : E)} : Finset E) : Set E) := by
    rw [← segment_eq_convexHull_pair, ← pathCarrier_edgePath h]
    exact ⟨t, rfl⟩
  have hBu : B u = φ u := (hB hu).symm.trans (simplicialMap_vertex A φ u.property)
  have hBv : B v = φ v := (hB hv).symm.trans (simplicialMap_vertex A φ v.property)
  calc
    simplicialMap A φ ((edgePath h t : A.space) : E) =
        B ((edgePath h t : A.space) : E) := hB ht
    _ = B ((1 - (t : ℝ)) • (u : E) + (t : ℝ) • (v : E)) :=
      congrArg B (edgePath_apply h t)
    _ = (1 - (t : ℝ)) • B u + (t : ℝ) • B v := by
      simpa only [AffineMap.lineMap_apply_module] using B.apply_lineMap (u : E) (v : E) (t : ℝ)
    _ = (1 - (t : ℝ)) • φ u + (t : ℝ) • φ v := by rw [hBu, hBv]

theorem walkPath_copy {u v u' v' : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u v) (hu : u = u') (hv : v = v') :
    walkPath (p.copy hu hv) = (walkPath p).cast
      (congrArg (vertexPoint K) hu).symm (congrArg (vertexPoint K) hv).symm := by
  cases hu
  cases hv
  rfl

/-- One source edge is sent either to a single target edge or to a
constant walk.  Constant target edges are not treated as graph edges. -/
theorem exists_walk_of_edge [FiniteDimensional ℝ E] [Finite A.faces]
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    {u v : A.vertices} (h : (SimplicialComplex.edgeGraph A).Adj u v) :
    ∃ p : (SimplicialComplex.edgeGraph K).Walk (mapVertex φ hφ u) (mapVertex φ hφ v),
      (walkPath p).Homotopic
        (((edgePath h).map (mapSpace φ hφ).continuous).cast
          (mapSpace_vertex φ hφ u).symm (mapSpace_vertex φ hφ v).symm) := by
  by_cases he : mapVertex φ hφ u = mapVertex φ hφ v
  · let p : (SimplicialComplex.edgeGraph K).Walk (mapVertex φ hφ u) (mapVertex φ hφ v) :=
      (Walk.nil : (SimplicialComplex.edgeGraph K).Walk
        (mapVertex φ hφ u) (mapVertex φ hφ u)).copy rfl he
    have heφ : φ (u : E) = φ (v : E) := congrArg Subtype.val he
    have hp : walkPath p =
        (((edgePath h).map (mapSpace φ hφ).continuous).cast
          (mapSpace_vertex φ hφ u).symm (mapSpace_vertex φ hφ v).symm) := by
      dsimp only [p]
      rw [walkPath_copy, walkPath_nil]
      apply Path.ext
      funext t
      apply Subtype.ext
      change ((vertexPoint K (mapVertex φ hφ u) : K.space) : F) =
        simplicialMap A φ ((edgePath h t : A.space) : E)
      rw [vertexPoint_coe (mapVertex φ hφ u)]
      change φ (u : E) = simplicialMap A φ ((edgePath h t : A.space) : E)
      rw [simplicialMap_edgePath_apply, ← heφ]
      simp only [← add_smul, sub_add_cancel, one_smul]
    refine ⟨p, ?_⟩
    rw [hp]
  · have hpair : ({(mapVertex φ hφ u : F), (mapVertex φ hφ v : F)} : Finset F) ∈ K.faces := by
      change ({φ (u : E), φ (v : E)} : Finset F) ∈ K.faces
      simpa only [Finset.image_insert, Finset.image_singleton] using hφ _ (pair_mem_faces h)
    have hadj : (SimplicialComplex.edgeGraph K).Adj (mapVertex φ hφ u) (mapVertex φ hφ v) :=
      ⟨he, hpair⟩
    have hp : edgePath hadj =
        (((edgePath h).map (mapSpace φ hφ).continuous).cast
          (mapSpace_vertex φ hφ u).symm (mapSpace_vertex φ hφ v).symm) := by
      apply Path.ext
      funext t
      apply Subtype.ext
      change ((edgePath hadj t : K.space) : F) =
        simplicialMap A φ ((edgePath h t : A.space) : E)
      rw [edgePath_apply hadj t]
      change (1 - (t : ℝ)) • φ u + (t : ℝ) • φ v =
        simplicialMap A φ ((edgePath h t : A.space) : E)
      exact (simplicialMap_edgePath_apply φ h t).symm
    refine ⟨Walk.cons hadj Walk.nil, ?_⟩
    rw [walkPath_cons, walkPath_nil, ← hp]
    exact Path.Homotopic.trans_refl _

/-- An actual target walk and an actual path homotopy are produced for
every source walk, without any injectivity assumption on the map. -/
theorem exists_walk_homotopic_map [FiniteDimensional ℝ E] [Finite A.faces]
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    {u v : A.vertices} (p : (SimplicialComplex.edgeGraph A).Walk u v) :
    ∃ q : (SimplicialComplex.edgeGraph K).Walk (mapVertex φ hφ u) (mapVertex φ hφ v),
      (walkPath q).Homotopic
        (((walkPath p).map (mapSpace φ hφ).continuous).cast
          (mapSpace_vertex φ hφ u).symm (mapSpace_vertex φ hφ v).symm) := by
  induction p with
  | @nil u =>
      refine ⟨Walk.nil, ?_⟩
      have hp :
          (((walkPath (Walk.nil : (SimplicialComplex.edgeGraph A).Walk u u)).map
            (mapSpace φ hφ).continuous).cast
              (mapSpace_vertex φ hφ u).symm (mapSpace_vertex φ hφ u).symm) =
            Path.refl (vertexPoint K (mapVertex φ hφ u)) := by
        rw [walkPath_nil]
        apply Path.ext
        funext t
        exact mapSpace_vertex φ hφ u
      rw [hp, walkPath_nil]
  | @cons u v w h p ih =>
      obtain ⟨r, hr⟩ := exists_walk_of_edge φ hφ h
      obtain ⟨q, hq⟩ := ih
      refine ⟨r.append q, (walkPath_append r q).trans ?_⟩
      rw [walkPath_cons, Path.map_trans,
        Path.cast_trans _ _ _ (mapSpace_vertex φ hφ v).symm _]
      exact hr.hcomp hq

theorem homotopic_refl_cast_iff {X : Type*} [TopologicalSpace X]
    {x y : X} (e : y = x) (p : Path x x) :
    (p.cast e e).Homotopic (Path.refl y) ↔ p.Homotopic (Path.refl x) := by
  cases e
  rfl

theorem null_loopZPow {X : Type*} [TopologicalSpace X]
    {x : X} {p : Path x x} (hp : p.Homotopic (Path.refl x)) (k : ℤ) :
    (loopZPow p k).Homotopic (Path.refl x) := by
  apply Path.Homotopic.Quotient.eq.mp
  change (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (loopZPow p k)) :
    FundamentalGroup X x) = 1
  have hp' : (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p) :
      FundamentalGroup X x) = 1 := Path.Homotopic.Quotient.eq.mpr hp
  rw [fromPath_loopZPow, hp', one_zpow]

/-- The usual cyclic-source argument, with basepoint change performed
inside the proof rather than assumed in the conclusion. -/
theorem null_all_loops_of_null_generator {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) {x y : X} {p : Path x x}
    (hgen : ∀ q : Path x x, ∃ k : ℤ, q.Homotopic (loopZPow p k))
    (hp : (p.map f.continuous).Homotopic (Path.refl (f x)))
    (hy : Joined x y) (q : Path y y) :
    (q.map f.continuous).Homotopic (Path.refl (f y)) := by
  obtain ⟨r⟩ := hy
  obtain ⟨k, hk⟩ := hgen ((r.trans q).trans r.symm)
  have hmap := hk.map f
  rw [loopZPow_map] at hmap
  have hnull := hmap.trans (null_loopZPow hp k)
  apply Path.Homotopic.Quotient.eq.mp
  change (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (q.map f.continuous)) :
    FundamentalGroup Y (f y)) = (1 : FundamentalGroup Y (f y))
  apply (fundamentalGroupChangeBasepoint (r.map f.continuous)).injective
  rw [map_one]
  have heq := Path.Homotopic.Quotient.eq.mpr hnull
  simpa only [Path.map_trans, ← Path.map_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk''_eq_mk,
    fundamentalGroupChangeBasepoint_apply,
    FundamentalGroup.one_def, Path.Homotopic.Quotient.mk_refl] using heq

/-- A non-null actual loop mapped from a finite source circle gives a
non-null closed edge walk in the same target image complex. -/
theorem exists_nonnull_closedWalk [FiniteDimensional ℝ E] [Finite A.faces]
    (hA : IsCombinatorialManifold 1 A) (hconn : IsConnected A.space)
    (φ : E → F) (hφ : ∀ s ∈ A.faces, s.image φ ∈ K.faces)
    {X : Type*} [TopologicalSpace X] (f : C(K.space, X))
    {y : A.space} (q : Path y y)
    (hq : ¬ (q.map (f.comp (mapSpace φ hφ)).continuous).Homotopic
      (Path.refl (f (mapSpace φ hφ y)))) :
    ∃ (u : K.vertices) (p : (SimplicialComplex.edgeGraph K).Walk u u),
      ¬ ((walkPath p).map f.continuous).Homotopic
        (Path.refl (f (vertexPoint K u))) := by
  obtain ⟨v, γ, hcyc, hspan, hgen⟩ := exists_cycle_generating_loops hA hconn
  obtain ⟨p, hp⟩ := exists_walk_homotopic_map φ hφ γ
  refine ⟨mapVertex φ hφ v, p, ?_⟩
  intro hnull
  have hpmap := hp.map f
  have hcast :
      (((walkPath γ).map (f.comp (mapSpace φ hφ)).continuous).cast
        (congrArg f (mapSpace_vertex φ hφ v)).symm
        (congrArg f (mapSpace_vertex φ hφ v)).symm).Homotopic
        (Path.refl (f (vertexPoint K (mapVertex φ hφ v)))) :=
    hpmap.symm.trans hnull
  have hγnull := (homotopic_refl_cast_iff
    (congrArg f (mapSpace_vertex φ hφ v)).symm
    ((walkPath γ).map (f.comp (mapSpace φ hφ)).continuous)).mp hcast
  letI : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace A hconn)
  exact hq (null_all_loops_of_null_generator (f.comp (mapSpace φ hφ)) hgen hγnull
    ⟨PathConnectedSpace.somePath _ y⟩ q)

end RauzyN4.SimplicialWalkTransport
