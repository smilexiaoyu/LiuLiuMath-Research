import RauzyN4.NontrivialGraphCycle

/-!
Realize a simple cycle in an actual finite-dimensional geometric complex
as an actual PL circle in that complex.  The realization uses an ordinary
planar polygon with the same number of vertices, sends its vertices to
the cycle vertices, and extends simplicially.  Every edge of the original
cycle is contained in the resulting circle.
-/
noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open LeanEval.Topology.ClassificationOfSurfaces.Moise

namespace RauzyN4.GraphCyclePLCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Geometry.SimplicialComplex ℝ E}

/-- A geometric simple cycle is carried by an actual PL circle in the
same complex, with every traversed edge retained. -/
theorem exists_isPLSphere_one_of_isCycle {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u) (hp : p.IsCycle) :
    ∃ J : Set E, IsPLSphere 1 J ∧ J ⊆ K.space ∧ arcCarrier p ⊆ J := by
  obtain ⟨Q, hQn⟩ := exists_polygonalCircle_n hp.three_le_length
  let A := polygonComplex Q
  letI : Finite A.faces := (polygonComplex_faces_finite Q).to_subtype
  have hn : 3 ≤ Q.n := Q.three_le
  letI : NeZero Q.n := ⟨by omega⟩
  let v : ZMod Q.n → E := fun i => (p.getVert i.val : E)
  have hstep (i : ZMod Q.n) : p.getVert (i + 1).val = p.getVert (i.val + 1) := by
    rw [ZMod.val_add, ZMod.val_one'' (by omega)]
    by_cases hi : i.val + 1 < Q.n
    · rw [Nat.mod_eq_of_lt hi]
    · have hi' : i.val + 1 = Q.n := by have := i.val_lt; omega
      rw [hi', Nat.mod_self, hQn, p.getVert_zero, p.getVert_length]
  have hv : Function.Injective v := by
    intro i j hij
    apply ZMod.val_injective Q.n
    exact hp.getVert_injOn'
      (by change i.val ≤ p.length - 1; have := i.val_lt; omega)
      (by change j.val ≤ p.length - 1; have := j.val_lt; omega)
      (Subtype.val_injective hij)
  have he (i : ZMod Q.n) : {v i, v (i + 1)} ∈ K.faces := by
    dsimp [v]
    rw [hstep]
    exact (p.adj_getVert_succ (by have := i.val_lt; omega)).2
  let φ : LeanEval.Topology.ClassificationOfSurfaces.Moise.Plane → E := fun x =>
    if hx : x ∈ A.vertices then v ((polygonVertexEquiv Q).symm ⟨x, hx⟩) else 0
  have hφx (x : A.vertices) : φ x = v ((polygonVertexEquiv Q).symm x) := by
    simp only [φ, dif_pos x.property]
    rfl
  have hφQ (i : ZMod Q.n) : φ (Q.vertex i) = v i := by
    calc
      φ (Q.vertex i) = v ((polygonVertexEquiv Q).symm ((polygonVertexEquiv Q) i)) :=
        hφx ((polygonVertexEquiv Q) i)
      _ = v i := by rw [Equiv.symm_apply_apply]
  have hφinj : InjOn φ A.vertices := by
    intro x hx y hy hxy
    have hi : (polygonVertexEquiv Q).symm ⟨x, hx⟩ =
        (polygonVertexEquiv Q).symm ⟨y, hy⟩ := by
      apply hv
      rw [← hφx ⟨x, hx⟩, ← hφx ⟨y, hy⟩]
      exact hxy
    exact congrArg Subtype.val ((polygonVertexEquiv Q).symm.injective hi)
  have hfaces : ∀ s ∈ A.faces, s.image φ ∈ K.faces := by
    intro s hs
    obtain ⟨t, ht, rfl⟩ := (mem_polygonComplex_faces_iff Q).mp hs
    obtain ⟨htne, i, hti⟩ := Q.mem_edgeFaces_iff.mp ht
    have himage : (t.image Q.vertex).image φ = t.image v := by
      rw [Finset.image_image]
      congr 1
      exact funext hφQ
    rw [himage]
    apply K.down_closed (he i)
    · intro z hz
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hz
      rcases Finset.mem_insert.mp (hti ha) with ha | ha
      · subst a
        exact Finset.mem_insert_self _ _
      · have ha' : a = i + 1 := Finset.mem_singleton.mp ha
        subst a
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · exact htne.image v
  have hmapinj : InjOn (simplicialMap A φ) A.space :=
    injOn_simplicialMap_of_injOn_vertices A K φ hφinj hfaces
  have hmapPL : IsPLHomeomorphOn (simplicialMap A φ) A.space
      (simplicialMap A φ '' A.space) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn (isPolyhedron_space A)
      (isPiecewiseAffineOn_simplicialMap A φ) hmapinj.bijOn_image
  have hA : IsPLSphere 1 A.space := by
    rw [show A = polygonComplex Q from rfl, polygonComplex_space]
    exact isPLSphere_one_carrier Q
  have hseg (i : ZMod Q.n) : segment ℝ (v i) (v (i + 1)) ⊆
      simplicialMap A φ '' A.space := by
    letI : DecidableEq LeanEval.Topology.ClassificationOfSurfaces.Moise.Plane :=
      Classical.decEq _
    have hs : {Q.vertex i, Q.vertex (i + 1)} ∈ A.faces :=
      (polygonVertex_adj_add_one Q i).2
    have himage := image_convexHull_simplicialMap_of_finiteDimensional A φ hs
    simp only [Finset.image_insert, Finset.image_singleton, hφQ,
      Finset.coe_pair, convexHull_pair] at himage
    rw [← himage]
    have hsource : segment ℝ (Q.vertex i) (Q.vertex (i + 1)) ⊆ A.space := by
      simpa only [Finset.coe_pair, convexHull_pair] using A.convexHull_subset_space hs
    exact image_mono hsource
  have hedge (a b : K.vertices) (hab : s(a, b) ∈ p.edges) :
      segment ℝ (a : E) (b : E) ⊆ simplicialMap A φ '' A.space := by
    obtain ⟨k, hk, hklt⟩ := p.toSubgraph_adj_iff.mp
      (Walk.adj_toSubgraph_iff_mem_edges.mpr hab)
    have h0 : v (k : ZMod Q.n) = (p.getVert k : E) := by
      dsimp [v]
      rw [ZMod.val_natCast_of_lt (by omega)]
    have h1 : v ((k : ZMod Q.n) + 1) = (p.getVert (k + 1) : E) := by
      dsimp [v]
      rw [hstep, ZMod.val_natCast_of_lt (by omega)]
    have hsub := hseg (k : ZMod Q.n)
    rw [h0, h1] at hsub
    rcases Sym2.eq_iff.mp hk with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · simpa only [ha, hb] using hsub
    · simpa only [ha, hb, segment_symm] using hsub
  refine ⟨simplicialMap A φ '' A.space, hA.of_isPLHomeomorphOn hmapPL, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact simplicialMap_mapsTo A K φ hfaces hx
  · intro x hx
    obtain ⟨a, b, hab, hxab⟩ := exists_edge_of_mem_arcCarrier p
      (by have := hp.three_le_length; omega) x hx
    exact hedge a b hab hxab

/-- A cycle whose carrier lies in a simply connected subspace is null
after mapping to any target.  This is used to exclude a PL filling disk. -/
theorem mapped_walk_null_of_carrier_subset {X : Type*} [TopologicalSpace X]
    (T : Set E) (hKT : K.space ⊆ T) (f : C(T, X)) {u : K.vertices}
    (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (D : Set E) [SimplyConnectedSpace D] (hDT : D ⊆ T)
    (hcar : arcCarrier p ⊆ D) :
    ((walkPath p).map
      (f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩).continuous).Homotopic
      (Path.refl (f (inclusion hKT (vertexPoint K u)))) := by
  have hbase : ((vertexPoint K u : K.space) : E) ∈ D := by
    rw [vertexPoint_coe]
    exact hcar (mem_arcCarrier_of_mem_support p p.start_mem_support)
  let b : D := ⟨((vertexPoint K u : K.space) : E), hbase⟩
  have hs : (((arcPath p) 0 : K.space) : E) = ((vertexPoint K u : K.space) : E) :=
    congrArg (fun z : K.space => (z : E)) (arcPath p).source
  have ht : (((arcPath p) 1 : K.space) : E) = ((vertexPoint K u : K.space) : E) :=
    congrArg (fun z : K.space => (z : E)) (arcPath p).target
  let q : Path b b :=
    { toFun := fun t => ⟨((arcPath p) t : E), hcar ⟨t, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp (arcPath p).continuous).subtype_mk _
      source' := Subtype.ext hs
      target' := Subtype.ext ht }
  let ι : C(D, T) := ⟨inclusion hDT, continuous_inclusion hDT⟩
  let F : C(K.space, X) := f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩
  have hq : q.map (f.comp ι).continuous = (arcPath p).map F.continuous := by
    apply Path.ext
    funext t
    rfl
  have hnull := (SimplyConnectedSpace.paths_homotopic q (Path.refl b)).map (f.comp ι)
  have href : (Path.refl b).map (f.comp ι).continuous = Path.refl ((f.comp ι) b) := by
    apply Path.ext
    rfl
  rw [hq, href] at hnull
  exact ((homotopic_walkPath_arcPath p).map F).trans hnull

/-- Nontriviality in the original target produces an essential actual
PL circle inside the original graph support. -/
theorem exists_essential_isPLSphere_one_of_not_homotopic_refl
    {X : Type*} [TopologicalSpace X]
    (T : Set E) (hKT : K.space ⊆ T) (f : C(T, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : ¬ ((walkPath p).map
      (f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩).continuous).Homotopic
      (Path.refl (f (inclusion hKT (vertexPoint K u))))) :
    ∃ J : Set E, IsPLSphere 1 J ∧ J ⊆ K.space ∧
      ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
        D ⊆ T ∧ r '' stdSimplexBoundary 2 = J := by
  let F : C(K.space, X) := f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩
  obtain ⟨v, q, hq, hnon⟩ :=
    NontrivialGraphCycle.exists_isCycle_of_not_homotopic_refl F p hp
  obtain ⟨J, hJ, hJK, hcar⟩ := exists_isPLSphere_one_of_isCycle q hq
  refine ⟨J, hJ, hJK, ?_⟩
  rintro ⟨D, r, hr, hDT, hrJ⟩
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  letI : SimplyConnectedSpace D := hD.simplyConnectedSpace
  have hJD : J ⊆ D := by
    rw [← hrJ]
    rintro _ ⟨x, hx, rfl⟩
    exact hr.bijOn.mapsTo hx.1
  exact hnon (mapped_walk_null_of_carrier_subset T hKT f q D hDT (hcar.trans hJD))

end RauzyN4.GraphCyclePLCircle
