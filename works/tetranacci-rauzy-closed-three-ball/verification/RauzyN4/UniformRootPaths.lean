import RauzyN4.RootLocalPaths

/-! Uniform, original-valued small paths. The quantifier order is uniform over
ALL points of each root contact, including multi-address and periodic points. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

theorem compact_locallyPathConnected_uniform_paths {X : Type*} [MetricSpace X]
    [CompactSpace X] [LocallyPathConnectedSpace X] :
    ∀ ε>0,∃ δ>0,∀ x y : X,dist x y<δ → JoinedIn (Metric.ball x ε) x y := by
  classical
  intro ε hε
  have hv (x : X) : ∃ V ∈ 𝓝 x,IsPathConnected V ∧ V ⊆ Metric.ball x (ε/2) := by
    obtain ⟨V,⟨hV,hpath⟩,hsub⟩ :=
      (LocallyPathConnectedSpace.path_connected_basis x).mem_iff.mp
        (Metric.ball_mem_nhds x (half_pos hε))
    exact ⟨V,hV,hpath,hsub⟩
  choose V hV hpath hsub using hv
  have hcover : (Set.univ : Set X) ⊆ ⋃ x : X,interior (V x) := by
    intro x _
    exact mem_iUnion.mpr ⟨x,mem_interior_iff_mem_nhds.mpr (hV x)⟩
  obtain ⟨δ,hδ,hballs⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun x => isOpen_interior) hcover
  refine ⟨δ,hδ,?_⟩
  intro x y hxy
  obtain ⟨z,hz⟩ := hballs x (mem_univ x)
  have hx : x ∈ V z := interior_subset (hz (Metric.mem_ball_self hδ))
  have hy : y ∈ V z := interior_subset (hz (by rwa [Metric.mem_ball,dist_comm]))
  apply ((hpath z).joinedIn x hx y hy).mono
  intro a ha
  have ha' : dist a z<ε/2 := hsub z ha
  have hx' : dist x z<ε/2 := hsub z hx
  rw [Metric.mem_ball]
  have hh := dist_triangle a z x
  rw [dist_comm z x] at hh
  linarith

/-- A path in the ACTUAL original root, with an ambient radius bound. -/
theorem rootContact_uniform_small_paths (r : Fin 12) :
    ∀ ε>0,∃ δ>0,∀ x ∈ rootContact r,∀ y ∈ rootContact r,
      dist x y<δ → ∃ p : Path x y,∀ t,p t ∈ rootContact r ∧ dist (p t) x<ε := by
  letI : CompactSpace (rootContact r) := isCompact_iff_compactSpace.mp (rootContact_isCompact r)
  letI := rootContact_locallyPathConnectedSpace r
  intro ε hε
  obtain ⟨δ,hδ,hpath⟩ := compact_locallyPathConnected_uniform_paths (X := rootContact r) ε hε
  refine ⟨δ,hδ,?_⟩
  intro x hx y hy hxy
  let a : rootContact r := ⟨x,hx⟩
  let b : rootContact r := ⟨y,hy⟩
  obtain ⟨p,hp⟩ := hpath a b hxy
  refine ⟨p.map continuous_subtype_val,?_⟩
  intro t
  exact ⟨(p t).property,hp t⟩

end RauzyN4
