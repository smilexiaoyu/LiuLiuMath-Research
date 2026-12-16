import RauzyN4.BingTransverseMarkedFlags
import DifferentialGeometry.Topology.Manifold.PuncturedConnected

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteFlagMarks

local notation "E" => EuclideanSpace ℝ (Fin 3)
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

-- Both constants belong to the imported, kernel-checked single-mark construction.
local macro "existingBoundaryPlaneChart" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RauzyN4.BingTransverseMarkedFlags
    `RauzyN4.BingTransverseMarkedFlags.solid_boundary_plane_chart))

local macro "existingSupportedChartMove" : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore `RauzyN4.BingTransverseMarkedFlags
    `RauzyN4.BingTransverseMarkedFlags.supported_chart_move))

private theorem pl_refl (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] : IsPLHomeomorphOn (Homeomorph.refl V) univ univ :=
  ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
    (isPiecewiseAffineOn_id isOpen_univ).congr
      (fun _ hy => (bijOn_id univ).invOn_invFunOn.1 hy)⟩

private theorem open_sdiff_point {U : Set Plane} (hU : IsOpen U) (hc : IsPreconnected U)
    (a : Plane) : IsPreconnected (U \ {a}) := by
  by_cases ha : a ∈ U
  · let M : TopologicalSpace.Opens Plane := ⟨U, hU⟩
    let p : M := ⟨a, ha⟩
    let _ : PreconnectedSpace M := Subtype.preconnectedSpace hc
    have dim : 1 < Module.rank ℝ Plane := by
      rw [← Module.finrank_eq_rank']
      norm_num [finrank_euclideanSpace_fin]
    have hpath := ChartedSpace.isPathConnected_compl_singleton («E» := Plane) dim p
    have image : (Subtype.val : M → Plane) '' ({p}ᶜ : Set M) = U \ {a} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.property, fun eq => hw (Subtype.ext (Set.mem_singleton_iff.mp eq))⟩
      · rintro ⟨hz, hn⟩
        refine ⟨⟨z, hz⟩, ?_, rfl⟩
        intro he
        exact hn (congrArg (fun w : M => (w : Plane)) (Set.mem_singleton_iff.mp he))
    rw [← image]
    exact (hpath.image continuous_subtype_val).isConnected.isPreconnected
  · have eq : U \ {a} = U := by
      apply Subset.antisymm sdiff_subset
      intro z hz
      exact ⟨hz, fun he => ha ((Set.mem_singleton_iff.mp he) ▸ hz)⟩
    rwa [eq]

private theorem open_sdiff_finite {U : Set Plane} (hU : IsOpen U) (hc : IsPreconnected U)
    (s : Finset Plane) : IsPreconnected (U \ (s : Set Plane)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s _ ih =>
    have eq : U \ (↑(insert a s) : Set Plane) = (U \ (s : Set Plane)) \ {a} := by
      ext z
      simp only [Finset.coe_insert, mem_sdiff, mem_insert_iff, mem_singleton_iff]
      tauto
    rw [eq]
    exact open_sdiff_point (hU.sdiff s.finite_toSet.isClosed) ih a

private theorem planar_marks {ι : Type*} [Finite ι] {U : Set Plane}
    (hU : IsOpen U) (hc : IsPreconnected U) (x y : ι → Plane)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (xin : ∀ i, x i ∈ U) (yin : ∀ i, y i ∈ U) :
    ∃ f : Plane ≃ₜ Plane, IsPLHomeomorphOn f univ univ ∧ EqOn f id Uᶜ ∧
      ∀ i, f (x i) = y i := by
  classical
  let _ := Fintype.ofFinite ι
  have assign (s : Finset ι) : ∃ f : Plane ≃ₜ Plane,
      IsPLHomeomorphOn f univ univ ∧ EqOn f id Uᶜ ∧ ∀ i ∈ s, f (x i) = y i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨Homeomorph.refl _, pl_refl _, fun _ _ => rfl, by simp⟩
    | insert i s hi ih =>
      obtain ⟨f, pf, fixf, hits⟩ := ih
      let K := s.image y
      have fU : f '' U = U := by
        have h := fixf.image_eq_self
        rw [f.image_compl] at h
        exact compl_inj_iff.mp h
      have hxi : f (x i) ∈ U \ (K : Set Plane) := by
        refine ⟨fU.subset (mem_image_of_mem f (xin i)), ?_⟩
        intro h
        obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
        exact hi (hx (f.injective ((hits j hj).trans eq)) ▸ hj)
      have hyi : y i ∈ U \ (K : Set Plane) := by
        refine ⟨yin i, ?_⟩
        intro h
        obtain ⟨j, hj, eq⟩ := Finset.mem_image.mp h
        exact hi (hy eq ▸ hj)
      obtain ⟨g, pg, fixg, hit⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
        (hU.sdiff K.finite_toSet.isClosed) (open_sdiff_finite hU hc K) hxi hyi
      refine ⟨f.trans g, pf.trans pg, ?_, ?_⟩
      · intro z hz
        exact (congrArg g (fixf hz)).trans (fixg (fun h => hz h.1))
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hs
        · exact hit
        · exact (congrArg g (hits j hs)).trans
            (fixg (fun h => h.2 (Finset.mem_image_of_mem y hs)))
  obtain ⟨f, pf, fixf, hits⟩ := assign Finset.univ
  exact ⟨f, pf, fixf, fun i => hits i (Finset.mem_univ _)⟩

-- Adapt the complementary-disk step in BingTransverseMarkedFlags.disk_around_pair.
private theorem disk_around_marks {S F : Set E} (hS : IsPLSphere 2 S) (hF : F.Finite)
    (inS : F ⊆ S) (two : S.Nontrivial) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S ∧
      F ⊆ D \ r '' stdSimplexBoundary 2 := by
  classical
  obtain ⟨z, hz, hzF⟩ := (hS.isConnected.isPreconnected.infinite_of_nontrivial two).exists_notMem_finite hF
  obtain ⟨K, hKfin, hKS⟩ := hS.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK := (hKS.symm ▸ hS).isCombinatorialManifold (K := K)
  obtain ⟨Q, hQ, hsub, _⟩ := hK.exists_isPLBall_subset_of_mem_nhds
    (hKS.symm ▸ hz) (hF.isClosed.isOpen_compl.mem_nhds hzF)
  rw [hKS] at hsub
  have hQS := hsub.trans inter_subset_left
  let D := closure (S \ Q)
  obtain ⟨r, hr⟩ : IsPLBall 2 D := hS.isPLBall_closure_sdiff hQ hQS
  have rim : r '' stdSimplexBoundary 2 ⊆ Q :=
    (hS.image_stdSimplexBoundary_complement hQ hQS hr).subset.trans inter_subset_right
  refine ⟨D, r, hr, closure_minimal sdiff_subset hS.isPolyhedron.isClosed, ?_⟩
  intro z hz
  have hn : z ∉ Q := fun h => (hsub h).2 hz
  exact ⟨subset_closure ⟨inS hz, hn⟩, fun h => hn (rim h)⟩

/-- Move a prescribed finite ordered configuration on one actual frontier,
preserving the whole solid and fixing the complement of the given neighborhood. -/
theorem finite_frontier_marks {ι : Type*} [Finite ι] {B O : Set E}
    (hB : IsPLBall 3 B) (hO : IsOpen O) (hBO : frontier B ⊆ O)
    (x y : ι → E) (hx : Function.Injective x) (hy : Function.Injective y)
    (xmem : ∀ i, x i ∈ frontier B) (ymem : ∀ i, y i ∈ frontier B) :
    ∃ f : E ≃ₜ E, IsPLHomeomorphOn f univ univ ∧ EqOn f id Oᶜ ∧
      f '' B = B ∧ ∀ i, f (x i) = y i := by
  classical
  by_cases same : ∀ i, x i = y i
  · exact ⟨Homeomorph.refl _, pl_refl _, fun _ _ => rfl, image_id _, same⟩
  obtain ⟨i, hi⟩ := not_forall.mp same
  let F := range x ∪ range y
  have hF : F.Finite := (finite_range x).union (finite_range y)
  have hFS : F ⊆ frontier B := union_subset (range_subset_iff.mpr xmem) (range_subset_iff.mpr ymem)
  obtain ⟨D, r, hr, hDS, hmark⟩ := disk_around_marks hB.isPLSphere_frontier hF hFS
    ⟨x i, xmem i, y i, ymem i, hi⟩
  have hxD (j : ι) := hmark (show x j ∈ F from Or.inl (mem_range_self j))
  have hyD (j : ι) := hmark (show y j ∈ F from Or.inr (mem_range_self j))
  have hD : IsPLBall 2 D := ⟨r, hr⟩
  obtain ⟨e, hDe, heO, he, hei, heS, heB⟩ :=
    existingBoundaryPlaneChart hB hD hDS hO (hDS.trans hBO)
  let π : E → Plane := fun y => (e y).1
  let P := π '' D
  have hπa : IsPiecewiseAffineOn π D := by
    have ha := (isPiecewiseAffineOn_of_affine (LinearMap.fst ℝ Plane ℝ).toAffineMap
      isOpen_univ).comp (he.mono_of_isPolyhedron hD.isPolyhedron hDe)
    rw [preimage_univ, inter_univ] at ha
    exact ha.congr fun _ _ => rfl
  have ez {y : E} (hy : y ∈ D) : e y = (π y, 0) :=
    Prod.ext rfl ((heS y (hDe hy)).mp (hDS hy))
  have hπinj : InjOn π D := by
    intro y hy z hz h
    apply e.injOn (hDe hy) (hDe hz)
    rw [ez hy, ez hz, h]
  have hπ : IsPLHomeomorphOn π D P :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron hπa hπinj.bijOn_image
  have hP : IsPLBall 2 P := hD.of_isPLHomeomorphOn hπ
  have hπrim : π '' (r '' stdSimplexBoundary 2) = frontier P := by
    rw [image_image]
    exact (hr.trans hπ).image_stdSimplexBoundary
  have rimD : r '' stdSimplexBoundary 2 ⊆ D :=
    (image_mono (fun _ hs => hs.1)).trans hr.image_eq.subset
  have intP {y : E} (hy : y ∈ D \ r '' stdSimplexBoundary 2) : π y ∈ interior P := by
    apply (mem_interior_iff_notMem_frontier (hπ.bijOn.mapsTo hy.1)).mpr
    intro h
    obtain ⟨z, hz, heq⟩ := hπrim.symm.subset h
    exact hy.2 ((hπinj (rimD hz) hy.1 heq) ▸ hz)
  have hxπ : Function.Injective (π ∘ x) := fun j k h =>
    hx (hπinj (hxD j).1 (hxD k).1 h)
  have hyπ : Function.Injective (π ∘ y) := fun j k h =>
    hy (hπinj (hyD j).1 (hyD k).1 h)
  obtain ⟨u, hu, ufix, umark⟩ := planar_marks isOpen_interior
    (hP.isConnected_interior_of_finrank (by simp)).isPreconnected (π ∘ x) (π ∘ y)
    hxπ hyπ (fun j => intP (hxD j)) (fun j => intP (hyD j))
  have uint : u '' interior P = interior P := by
    have hc := ufix.image_eq.trans (image_id _)
    have h := u.image_compl (interior P)ᶜ
    simpa only [compl_compl, hc] using h
  have uP : u '' P = P := by
    rw [← hP.closure_interior, u.image_closure, uint]
  have ur : IsPLHomeomorphOn u P P := by
    have h := hu.restrict hP.isPolyhedron (subset_univ P)
    rwa [uP] at h
  have ht : P ×ˢ ({0} : Set ℝ) ⊆ e.target := by
    rintro ⟨a, b⟩ ⟨⟨y, hy, rfl⟩, hb⟩
    have hb' : b = 0 := hb
    rw [hb', ← ez hy]
    exact e.map_source (hDe hy)
  obtain ⟨δ, _, hbox, f, hf, hfix, hact, hside⟩ :=
    existingSupportedChartMove e he hei hP ht ur (fun _ hy => ufix hy.2) heB
  have val {y : E} (hy : y ∈ D) : e.symm (π y, 0) = y := by
    rw [← ez hy, e.left_inv (hDe hy)]
  refine ⟨f, hf, hfix.mono (compl_subset_compl.mpr ?_), ?_, ?_⟩
  · rintro _ ⟨v, hv, rfl⟩
    exact heO (e.map_target (hbox hv))
  · ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (hside y).mpr hy
    · intro hz
      refine ⟨f.symm z, (hside _).mp ?_, f.apply_symm_apply _⟩
      rwa [f.apply_symm_apply]
  · intro j
    calc
      f (x j) = f (e.symm (π (x j), 0)) := congrArg f (val (hxD j).1).symm
      _ = e.symm (u (π (x j)), 0) := hact _ (hπ.bijOn.mapsTo (hxD j).1)
      _ = e.symm (π (y j), 0) := by rw [show u (π (x j)) = π (y j) from umark j]
      _ = y j := val (hyD j).1

end RauzyN4.BingFiniteFlagMarks
