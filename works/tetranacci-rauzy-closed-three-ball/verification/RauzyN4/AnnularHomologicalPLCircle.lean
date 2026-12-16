import RauzyN4.AnnularDetectedCircleInjection
import RauzyN4.PLLoopEssentialCircle

/-!
Produce an actual PL circle, an actual nonzero rational-homology loop
on that circle, and its injective fundamental-group map.  Everything
lies in the literal image of the supplied PL circle map.  In particular,
this preserves the detector through the finite-image graph construction
instead of merely extracting a non-null circle.
-/

noncomputable section
open Set Topology Classical SimpleGraph
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularHomologicalPLCircle

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {A : Geometry.SimplicialComplex ℝ E} {K : Geometry.SimplicialComplex ℝ F}

theorem exists_detected_circle_of_closedWalk
    (T : Set F) (hKT : K.space ⊆ T)
    {X : Type} [TopologicalSpace X] (f : C(T, X))
    {u : K.vertices} (p : (SimplicialComplex.edgeGraph K).Walk u u)
    (hp : fieldLoopHomologyClass (k := ℚ) ((walkPath p).map
      (f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩).continuous) ≠ 0) :
    ∃ (J : Set F) (hJT : J ⊆ T), IsPLSphere 1 J ∧ J ⊆ K.space ∧
      ∃ (y : J) (q : Path y y),
        fieldLoopHomologyClass (k := ℚ) (q.map
          (f.comp ⟨inclusion hJT, continuous_inclusion hJT⟩).continuous) ≠ 0 ∧
        ∀ x : J, Function.Injective (FundamentalGroup.map
          (f.comp ⟨inclusion hJT, continuous_inclusion hJT⟩) x) := by
  let F₀ : C(K.space, X) := f.comp ⟨inclusion hKT, continuous_inclusion hKT⟩
  obtain ⟨v, c, hc, hnon⟩ :=
    AnnularHomologicalGraphCycle.exists_isCycle_of_fieldLoopHomologyClass_ne_zero F₀ p hp
  obtain ⟨J, hJ, hJK, hcar⟩ := GraphCyclePLCircle.exists_isPLSphere_one_of_isCycle c hc
  have hJT : J ⊆ T := hJK.trans hKT
  have hbase : ((vertexPoint K v : K.space) : F) ∈ J := by
    rw [vertexPoint_coe]
    exact hcar (mem_arcCarrier_of_mem_support c c.start_mem_support)
  let y : J := ⟨((vertexPoint K v : K.space) : F), hbase⟩
  let q : Path y y :=
    { toFun := fun t => ⟨((arcPath c) t : F), hcar ⟨t, rfl⟩⟩
      continuous_toFun := (continuous_subtype_val.comp (arcPath c).continuous).subtype_mk _
      source' := Subtype.ext (congrArg (fun z : K.space => (z : F)) (arcPath c).source)
      target' := Subtype.ext (congrArg (fun z : K.space => (z : F)) (arcPath c).target) }
  let fJ : C(J, X) := f.comp ⟨inclusion hJT, continuous_inclusion hJT⟩
  have hqmap : q.map fJ.continuous = (arcPath c).map F₀.continuous := by
    apply Path.ext
    funext t
    rfl
  have hq : fieldLoopHomologyClass (k := ℚ) (q.map fJ.continuous) ≠ 0 := by
    intro hzero
    rw [hqmap] at hzero
    exact hnon ((fieldLoopHomologyClass_eq_of_homotopic
      ((homotopic_walkPath_arcPath c).map F₀)).trans hzero)
  exact ⟨J, hJT, hJ, hJK, y, q, hq,
    AnnularDetectedCircleInjection.injective_of_actual_detected_circle hJ fJ q hq⟩

/-- Source and image triangulations, the detected closed walk, the
simple cycle, and its injective π₁ map are all produced internally. -/
theorem exists_detected_circle_in_actual_image [Finite A.faces] [Finite K.faces]
    (hA : IsCombinatorialManifold 1 A) (hconn : IsConnected A.space)
    (g : E → F) (hg : IsPiecewiseAffineOn g A.space)
    (hmap : MapsTo g A.space K.space)
    (T : Set F) (hKT : K.space ⊆ T)
    {X : Type} [TopologicalSpace X] (f : C(T, X))
    {y : A.space} (q : Path y y)
    (hq : fieldLoopHomologyClass (k := ℚ)
      (q.map (f.comp (PLLoopEssentialCircle.mapInto g hg
        (fun _ hx => hKT (hmap hx)))).continuous) ≠ 0) :
    ∃ (J : Set F) (hJT : J ⊆ T), IsPLSphere 1 J ∧ J ⊆ g '' A.space ∧
      ∃ (y : J) (q : Path y y),
        fieldLoopHomologyClass (k := ℚ) (q.map
          (f.comp ⟨inclusion hJT, continuous_inclusion hJT⟩).continuous) ≠ 0 ∧
        ∀ x : J, Function.Injective (FundamentalGroup.map
          (f.comp ⟨inclusion hJT, continuous_inclusion hJT⟩) x) := by
  obtain ⟨A', L, hA'fin, hLfin, hA', hL, hfaces, heq⟩ :=
    hg.exists_isSubdivision_simplicialMap A K hmap
  letI : Finite A'.faces := hA'fin.to_subtype
  letI : Finite L.faces := hLfin.to_subtype
  obtain ⟨C, hCfin, hCL, hCfaces, hCspace⟩ :=
    exists_finite_subcomplex_space_eq_image_simplicialMap A' L g hfaces
  letI : Finite C.faces := hCfin.to_subtype
  have hfacesC : ∀ s ∈ A'.faces, s.image g ∈ C.faces := by
    intro s hs
    rw [hCfaces]
    exact ⟨s, hs, rfl⟩
  have hCactual : C.space = g '' A.space := by
    calc
      C.space = simplicialMap A' g '' A'.space := hCspace
      _ = g '' A'.space := (heq.mono hA'.space_eq.subset).image_eq
      _ = g '' A.space := by rw [hA'.space_eq]
  have hCT : C.space ⊆ T := by
    rw [hCactual]
    rintro z ⟨x, hx, rfl⟩
    exact hKT (hmap hx)
  have hconn' : IsConnected A'.space := by rw [hA'.space_eq]; exact hconn
  let e : C(A.space, A'.space) :=
    ⟨inclusion hA'.space_eq.symm.subset, continuous_inclusion hA'.space_eq.symm.subset⟩
  let fC : C(C.space, X) := f.comp ⟨inclusion hCT, continuous_inclusion hCT⟩
  let G : C(A'.space, X) := fC.comp (SimplicialWalkTransport.mapSpace g hfacesC)
  have hcomm : G.comp e = f.comp
      (PLLoopEssentialCircle.mapInto g hg (fun _ hx => hKT (hmap hx))) := by
    apply ContinuousMap.ext
    intro x
    apply congrArg f
    apply Subtype.ext
    exact heq x.property
  have hq' : fieldLoopHomologyClass (k := ℚ)
      ((q.map e.continuous).map G.continuous) ≠ 0 := by
    intro hzero
    have hzero' : fieldLoopHomologyClass (k := ℚ)
        (q.map (G.comp e).continuous) = 0 := by
      simpa only [Path.map_map, ContinuousMap.comp_apply, ContinuousMap.coe_comp] using hzero
    rw [hcomm] at hzero'
    exact hq hzero'
  obtain ⟨u, p, hp⟩ := AnnularHomologicalWalkTransport.exists_nonzero_closedWalk
    (hA.of_isSubdivision hA') hconn' g hfacesC fC (q.map e.continuous) hq'
  obtain ⟨J, hJT, hJ, hJC, y, r, hr, hinj⟩ :=
    exists_detected_circle_of_closedWalk T hCT f p hp
  exact ⟨J, hJT, hJ, hJC.trans hCactual.subset, y, r, hr, hinj⟩

end RauzyN4.AnnularHomologicalPLCircle
