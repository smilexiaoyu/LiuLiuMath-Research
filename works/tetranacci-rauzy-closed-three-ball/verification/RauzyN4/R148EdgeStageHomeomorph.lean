import RauzyN4.R148RegisteredEdgeEndpoints

/-! Explicit orientation-preserving maps of entire actual edges between the
macro-three and macro-four layers, using a common closed parameter interval.
The maps of distinct registered edges agree at all common points. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148EdgeStageHomeomorph
open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148ActualWholeMacroEdges
open R148MonotoneEdgeChart R148EdgeContactAtoms R148RegisteredEdgeEndpoints BingActualCubicalCells
set_option autoImplicit false
set_option Elab.async false

private theorem interval_chart (a b : ℝ) (hh : a<b) :
    IsPLHomeomorphOn (AffineMap.lineMap (k:=ℝ) a b) (Icc (0:ℝ) 1) (Icc a b) := by
  have val (t : ℝ) : AffineMap.lineMap (k:=ℝ) a b t=t*(b-a)+a := by
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub,vadd_eq_add,smul_eq_mul]
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    ((isPiecewiseAffineOn_of_affine _ isOpen_univ).mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (subset_univ _))
  refine ⟨?_,?_,?_⟩
  · intro t ht
    rw [val]
    have hd : 0≤b-a := sub_nonneg.mpr hh.le
    exact ⟨by nlinarith [mul_nonneg ht.1 hd],by nlinarith [mul_nonneg (sub_nonneg.mpr ht.2) hd]⟩
  · intro s hs t ht h
    rw [val,val] at h
    apply (mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hh)))
    linarith
  · intro y hy
    have hd : 0<b-a := sub_pos.mpr hh
    refine ⟨(y-a)/(b-a),⟨div_nonneg (sub_nonneg.mpr hy.1) hd.le,(div_le_one hd).mpr (sub_le_sub_right hy.2 a)⟩,?_⟩
    rw [val,div_mul_cancel₀ _ hd.ne']
    ring

def param (l : Bool) (e : EdgeId) : ℝ → R4 :=
  Function.invFunOn (sweep (path l e).sign) (edgeBody l e) ∘
    AffineMap.lineMap (k:=ℝ) (lower l e) (upper l e)

theorem param_chart (l : Bool) (e : EdgeId) : IsPLHomeomorphOn (param l e) (Icc (0:ℝ) 1) (edgeBody l e) :=
  (interval_chart _ _ (lower_lt_upper l e)).trans (actual_edge_chart l e).symm

def paramEnd (b : Bool) : ℝ := if b then 1 else 0

theorem param_end (l : Bool) (e : EdgeId) (b : Bool) : param l e (paramEnd b)=latticeVec (endZn l e b) := by
  have inv := (actual_edge_chart l e).bijOn.invOn_invFunOn.1 (end_mem l e b)
  cases b
  · simpa only [param,paramEnd,Bool.false_eq_true,if_false,Function.comp_apply,AffineMap.lineMap_apply_zero,
      endZn,(sweep_endpoints l e).1] using inv
  · simpa only [param,paramEnd,if_true,Function.comp_apply,AffineMap.lineMap_apply_one,
      endZn,(sweep_endpoints l e).2] using inv

def transport (e : EdgeId) : R4 → R4 := param true e ∘ Function.invFunOn (param false e) (Icc (0:ℝ) 1)

theorem transport_chart (e : EdgeId) : IsPLHomeomorphOn (transport e) (edgeBody false e) (edgeBody true e) :=
  (param_chart false e).symm.trans (param_chart true e)

theorem transport_registered_point (u : EdgeOccurrence) (b : Bool) :
    transport (row u).kind (latticeVec (atStage false (endpoint u b))) = latticeVec (atStage true (endpoint u b)) := by
  let e:=(row u).kind
  have hb : paramEnd b∈Icc (0:ℝ) 1 := by cases b <;> norm_num [paramEnd]
  rw [←point_eq false u b,←point_eq true u b,←param_end false e b,←param_end true e b]
  exact congrArg (param true e) ((param_chart false e).bijOn.invOn_invFunOn.1 hb)

theorem agree_on_shared_old_edge_points (u v : EdgeOccurrence)
    (hc : (row u).context=(row v).context) {x : R4} (h : x∈carrier false u ∩ carrier false v) :
    transport (row u).kind x=transport (row v).kind x := by
  by_cases hn : (row u).kind=(row v).kind
  · rw [hn]
  · obtain ⟨⟨b,hb⟩,⟨d,hd⟩⟩ := (different_edges_meet_only_at_endpoints false u v hc hn).subset h
    have hp : atStage false (endpoint u b)=atStage false (endpoint v d) := by
      funext k
      have he := congrFun (hb.symm.trans hd) k
      dsimp only [latticeVec] at he
      exact_mod_cast he
    have hv := same_old_point (((endpoint_context u b).trans hc).trans (endpoint_context v d).symm) hp
    calc transport (row u).kind x = transport (row u).kind (latticeVec (atStage false (endpoint u b))) := congrArg _ hb
         _ = latticeVec (atStage true (endpoint u b)) := transport_registered_point u b
         _ = latticeVec (atStage true (endpoint v d)) := congrArg (fun w=>latticeVec (atStage true w)) hv
         _ = transport (row v).kind (latticeVec (atStage false (endpoint v d))) := (transport_registered_point v d).symm
         _ = transport (row v).kind x := congrArg _ hd.symm

private theorem projection_chart (l : Bool) (e : EdgeId) :
    IsPLHomeomorphOn physicalProjection (edgeBody l e) (physicalProjection '' edgeBody l e) := by
  have h:=actual_edge_isPLBall l e
  have hi : InjOn physicalProjection (edgeBody l e) := physicalProjection_injOn_surface.mono
    (fun _ hx => macroCarrier_subset_surface (valid_zero (colour e)) (stage l) (root_mem hx))
  have hg : IsPiecewiseAffineOn physicalProjection (univ : Set R4) :=
    isPiecewiseAffineOn_of_affine physicalProjection.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn h.isPolyhedron
    (hg.mono_of_isPolyhedron h.isPolyhedron (subset_univ _)) hi.bijOn_image

def physicalTransport (e : EdgeId) : BingActualCubicalCells.E3 → BingActualCubicalCells.E3 :=
  (physicalProjection ∘ transport e) ∘ Function.invFunOn physicalProjection (edgeBody false e)

theorem physical_transport_chart (e : EdgeId) : IsPLHomeomorphOn (physicalTransport e)
    (physicalProjection '' edgeBody false e) (physicalProjection '' edgeBody true e) :=
  (projection_chart false e).symm.trans ((transport_chart e).trans (projection_chart true e))

theorem physical_transport_vertex (u : EdgeOccurrence) (b : Bool) :
    physicalTransport (row u).kind (physicalProjection (latticeVec (atStage false (endpoint u b)))) =
      physicalProjection (latticeVec (atStage true (endpoint u b))) := by
  unfold physicalTransport
  simp only [Function.comp_apply]
  rw [(projection_chart false (row u).kind).bijOn.invOn_invFunOn.1 (endpoint_on_edge false u b),
    transport_registered_point]

theorem physical_agreement (u v : EdgeOccurrence) (hc : (row u).context=(row v).context)
    {y : BingActualCubicalCells.E3} (hu : y∈physicalProjection '' carrier false u)
    (hv : y∈physicalProjection '' carrier false v) :
    physicalTransport (row u).kind y = physicalTransport (row v).kind y := by
  obtain ⟨x,hx,ex⟩ := hu
  obtain ⟨z,hz,ez⟩ := hv
  have a := macroCarrier_subset_surface (valid_zero (colour (row u).kind)) (stage false) (root_mem hx)
  have b := macroCarrier_subset_surface (valid_zero (colour (row v).kind)) (stage false) (root_mem hz)
  have xz := physicalProjection_injOn_surface a b (ex.trans ez.symm)
  subst z
  rw [←ex]
  unfold physicalTransport
  simp only [Function.comp_apply]
  rw [(projection_chart false (row u).kind).bijOn.invOn_invFunOn.1 hx,
    (projection_chart false (row v).kind).bijOn.invOn_invFunOn.1 hz,agree_on_shared_old_edge_points u v hc ⟨hx,hz⟩]

end RauzyN4.R148EdgeStageHomeomorph
