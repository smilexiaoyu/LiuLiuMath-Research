import RauzyN4.BingOriginalOuterMeshBatch

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingAttachedAccessDomain
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPairedOpenPocket R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

/-- Every exterior component in a connected work domain touching a closed
solid has an accessible frontier foot. The open tangent ball is constructed
inside that same exterior component, even when the component is not convex. -/
theorem component_access_ray {D W : Set E} (hc : IsClosed D) (ho : IsOpen W)
    (hw : IsPreconnected W) (touch : (W ∩ D).Nonempty) {q : E} (hq : q ∈ W \ D) :
    let V := connectedComponentIn (W \ D) q
    ∃ x ∈ frontier D, x ∈ W ∧ ∃ v : E, v ≠ 0 ∧ ∀ t ∈ Ioc (0:ℝ) 1, x+t • v ∈ V := by
  let V := connectedComponentIn (W \ D) q
  have hV : IsOpen V := (ho.sdiff hc).connectedComponentIn
  have hsub : V ⊆ W \ D := connectedComponentIn_subset _ _
  have hqV : q ∈ V := mem_connectedComponentIn hq
  have hex : ∃ x ∈ W, x ∈ closure V ∧ x ∉ V := by
    by_contra! h
    have hcov : W ⊆ V ∪ (closure V)ᶜ := by
      intro y hy
      by_cases hh : y ∈ closure V
      · exact Or.inl (h y hy hh)
      · exact Or.inr hh
    have hd : Disjoint V (closure V)ᶜ :=
      disjoint_left.mpr (fun _ hv hcl => hcl (subset_closure hv))
    have hall := hw.subset_left_of_subset_union hV isClosed_closure.isOpen_compl hd hcov ⟨q,hq.1,hqV⟩
    obtain ⟨z,hzW,hzD⟩ := touch
    exact (hsub (hall hzW)).2 hzD
  have onD {x : E} (hxW : x ∈ W) (hxC : x ∈ closure V) (hx : x ∉ V) : x ∈ D := by
    by_contra hout
    let A := connectedComponentIn (W \ D) x
    have hxA : x ∈ A := mem_connectedComponentIn ⟨hxW,hout⟩
    obtain ⟨w,hwA,hwV⟩ := _root_.mem_closure_iff.mp hxC A (ho.sdiff hc).connectedComponentIn hxA
    have he : A = V := (connectedComponentIn_eq hwA).trans (connectedComponentIn_eq hwV).symm
    exact hx (he.subset hxA)
  obtain ⟨c,hcW,hcC,hcV⟩ := hex
  obtain ⟨r,hr,hrW⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hcW)
  obtain ⟨k,hkV,hck⟩ := Metric.mem_closure_iff.mp hcC (r/4) (by positivity)
  let d := infDist k Vᶜ
  obtain ⟨x,hxc,hxd⟩ := hV.isClosed_compl.exists_infDist_eq_dist (show (Vᶜ).Nonempty from ⟨c,hcV⟩) k
  have hkx : d = dist k x := hxd
  have hpos : 0 < d := hkx ▸ dist_pos.mpr (fun he => hxc (he ▸ hkV))
  have hsmall : d ≤ dist k c := infDist_le_dist_of_mem hcV
  have hxW : x ∈ W := hrW (mem_ball.mpr (by
    have h := dist_triangle_right x c k
    rw [dist_comm x k,← hkx] at h
    rw [dist_comm k c] at hsmall
    linarith))
  have hxC : x ∈ closure V := by
    apply closure_mono (ball_infDist_compl_subset (x := k) (s := V))
    rw [closure_ball k hpos.ne']
    exact mem_closedBall.mpr ((dist_comm x k).trans_le hkx.ge)
  have hxD := onD hxW hxC hxc
  have hxfr : x ∈ frontier D := by
    refine ⟨subset_closure hxD,?_⟩
    intro hi
    obtain ⟨y,hy,hyV⟩ := _root_.mem_closure_iff.mp hxC (interior D) isOpen_interior hi
    exact (hsub hyV).2 (interior_subset hy)
  refine ⟨x,hxfr,hxW,k-x,sub_ne_zero.mpr (fun h => hpos.ne' (hkx.trans (dist_eq_zero.mpr h))),?_⟩
  intro t ht
  apply ball_infDist_compl_subset (x := k) (s := V)
  apply mem_ball.mpr
  rw [dist_eq_norm,show x+t • (k-x)-k = (1-t) • (x-k) by module,
    norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),← dist_eq_norm,dist_comm x k,← hkx]
  nlinarith [mul_pos ht.1 hpos]

/-- A single point in any specified exterior component of the work domain
can be captured by a monotone PL modification supported in that domain. -/
theorem capture_point {a : E} (s : Stage {a} univ) {W : Set E}
    (ho : IsOpen W) (hw : IsPreconnected W) (touch : (W ∩ s.carrier).Nonempty)
    {q : E} (hq : q ∈ W \ s.carrier) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id Wᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ q ∈ interior (P '' s.carrier) := by
  let V := connectedComponentIn (W \ s.carrier) q
  obtain ⟨x,hx,hxW,v,hv,ray⟩ := component_access_ray s.pl.isPolyhedron.isClosed ho hw touch hq
  obtain ⟨P,_,_,hPL,hFix,hinc,hit,_⟩ := capture_from_ray s ho
    ((ho.sdiff s.pl.isPolyhedron.isClosed).connectedComponentIn (x := q))
    isPreconnected_connectedComponentIn (connectedComponentIn_subset _ _) hx hxW
    (show q ∈ V from mem_connectedComponentIn hq) v hv ray
  exact ⟨P,hPL,hFix,hinc,hit⟩

end RauzyN4.BingAttachedAccessDomain
