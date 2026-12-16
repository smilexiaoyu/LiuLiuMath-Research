import RauzyN4.BingMovingTransverseFrame

noncomputable section

open Set Metric Filter Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingAnchoredFiberDetour

open BingRadialSuccessor (E A S2)
open BingTransverseCube (cube top)
open BingInheritedChart (Chart terminal)
open BingTerminalHistory (Frame)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Reparameterize a given chart through a point chosen in the open shell.
The original and corrected charts agree on the whole inner solid and the
whole outer frontier. -/
theorem reroute_chart {P Q : Set E} (f : E ≃ₜ E) (pf : IsPLHomeomorphOn f univ univ)
    (fP : f '' P = cube 1) (fQ : f '' Q = cube 2) {p : E} (hp : p ∈ interior Q \ P) :
    ∃ (g : E ≃ₜ E) (t : ℝ), IsPLHomeomorphOn g univ univ ∧
      g '' P = cube 1 ∧ g '' Q = cube 2 ∧ EqOn g f (P ∪ frontier Q) ∧
      t ∈ Ioo (1 : ℝ) 2 ∧ g p = top t := by
  let U := interior (cube 2) \ cube 1
  have inside : f p ∈ U := by
    refine ⟨?_, ?_⟩
    · rw [← fQ, ← f.image_interior]
      exact mem_image_of_mem f hp.1
    · rw [← fP]
      rintro ⟨w, hw, eq⟩
      exact hp.2 (f.injective eq ▸ hw)
  obtain ⟨t, ht, middle⟩ := BingTransverseCube.exists_mem_frontier_intermediate inside
  have pos : 0 < t := zero_lt_one.trans ht.1
  have ballT : IsPLBall 3 (cube t) := by
    simpa using (BingTransverseCube.poly t).isPLBall ⟨0, BingTransverseCube.zero_mem_interior pos⟩
  have contained : frontier (cube t) ⊆ U := by
    intro w hw
    exact ⟨BingTransverseCube.nest ht.2 ((BingTransverseCube.poly t).isCompact.isClosed.frontier_subset hw),
      fun h => hw.2 (BingTransverseCube.nest ht.1 h)⟩
  obtain ⟨h, ph, fixed, _, move⟩ := BingTransverseMarkedFlags.move_frontier_mark ballT
    (isOpen_interior.sdiff (BingTransverseCube.poly 1).isCompact.isClosed) contained
    middle (BingTransverseCube.top_mem_frontier pos)
  have inner : EqOn h id (cube 1) := fun w hw => fixed (fun hu : w ∈ U => hu.2 hw)
  have outer : EqOn h id (cube 2)ᶜ :=
    fun w hw => fixed (fun hu : w ∈ U => hw (interior_subset hu.1))
  have keep : h '' cube 2 = cube 2 := by
    have he := outer.image_eq.trans (image_id _)
    rw [h.image_compl] at he
    exact compl_inj_iff.mp he
  refine ⟨f.trans h, t, pf.trans ph, ?_, ?_, ?_, ht, move⟩
  · change (h ∘ f) '' P = _
    rw [image_comp, fP, inner.image_eq, image_id]
  · change (h ∘ f) '' Q = _
    rw [image_comp, fQ, keep]
  · rintro w (hw | hw)
    · exact inner (fP.subset (mem_image_of_mem f hw))
    · have outside : f w ∈ frontier (cube 2) := by
        rw [← fQ, ← f.image_frontier]
        exact mem_image_of_mem f hw
      exact fixed (fun hu : f w ∈ U => outside.2 hu.1)

/-- The complete parameter interval and physical axis are in bijection,
including both endpoints. -/
theorem axis_exact (g : E ≃ₜ E) :
    BijOn (fun u => g.symm (top u)) (Icc (1 : ℝ) 2)
      ((fun u => g.symm (top u)) '' Icc (1 : ℝ) 2) ∧
    g '' ((fun u => g.symm (top u)) '' Icc (1 : ℝ) 2) =
      top '' Icc (1 : ℝ) 2 := by
  have inj : Function.Injective top := by
    intro u v h
    exact congrArg Prod.snd (BingTransverseCube.coords.injective h)
  refine ⟨(g.symm.injective.comp inj).injOn.bijOn_image, ?_⟩
  ext z
  constructor
  · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, (g.apply_symm_apply _).symm⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨g.symm (top u), ⟨u, hu, rfl⟩, g.apply_symm_apply _⟩

/-- A prescribed point of the open solid shell can be inserted in the axis
while keeping the two prescribed anchors. -/
theorem route_through {P Q : Set E} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    (nest : P ⊆ interior Q) {x y p : E}
    (hx : x ∈ frontier P) (hy : y ∈ frontier Q) (hp : p ∈ interior Q \ P) :
    ∃ (g : E ≃ₜ E) (t : ℝ), IsPLHomeomorphOn g univ univ ∧
      g '' P = cube 1 ∧ g '' Q = cube 2 ∧ g x = top 1 ∧
      g y = top 2 ∧ t ∈ Ioo (1 : ℝ) 2 ∧ g p = top t := by
  obtain ⟨f, pf, fP, fQ, fx, fy⟩ := BingMovingTransverseFrame.marked_nested_cubes
    hP hQ nest (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hx hy
  obtain ⟨g, t, pg, gP, gQ, eq, ht, gp⟩ := reroute_chart f pf fP fQ hp
  exact ⟨g, t, pg, gP, gQ, (eq (Or.inl (hP.isPolyhedron.isClosed.frontier_subset hx))).trans fx,
    (eq (Or.inr hy)).trans fy, ht, gp⟩

/-- Before choosing the outer marked point or the prism chart, an inverse
radial point strictly beyond the opposite pole can be booked inside the shell. -/
theorem opposite_shell_point {P Q : Set E} (hP : IsPLBall 3 P) (nest : P ⊆ interior Q)
    (H : E ≃ₜ E) (hH : H '' A = frontier P) {v : E} (hv : v ∈ A) :
    ∃ R > (1 : ℝ), H (R • (-v)) ∈ interior Q \ P ∧ 2 < dist v (R • (-v)) := by
  have unit : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have neg : -v ∈ A := mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans unit)
  have back : frontier (H.symm '' P) = A := by
    rw [← H.symm.image_frontier, ← hH, H.image_symm, H.preimage_image]
  have inBall : H.symm '' P ⊆ closedBall (0 : E) 1 :=
    DifferentialGeometry.Analysis.IsCompact.subset_of_frontier_subset_convex_closed
      (hP.isPolyhedron.isCompact.image H.symm.continuous) (convex_closedBall _ _)
      isClosed_closedBall (back.symm ▸ sphere_subset_closedBall)
  let f : ℝ → E := fun r => H (r • (-v))
  have cont : Continuous f := H.continuous.comp (continuous_id.smul continuous_const)
  have h1 : f 1 ∈ interior Q := by
    change H ((1 : ℝ) • (-v)) ∈ _
    rw [one_smul]
    exact nest (hP.isPolyhedron.isClosed.frontier_subset (hH.subset (mem_image_of_mem H neg)))
  have nb : f ⁻¹' interior Q ∈ 𝓝 (1 : ℝ) :=
    cont.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds h1)
  obtain ⟨d, hd, sub⟩ := Metric.mem_nhds_iff.mp nb
  let R := 1 + d/2
  have hR : 1 < R := by dsimp [R]; linarith
  have h0 := zero_lt_one.trans hR
  have near : R ∈ ball (1 : ℝ) d := by
    rw [mem_ball, Real.dist_eq]
    dsimp [R]
    rw [add_sub_cancel_left, abs_of_pos (half_pos hd)]
    linarith
  refine ⟨R, hR, ⟨sub near, ?_⟩, ?_⟩
  · intro h
    have hB := mem_closedBall_zero_iff.mp (inBall (mem_image_of_mem H.symm h))
    rw [H.symm_apply_apply, norm_smul, Real.norm_of_nonneg h0.le, norm_neg, unit, mul_one] at hB
    exact hR.not_ge hB
  · rw [dist_eq_norm, show v - R • (-v) = (1+R) • v by rw [smul_neg, sub_neg_eq_add, add_smul (1 : ℝ) R v, one_smul],
      norm_smul, Real.norm_of_nonneg (by linarith : 0 ≤ 1+R), unit, mul_one]
    linarith

/-- On the actual history and its inherited unit-sphere chart, select the far
point once. Every outer mark (in particular the prescribed matched image)
then has an anchored PL chart whose central fiber has inverse diameter > 2. -/
theorem actual_detour {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H : Chart (terminal s k)) {v : E} (hv : v ∈ A) :
    ∃ R > (1 : ℝ), ∀ y ∈ terminal s l, ∃ (g : E ≃ₜ E) (t : ℝ),
      IsPLHomeomorphOn g univ univ ∧
      g '' terminal s k = frontier (cube 1) ∧ g '' terminal s l = frontier (cube 2) ∧
      g (H.map v) = top 1 ∧ g y = top 2 ∧ t ∈ Ioo (1 : ℝ) 2 ∧
      g (H.map (R • (-v))) = top t ∧
      2 < diam (H.map.symm '' ((fun u => g.symm (top u)) '' Icc (1 : ℝ) 2)) := by
  obtain ⟨D, hD, fr, _, nest⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  change ∀ n, frontier (D n) = terminal s n at fr
  have imageH := H.image.trans (fr k).symm
  obtain ⟨R, hR, remote, far⟩ := opposite_shell_point (hD k) (nest k l hkl) H.map imageH hv
  refine ⟨R, hR, ?_⟩
  intro y hy
  obtain ⟨g, t, pg, gk, gl, gx, gy, ht, gp⟩ := route_through (hD k) (hD l) (nest k l hkl)
    (imageH.subset (mem_image_of_mem H.map hv)) ((fr l).symm.subset hy) remote
  refine ⟨g, t, pg, by rw [← fr k, g.image_frontier, gk],
    by rw [← fr l, g.image_frontier, gl], gx, gy, ht, gp, ?_⟩
  let path : ℝ → E := fun u => g.symm (top u)
  have compact : IsCompact (H.map.symm '' (path '' Icc (1 : ℝ) 2)) :=
    (isCompact_Icc.image (g.symm.continuous.comp BingTransverseCube.continuous_top)).image H.map.symm.continuous
  apply far.trans_le
  apply dist_le_diam_of_mem compact.isBounded
  · exact ⟨H.map v, ⟨1, ⟨le_rfl, by norm_num⟩, g.symm_apply_eq.mpr gx.symm⟩, H.map.symm_apply_apply _⟩
  · exact ⟨H.map (R • (-v)), ⟨t, ⟨ht.1.le, ht.2.le⟩, g.symm_apply_eq.mpr gp.symm⟩, H.map.symm_apply_apply _⟩

end RauzyN4.BingAnchoredFiberDetour
