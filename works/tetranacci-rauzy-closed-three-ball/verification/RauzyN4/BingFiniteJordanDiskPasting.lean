import DifferentialGeometry.Topology.PiecewiseLinear.InnermostLevel
import DifferentialGeometry.Topology.PiecewiseLinear.BallHomotopy
import DifferentialGeometry.Topology.PiecewiseLinear.DiskFilling
import DifferentialGeometry.Topology.PlanarJordan.AmbientExtension
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
import DifferentialGeometry.Topology.PlanarJordan.Transport
import Mathlib.Analysis.Convex.GaugeRescale
import Mathlib.Tactic

/-!
Independent research outside the adopted 65-module scope; not native.
This retains the complete finite Jordan-circle elimination, including the
empty family and arbitrary nesting. Its two side-filling conditions are
explicit hypotheses of this auxiliary pasting theorem. They are not added
to an original Bing or open-sphere compression theorem: a later kernel
proof must produce both internally from the actual proper-disk theorem.
The actual Jordan disk move uses the existing relative plane Schoenflies
theorem directly, with a complete whole-image calculation.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteJordanDiskPasting

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

section NullExtension
variable {Q : Type*} [TopologicalSpace Q]

private theorem complex_null_extension {s : Set ℂ}
    (hc : Convex ℝ s) (hs : IsClosed s) (hb : Bornology.IsBounded s)
    (hi : (interior s).Nonempty) (f : C(frontier s, Q)) (hf : f.Nullhomotopic) :
    ∃ F : C(s, Q), ∀ z : frontier s, F ⟨z.val, hs.frontier_subset z.property⟩ = f z := by
  obtain ⟨e, -, he, heB⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hc hi hb
  rw [hs.closure_eq] at he
  have hboundary (z : Circle) : e.symm z.val ∈ frontier s := by
    have hz : z.val ∈ e '' frontier s := by rw [heB]; exact z.property
    obtain ⟨w, hw, hew⟩ := hz
    simpa only [← hew, e.symm_apply_apply] using hw
  let c : C(loopCircle, frontier s) :=
    ⟨fun θ => ⟨e.symm (AddCircle.toCircle θ : ℂ), hboundary (AddCircle.toCircle θ)⟩,
      (e.symm.continuous.comp
        (continuous_subtype_val.comp AddCircle.continuous_toCircle)).subtype_mk _⟩
  obtain ⟨u, hu⟩ := exists_continuous_disk_of_nullhomotopic (hf.comp_left c)
  have hbody (z : s) : e z.val ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [← he]
    exact ⟨z.val, z.property, rfl⟩
  let F : C(s, Q) := ⟨fun z => u ⟨e z.val, hbody z⟩,
    u.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩
  refine ⟨F, ?_⟩
  intro z
  let a : Circle := ⟨e z.val, by
    change e z.val ∈ Metric.sphere (0 : ℂ) 1
    rw [← heB]
    exact ⟨z.val, z.property, rfl⟩⟩
  let θ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).symm a
  have hθ : AddCircle.toCircle θ = a := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).apply_symm_apply a
  have hd : (⟨e z.val, hbody ⟨z.val, hs.frontier_subset z.property⟩⟩ : closedDisk) =
      diskBoundary θ :=
    Subtype.ext (congrArg (fun w : Circle => (w : ℂ)) hθ).symm
  change u ⟨e z.val, hbody ⟨z.val, hs.frontier_subset z.property⟩⟩ = f z
  rw [hd]
  refine (congrArg (fun g : freeLoop Q => g θ) hu).trans ?_
  change f (c θ) = f z
  refine congrArg f (Subtype.ext ?_)
  change e.symm (AddCircle.toCircle θ : ℂ) = z.val
  rw [hθ]
  exact e.symm_apply_apply z.val

private theorem plane_null_extension
    {P : Set (EuclideanSpace ℝ (Fin 2))} (hP : IsCompact P) (hc : Convex ℝ P)
    (hi : (interior P).Nonempty) (f : C(frontier P, Q)) (hf : f.Nullhomotopic) :
    ∃ F : C(P, Q), ∀ z : frontier P, F ⟨z.val, hP.isClosed.frontier_subset z.property⟩ = f z := by
  let e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    ((EuclideanSpace.equiv (Fin 2) ℝ).trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).trans
      Complex.equivRealProdCLM.symm
  have hfront : e '' frontier P = frontier (e '' P) := e.toHomeomorph.image_frontier P
  have hbd : ∀ z ∈ frontier (e '' P), e.symm z ∈ frontier P := by
    intro z hz
    obtain ⟨w, hw, rfl⟩ := hfront.symm.subset hz
    simpa only [e.symm_apply_apply] using hw
  let j : C(frontier (e '' P), frontier P) :=
    ⟨fun z => ⟨e.symm z, hbd z z.property⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hF⟩ := complex_null_extension
    (hc.linear_image e.toLinearMap) (hP.image e.continuous).isClosed
    (hP.image e.continuous).isBounded
    (e.toHomeomorph.image_interior P ▸ hi.image e) (f.comp j) (hf.comp_left j)
  refine ⟨⟨fun z => F ⟨e z, mem_image_of_mem e z.property⟩,
    F.continuous.comp ((e.continuous.comp continuous_subtype_val).subtype_mk _)⟩, fun z => ?_⟩
  have hz : e z ∈ frontier (e '' P) := hfront.subset (mem_image_of_mem e z.property)
  exact (hF ⟨e z, hz⟩).trans (congrArg f (Subtype.ext (e.symm_apply_apply z)))


end NullExtension

private theorem jordan_disk_to_unit_ball {J : Set Schoenflies.Plane}
    (hJ : Schoenflies.IsJordanCurve J) :
    ∃ e : Schoenflies.Plane ≃ₜ Schoenflies.Plane, e '' J = sphere 0 1 ∧
      e '' closure (Schoenflies.inside J) = closedBall 0 1 ∧
      e '' Schoenflies.inside J = ball 0 1 := by
  have hs : Schoenflies.IsJordanCurve (sphere (0 : Schoenflies.Plane) 1) := by
    simpa only [Subtype.range_coe] using PlanarJordan.isJordanCurve_range_of_isEmbedding_circle
      (Topology.IsEmbedding.subtypeVal :
        Topology.IsEmbedding (Subtype.val : sphere (0 : Schoenflies.Plane) 1 → Schoenflies.Plane))
  have hfr := frontier_closedBall (0 : Schoenflies.Plane) one_ne_zero
  have hi : (interior (closedBall (0 : Schoenflies.Plane) 1)).Nonempty := by
    rw [interior_closedBall (0 : Schoenflies.Plane) one_ne_zero]
    exact nonempty_ball.mpr one_pos
  have hreg : closure (Schoenflies.inside (sphere (0 : Schoenflies.Plane) 1)) = closedBall 0 1 := by
    simpa only [hfr] using PlanarJordan.closure_inside_frontier_eq_of_isCompact
      (isCompact_closedBall (0 : Schoenflies.Plane) 1) (hfr.symm ▸ hs) hi
  have hint : Schoenflies.inside (sphere (0 : Schoenflies.Plane) 1) = ball 0 1 := by
    have hh := PlanarJordan.interior_eq_inside_frontier_of_isCompact
      (isCompact_closedBall (0 : Schoenflies.Plane) 1) (hfr.symm ▸ hs) hi
    simpa only [hfr, interior_closedBall (0 : Schoenflies.Plane) one_ne_zero] using hh.symm
  obtain ⟨a⟩ := hJ.homeomorph hs
  obtain ⟨e, he⟩ := Schoenflies.jordan_schoenflies_of_homeomorph hJ hs a
  have hJe : e '' J = sphere (0 : Schoenflies.Plane) 1 := by
    apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact (he ⟨x, hx⟩).symm ▸ (a ⟨x, hx⟩).property
    · intro y hy
      obtain ⟨x, hx⟩ := a.surjective ⟨y, hy⟩
      exact ⟨x, x.property, (he x).trans (congrArg Subtype.val hx)⟩
  have heD : e '' closure (Schoenflies.inside J) =
      closedBall (0 : Schoenflies.Plane) 1 := by
    rw [e.image_closure, PlanarJordan.image_inside, hJe, hreg]
  refine ⟨e, hJe, heD, ?_⟩
  rw [PlanarJordan.image_inside, hJe, hint]

private theorem connected_round_outer_ring {ε : ℝ} (hε : 0 < ε) :
    IsConnected {z : Schoenflies.Plane | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε} := by
  have hrank : 1 < Module.rank ℝ Schoenflies.Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by norm_num : 1 < 2)
  have hS := isConnected_sphere hrank (0 : Schoenflies.Plane) zero_le_one
  have hI : IsConnected (Ioo (1 : ℝ) (1 + ε)) := isConnected_Ioo (by linarith)
  have heq : {z : Schoenflies.Plane | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε} =
      (fun p : ℝ × Schoenflies.Plane => p.1 • p.2) '' (Ioo (1 : ℝ) (1 + ε) ×ˢ sphere 0 1) := by
    ext z
    constructor
    · rintro ⟨h1, h2⟩
      have hz : ‖z‖ ≠ 0 := by linarith
      refine ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨⟨h1, h2⟩, ?_⟩, ?_⟩
      · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
      · change ‖z‖ • ‖z‖⁻¹ • z = z
        rw [smul_smul, mul_inv_cancel₀ hz, one_smul]
    · rintro ⟨⟨r, u⟩, ⟨⟨hr1, hr2⟩, hu⟩, rfl⟩
      have hu' : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      change 1 < ‖r • u‖ ∧ ‖r • u‖ < 1 + ε
      rw [norm_smul, hu', mul_one, Real.norm_eq_abs, abs_of_pos (by linarith)]
      exact ⟨hr1, hr2⟩
  rw [heq]
  exact (hI.prod hS).image _ (continuous_fst.smul continuous_snd).continuousOn

private theorem connected_outer_neighborhood {J Z : Set Schoenflies.Plane}
    (hJ : Schoenflies.IsJordanCurve J) (hZ : IsClosed Z) (hJZ : Disjoint J Z) :
    ∃ N : Set Schoenflies.Plane, IsOpen N ∧ J ⊆ N ∧ Disjoint N Z ∧
      IsConnected (N \ closure (Schoenflies.inside J)) := by
  obtain ⟨e, hJe, hDe, -⟩ := jordan_disk_to_unit_ball hJ
  have hSZ : sphere (0 : Schoenflies.Plane) 1 ⊆ (e '' Z)ᶜ := by
    rw [← hJe]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', hxx'⟩
    rw [e.injective hxx'] at hx'
    exact disjoint_left.mp hJZ hx hx'
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_sphere (0 : Schoenflies.Plane) 1).exists_thickening_subset_open
      (e.isClosed_image.mpr hZ).isOpen_compl hSZ
  set ε : ℝ := min δ (1 / 2)
  have hε : 0 < ε := lt_min hδ (by norm_num)
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε2 : ε ≤ 1 / 2 := min_le_right _ _
  let A : Set Schoenflies.Plane := {z | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}
  have hAopen : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hAthick : A ⊆ thickening δ (sphere (0 : Schoenflies.Plane) 1) := by
    rintro z ⟨h1, h2⟩
    have hz : ‖z‖ ≠ 0 := by linarith
    rw [mem_thickening_iff]
    refine ⟨‖z‖⁻¹ • z, ?_, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
    · have hu : ‖‖z‖⁻¹ • z‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hz]
      have hzz : z - ‖z‖⁻¹ • z = (‖z‖ - 1) • (‖z‖⁻¹ • z) := by
        rw [smul_smul, sub_mul, mul_inv_cancel₀ hz, one_mul, sub_smul, one_smul]
      rw [dist_eq_norm, hzz, norm_smul, hu, mul_one, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith
  have hpre : closure (Schoenflies.inside J) = e ⁻¹' closedBall 0 1 := by
    rw [← hDe, e.preimage_image]
  refine ⟨e ⁻¹' A, hAopen.preimage e.continuous, ?_, ?_, ?_⟩
  · intro x hx
    have hx' : e x ∈ sphere (0 : Schoenflies.Plane) 1 := hJe ▸ mem_image_of_mem e hx
    have h1 : ‖e x‖ = 1 := mem_sphere_zero_iff_norm.mp hx'
    change 1 - ε < ‖e x‖ ∧ ‖e x‖ < 1 + ε
    rw [h1]
    constructor <;> linarith
  · rw [disjoint_left]
    intro x hxA hxZ
    exact hthick (hAthick hxA) (mem_image_of_mem e hxZ)
  · have heq : e ⁻¹' A \ closure (Schoenflies.inside J) =
        e.symm '' {z : Schoenflies.Plane | 1 < ‖z‖ ∧ ‖z‖ < 1 + ε} := by
      rw [hpre, ← preimage_sdiff, e.image_symm]
      congr 1
      ext z
      simp only [A, mem_sdiff, mem_ofPred_eq, mem_closedBall, dist_zero_right, not_le]
      constructor
      · rintro ⟨⟨-, h2⟩, h3⟩
        exact ⟨h3, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨by linarith, h2⟩, h1⟩
    rw [heq]
    exact (connected_round_outer_ring hε).image _ e.symm.continuous.continuousOn

theorem exists_exact_filling_of_nullhomotopic_jordan_boundary {Y : Type*}
    [TopologicalSpace Y] {J : Set Schoenflies.Plane} (hJ : Schoenflies.IsJordanCurve J)
    {B : Set Y} (b : C(J, B)) (hb : b.Nullhomotopic) :
    ∃ G : Schoenflies.Plane → Y, ContinuousOn G (closure (Schoenflies.inside J)) ∧
      MapsTo G (closure (Schoenflies.inside J)) B ∧ ∀ z : J, G z = b z := by
  classical
  obtain ⟨e, hJe, hDe, -⟩ := jordan_disk_to_unit_ball hJ
  have hfr := frontier_closedBall (0 : Schoenflies.Plane) one_ne_zero
  have hi : (interior (closedBall (0 : Schoenflies.Plane) 1)).Nonempty := by
    rw [interior_closedBall (0 : Schoenflies.Plane) one_ne_zero]
    exact nonempty_ball.mpr one_pos
  have hback : ∀ z ∈ frontier (closedBall (0 : Schoenflies.Plane) 1), e.symm z ∈ J := by
    intro z hz
    rw [hfr, ← hJe] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rwa [e.symm_apply_apply]
  let k : C(frontier (closedBall (0 : Schoenflies.Plane) 1), J) :=
    ⟨fun z => ⟨e.symm z, hback z z.2⟩,
      (e.symm.continuous.comp continuous_subtype_val).subtype_mk _⟩
  obtain ⟨F, hF⟩ := plane_null_extension
    (isCompact_closedBall (0 : Schoenflies.Plane) 1) (convex_closedBall 0 1) hi (b.comp k)
    (hb.comp_left k)
  have hJne : J.Nonempty := by
    obtain ⟨f, -, hfJ⟩ := hJ
    exact ⟨f 0, hfJ ▸ mem_image_of_mem f Schoenflies.zero_mem_I⟩
  obtain ⟨j₀, hj₀⟩ := hJne
  have hmem : ∀ x ∈ closure (Schoenflies.inside J), e x ∈ closedBall (0 : Schoenflies.Plane) 1 :=
    fun x hx => hDe ▸ mem_image_of_mem e hx
  let G : Schoenflies.Plane → Y := fun x =>
    if h : e x ∈ closedBall (0 : Schoenflies.Plane) 1 then (F ⟨e x, h⟩ : Y) else b ⟨j₀, hj₀⟩
  refine ⟨G, ?_, ?_, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp (F.continuous.comp
      ((e.continuous.comp continuous_subtype_val).subtype_mk fun x => hmem x x.2))).congr ?_
    intro x
    change (F ⟨e x, hmem x x.2⟩ : Y) = G x
    simp only [G, dif_pos (hmem x x.2)]
  · intro x hx
    simp only [G, dif_pos (hmem x hx)]
    exact (F _).2
  · intro z
    have hz : e z ∈ frontier (closedBall (0 : Schoenflies.Plane) 1) := by
      rw [hfr, ← hJe]
      exact mem_image_of_mem e z.2
    have hzb : e z ∈ closedBall (0 : Schoenflies.Plane) 1 :=
      (isCompact_closedBall _ _).isClosed.frontier_subset hz
    change G z = b z
    simp only [G, dif_pos hzb]
    have h' : (F ⟨e z, hzb⟩ : Y) = ((b.comp k) ⟨e z, hz⟩ : Y) := congrArg Subtype.val (hF ⟨e z, hz⟩)
    have hk : k ⟨e z, hz⟩ = z := Subtype.ext (e.symm_apply_apply z)
    rw [h']
    change (b (k ⟨e z, hz⟩) : Y) = b z
    rw [hk]

private theorem nullhomotopic_of_continuous_map_on_plball {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {Y : Type*} [TopologicalSpace Y] {n : ℕ} {D J : Set F}
    (hD : IsPLBall n D) (hJD : J ⊆ D) {X : Set Y} {G : F → Y} (hG : ContinuousOn G D)
    (hGX : MapsTo G D X) (b : C(J, X)) (hb : ∀ z : J, (b z : Y) = G z) : b.Nullhomotopic := by
  let _ := hD.contractibleSpace
  let i : C(J, D) := ⟨Set.inclusion hJD, continuous_inclusion hJD⟩
  let g : C(D, X) := ⟨fun z => ⟨G z, hGX z.2⟩,
    (hG.domRestrict.subtype_mk _)⟩
  have hbg : b = g.comp ((ContinuousMap.id D).comp i) := by
    ext z
    exact hb z
  rw [hbg]
  exact ((id_nullhomotopic D).comp_left i).comp_right g

private theorem jordan_disk_subset_interior {P J : Set Schoenflies.Plane}
    (hP : IsPLBall 2 P) (hJ : Schoenflies.IsJordanCurve J) (hJP : J ⊆ interior P) :
    closure (Schoenflies.inside J) ⊆ interior P := by
  have hPJ : Schoenflies.IsJordanCurve (frontier P) :=
    isJordanCurve_of_isPLSphere_one hP.isPLSphere_frontier
  have hint := PlanarJordan.interior_eq_inside_frontier_of_isCompact hP.isPolyhedron.isCompact hPJ
    hP.interior_nonempty
  have hsub : Schoenflies.inside J ⊆ Schoenflies.inside (frontier P) :=
    PlanarJordan.inside_subset_of_subset_closure_inside (Schoenflies.jordan_curve_theorem hPJ)
      (Schoenflies.jordan_curve_theorem hJ) (hJP.trans (hint ▸ subset_closure))
  rw [closure_eq_self_union_frontier, (Schoenflies.jordan_curve_theorem hJ).frontier_inside, hint]
  exact union_subset hsub (hJP.trans hint.subset)

theorem exists_first_side_filling_of_finite_circle_decomposition {Y : Type*}
    [TopologicalSpace Y] {P : Set Schoenflies.Plane} (hP : IsPLBall 2 P) {XW XR : Set Y}
    {C : Set (Set Schoenflies.Plane)} (B : Set Schoenflies.Plane → Set Y)
    (hB : ∀ c ∈ C, B c ⊆ XW ∩ XR)
    (hfillW : ∀ c ∈ C, ∀ G : Schoenflies.Plane → Y,
      ContinuousOn G (closure (Schoenflies.inside c)) →
      MapsTo G (closure (Schoenflies.inside c)) XW → MapsTo G c (B c) →
      ∃ G' : Schoenflies.Plane → Y, ContinuousOn G' (closure (Schoenflies.inside c)) ∧
        MapsTo G' (closure (Schoenflies.inside c)) (B c) ∧ EqOn G' G c)
    (hfillR : ∀ c ∈ C, ∀ G : Schoenflies.Plane → Y,
      ContinuousOn G (closure (Schoenflies.inside c)) →
      MapsTo G (closure (Schoenflies.inside c)) XR → MapsTo G c (B c) →
      ∃ G' : Schoenflies.Plane → Y, ContinuousOn G' (closure (Schoenflies.inside c)) ∧
        MapsTo G' (closure (Schoenflies.inside c)) (B c) ∧ EqOn G' G c)
    (hCfin : C.Finite) (hC : ∀ c ∈ C, IsPLSphere 1 c) (hCdisj : C.PairwiseDisjoint id)
    (hCP : ∀ c ∈ C, c ⊆ interior P) {F : Schoenflies.Plane → Y} (hF : ContinuousOn F P)
    (hFB : ∀ c ∈ C, MapsTo F c (B c)) {U V : Set Schoenflies.Plane} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : Disjoint (U ∩ P) (V ∩ P)) (hcover : P \ ⋃₀ C ⊆ U ∪ V)
    (hFU : MapsTo F (U ∩ P) XW) (hFV : MapsTo F (V ∩ P) XR) (hfront : frontier P ⊆ U) :
    ∃ G : Schoenflies.Plane → Y, ContinuousOn G P ∧ MapsTo G P XW ∧ EqOn G F (frontier P) := by
  classical
  have key : ∀ n : ℕ, ∀ S : Set (Set Schoenflies.Plane), S.ncard = n → S ⊆ C → S.Finite →
      (∀ c ∈ S, IsPLSphere 1 c) → S.PairwiseDisjoint id → (∀ c ∈ S, c ⊆ interior P) →
      ∀ F : Schoenflies.Plane → Y, ContinuousOn F P → (∀ c ∈ S, MapsTo F c (B c)) →
      ∀ U V : Set Schoenflies.Plane, IsOpen U → IsOpen V → Disjoint (U ∩ P) (V ∩ P) →
      P \ ⋃₀ S ⊆ U ∪ V → MapsTo F (U ∩ P) XW → MapsTo F (V ∩ P) XR → frontier P ⊆ U →
      ∃ G : Schoenflies.Plane → Y, ContinuousOn G P ∧ MapsTo G P XW ∧
        EqOn G F (frontier P) := by
    intro n
    have hUVdisj (U V S : Set Schoenflies.Plane) (hUV : Disjoint (U ∩ P) (V ∩ P)) (hS : S ⊆ P) :
        S ∩ (U ∩ V) = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun x hx => ?_
      exact disjoint_left.mp hUV ⟨hx.2.1, hS hx.1⟩ ⟨hx.2.2, hS hx.1⟩
    have hfrontP : frontier P ⊆ P := hP.isPolyhedron.isClosed.frontier_subset
    induction n with
    | zero =>
      intro S hn _ hSfin _ _ _ F hF _ U V hU hV hUV hcover hFU _ hfront
      have hSe : S = ∅ := (Set.ncard_eq_zero hSfin).mp hn
      subst hSe
      have hPUV : P ⊆ U ∪ V := by simpa using hcover
      rcases isPreconnected_iff_subset_of_disjoint.mp hP.isConnected.isPreconnected U V hU hV hPUV
        (hUVdisj U V P hUV subset_rfl) with hPU | hPV
      · exact ⟨F, hF, fun x hx => hFU ⟨hPU hx, hx⟩, fun _ _ => rfl⟩
      · exfalso
        obtain ⟨x, hx⟩ := hP.isPLSphere_frontier.nonempty
        exact disjoint_left.mp hUV ⟨hfront hx, hfrontP hx⟩ ⟨hPV (hfrontP hx), hfrontP hx⟩
    | succ n ih =>
      intro S hn hSC hSfin hS hSdisj hSP F hF hFB U V hU hV hUV hcover hFU hFV hfront
      have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
      obtain ⟨J, hJC, D, hD, hDfr, hDC⟩ := exists_innermost_isPLBall hSfin hne hS 0
        (fun c hc T hT hcT x hx => (disjoint_left.mp (hSdisj hc hT hcT) hx.1 hx.2).elim)
      have hJj := isJordanCurve_of_isPLSphere_one (hS J hJC)
      have hsepJ := Schoenflies.jordan_curve_theorem hJj
      have hDeq : closure (Schoenflies.inside J) = D := by
        have h := PlanarJordan.closure_inside_frontier_eq_of_isCompact hD.isPolyhedron.isCompact
          (hDfr ▸ hJj) hD.interior_nonempty
        rwa [hDfr] at h
      have hintD : interior D = Schoenflies.inside J := by
        have h := PlanarJordan.interior_eq_inside_frontier_of_isCompact hD.isPolyhedron.isCompact
          (hDfr ▸ hJj) hD.interior_nonempty
        rwa [hDfr] at h
      have hDclosed : IsClosed D := hD.isPolyhedron.isClosed
      have hDint : D ⊆ interior P :=
        hDeq ▸ jordan_disk_subset_interior hP hJj (hSP J hJC)
      have hDP : D ⊆ P := hDint.trans interior_subset
      have hJD : J ⊆ D := hDfr ▸ hDclosed.frontier_subset
      have hmemJ : ∀ x ∈ D, x ∉ interior D → x ∈ J := fun x hx hxi => by
        rw [← hDfr]
        exact ⟨subset_closure hx, hxi⟩
      have hDother : ∀ c ∈ S, c ≠ J → Disjoint c D := by
        intro c hc hcJ
        rw [disjoint_left]
        intro x hxc hxD
        have hxJ : x ∈ J := hDC.subset ⟨⟨c, hc, hxc⟩, hxD⟩
        exact disjoint_left.mp (hSdisj hc hJC hcJ) hxc hxJ
      have hintsub : interior D ⊆ P \ ⋃₀ S := by
        intro x hx
        refine ⟨hDP (interior_subset hx), fun hxC => ?_⟩
        have hxJ : x ∈ J := hDC.subset ⟨hxC, interior_subset hx⟩
        rw [← hDfr] at hxJ
        exact hxJ.2 hx
      have hintconn : IsPreconnected (interior D) := hintD ▸ hsepJ.isConnected_inside.isPreconnected
      have hBJ := hB J (hSC hJC)
      have hFJ : MapsTo F J (B J) := hFB J hJC
      have hFD : ContinuousOn F (closure (Schoenflies.inside J)) := hDeq ▸ hF.mono hDP
      obtain ⟨G', hG'c, hG'B, hG'eq⟩ :
          ∃ G' : Schoenflies.Plane → Y, ContinuousOn G' D ∧ MapsTo G' D (B J) ∧ EqOn G' F J := by
        rcases isPreconnected_iff_subset_of_disjoint.mp hintconn U V hU hV (hintsub.trans hcover)
            (hUVdisj U V _ hUV (interior_subset.trans hDP)) with hsub | hsub
        · obtain ⟨G', h1, h2, h3⟩ := hfillW J (hSC hJC) F hFD (by
            rw [hDeq]
            intro x hx
            by_cases hxi : x ∈ interior D
            · exact hFU ⟨hsub hxi, hDP hx⟩
            · exact (hBJ (hFJ (hmemJ x hx hxi))).1) hFJ
          exact ⟨G', hDeq ▸ h1, hDeq ▸ h2, h3⟩
        · obtain ⟨G', h1, h2, h3⟩ := hfillR J (hSC hJC) F hFD (by
            rw [hDeq]
            intro x hx
            by_cases hxi : x ∈ interior D
            · exact hFV ⟨hsub hxi, hDP hx⟩
            · exact (hBJ (hFJ (hmemJ x hx hxi))).2) hFJ
          exact ⟨G', hDeq ▸ h1, hDeq ▸ h2, h3⟩
      set S' := S \ {J} with hS'def
      have hS'fin : S'.Finite := hSfin.subset sdiff_subset
      have hZ : IsClosed ((⋃₀ S') ∪ (interior P)ᶜ) := by
        refine IsClosed.union ?_ isOpen_interior.isClosed_compl
        rw [sUnion_eq_biUnion]
        exact hS'fin.isClosed_biUnion fun c hc => (hS c hc.1).isPolyhedron.isClosed
      have hJZ : Disjoint J ((⋃₀ S') ∪ (interior P)ᶜ) := by
        rw [disjoint_union_right, disjoint_sUnion_right]
        refine ⟨fun c hc => hSdisj hJC hc.1 (Ne.symm hc.2), ?_⟩
        exact disjoint_compl_right_iff_subset.mpr (hSP J hJC)
      obtain ⟨N, hN, hJN, hNZ, hNconn⟩ := connected_outer_neighborhood hJj hZ hJZ
      rw [hDeq] at hNconn
      have hNP : N ⊆ interior P := fun x hx => by
        by_contra h
        exact disjoint_left.mp hNZ hx (Or.inr h)
      have hNsub : N \ D ⊆ P \ ⋃₀ S := by
        rintro x ⟨hxN, hxD⟩
        refine ⟨interior_subset (hNP hxN), ?_⟩
        rintro ⟨c, hc, hxc⟩
        by_cases hcJ : c = J
        · subst hcJ
          exact hxD (hJD hxc)
        · exact disjoint_left.mp hNZ hxN (Or.inl ⟨c, ⟨hc, hcJ⟩, hxc⟩)
      let F' : Schoenflies.Plane → Y := D.piecewise G' F
      have hF'D : EqOn F' G' D := fun x hx => D.piecewise_eq_of_mem _ _ hx
      have hF'nD : ∀ x, x ∉ D → F' x = F x := fun x hx => D.piecewise_eq_of_notMem _ _ hx
      have hF'out : EqOn F' F (P \ interior D) := by
        intro x hx
        by_cases hxD : x ∈ D
        · rw [hF'D hxD]
          exact hG'eq (hmemJ x hxD hx.2)
        · exact hF'nD x hxD
      have hF'c : ContinuousOn F' P := by
        have h1 : ContinuousOn F' (P \ interior D) := (hF.mono sdiff_subset).congr hF'out
        have h2 : ContinuousOn F' D := hG'c.congr hF'D
        refine (h1.union_of_isClosed h2 (hP.isPolyhedron.isClosed.sdiff isOpen_interior)
          hDclosed).mono fun x hx => ?_
        by_cases hxi : x ∈ interior D
        · exact Or.inr (interior_subset hxi)
        · exact Or.inl ⟨hx, hxi⟩
      have hfrontD : Disjoint (frontier P) D := by
        rw [disjoint_left]
        intro x hx hxD
        exact hx.2 (hDint hxD)
      have hF'front : EqOn F' F (frontier P) := fun x hx =>
        hF'out ⟨hfrontP hx, fun hxi => disjoint_left.mp hfrontD hx (interior_subset hxi)⟩
      have hF'B : ∀ c ∈ S', MapsTo F' c (B c) := by
        intro c hc x hx
        have hxD : x ∉ D := disjoint_left.mp (hDother c hc.1 hc.2) hx
        rw [hF'nD x hxD]
        exact hFB c hc.1 hx
      have hcoverJ : ∀ x ∈ P \ ⋃₀ S', x ∉ J → x ∉ interior D → x ∈ (U ∪ V) \ D := by
        intro x hx hxJ hxi
        have hxD : x ∉ D := fun hxD => hxJ (hmemJ x hxD hxi)
        refine ⟨hcover ⟨hx.1, fun hxC => ?_⟩, hxD⟩
        obtain ⟨c, hc, hxc⟩ := hxC
        by_cases hcJ : c = J
        · subst hcJ
          exact hxJ hxc
        · exact hx.2 ⟨c, ⟨hc, hcJ⟩, hxc⟩
      obtain ⟨U', V', hU', hV', hUV', hcover', hFU', hFV', hfront'⟩ :
          ∃ U' V' : Set Schoenflies.Plane, IsOpen U' ∧ IsOpen V' ∧ Disjoint (U' ∩ P) (V' ∩ P) ∧
            P \ ⋃₀ S' ⊆ U' ∪ V' ∧ MapsTo F' (U' ∩ P) XW ∧ MapsTo F' (V' ∩ P) XR ∧
            frontier P ⊆ U' := by
        rcases isPreconnected_iff_subset_of_disjoint.mp hNconn.isPreconnected U V hU hV
            (hNsub.trans hcover) (hUVdisj U V _ hUV fun x hx => interior_subset (hNP hx.1))
          with hNU | hNV
        · refine ⟨U ∪ N ∪ interior D, V \ D, (hU.union hN).union isOpen_interior,
            hV.sdiff hDclosed, ?_, ?_, ?_, ?_, fun x hx => hfront hx |> Or.inl |> Or.inl⟩
          · rw [disjoint_left]
            rintro x ⟨(hxU | hxN) | hxi, hxP⟩ ⟨⟨hxV, hxD⟩, -⟩
            · exact disjoint_left.mp hUV ⟨hxU, hxP⟩ ⟨hxV, hxP⟩
            · exact disjoint_left.mp hUV ⟨hNU ⟨hxN, hxD⟩, hxP⟩ ⟨hxV, hxP⟩
            · exact hxD (interior_subset hxi)
          · intro x hx
            by_cases hxJ : x ∈ J
            · exact Or.inl (Or.inl (Or.inr (hJN hxJ)))
            by_cases hxi : x ∈ interior D
            · exact Or.inl (Or.inr hxi)
            obtain ⟨hxUV, hxD⟩ := hcoverJ x hx hxJ hxi
            rcases hxUV with hxU | hxV
            · exact Or.inl (Or.inl (Or.inl hxU))
            · exact Or.inr ⟨hxV, hxD⟩
          · rintro x ⟨hxU', hxP⟩
            by_cases hxD : x ∈ D
            · rw [hF'D hxD]
              exact (hBJ (hG'B hxD)).1
            · rw [hF'nD x hxD]
              rcases hxU' with (hxU | hxN) | hxi
              · exact hFU ⟨hxU, hxP⟩
              · exact hFU ⟨hNU ⟨hxN, hxD⟩, hxP⟩
              · exact absurd (interior_subset hxi) hxD
          · rintro x ⟨⟨hxV, hxD⟩, hxP⟩
            rw [hF'nD x hxD]
            exact hFV ⟨hxV, hxP⟩
        · refine ⟨U \ D, V ∪ N ∪ interior D, hU.sdiff hDclosed,
            (hV.union hN).union isOpen_interior, ?_, ?_, ?_, ?_, ?_⟩
          · rw [disjoint_left]
            rintro x ⟨⟨hxU, hxD⟩, hxP⟩ ⟨(hxV | hxN) | hxi, -⟩
            · exact disjoint_left.mp hUV ⟨hxU, hxP⟩ ⟨hxV, hxP⟩
            · exact disjoint_left.mp hUV ⟨hxU, hxP⟩ ⟨hNV ⟨hxN, hxD⟩, hxP⟩
            · exact hxD (interior_subset hxi)
          · intro x hx
            by_cases hxJ : x ∈ J
            · exact Or.inr (Or.inl (Or.inr (hJN hxJ)))
            by_cases hxi : x ∈ interior D
            · exact Or.inr (Or.inr hxi)
            obtain ⟨hxUV, hxD⟩ := hcoverJ x hx hxJ hxi
            rcases hxUV with hxU | hxV
            · exact Or.inl ⟨hxU, hxD⟩
            · exact Or.inr (Or.inl (Or.inl hxV))
          · rintro x ⟨⟨hxU, hxD⟩, hxP⟩
            rw [hF'nD x hxD]
            exact hFU ⟨hxU, hxP⟩
          · rintro x ⟨hxV', hxP⟩
            by_cases hxD : x ∈ D
            · rw [hF'D hxD]
              exact (hBJ (hG'B hxD)).2
            · rw [hF'nD x hxD]
              rcases hxV' with (hxV | hxN) | hxi
              · exact hFV ⟨hxV, hxP⟩
              · exact hFV ⟨hNV ⟨hxN, hxD⟩, hxP⟩
              · exact absurd (interior_subset hxi) hxD
          · intro x hx
            exact ⟨hfront hx, fun hxD => disjoint_left.mp hfrontD hx hxD⟩
      have hn' : S'.ncard = n := by
        rw [hS'def, Set.ncard_sdiff_singleton_of_mem hJC, hn]
        omega
      obtain ⟨G, hGc, hGX, hGeq⟩ := ih S' hn' (sdiff_subset.trans hSC) hS'fin
        (fun c hc => hS c hc.1) (hSdisj.subset sdiff_subset) (fun c hc => hSP c hc.1)
        F' hF'c hF'B U' V' hU' hV' hUV' hcover' hFU' hFV' hfront'
      exact ⟨G, hGc, hGX, fun x hx => (hGeq hx).trans (hF'front hx)⟩
  exact key _ C rfl subset_rfl hCfin hC hCdisj hCP F hF hFB U V hU hV hUV hcover hFU hFV hfront


end RauzyN4.BingFiniteJordanDiskPasting
