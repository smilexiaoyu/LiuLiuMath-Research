import RauzyN4.BingBoundaryPointBuffer
import RauzyN4.BingNestedTerminalFlags
import DifferentialGeometry.Topology.PiecewiseLinear.BallRegularClosed
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingShortPhysicalCrossing

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Last exit from the inner solid and first subsequent exit from the outer
interior, both on the same physical straight line. -/
structure Cut (P Q : Set E) (u v : E) (c d : ℝ) : Prop where
  positive : 0 < c
  ordered : c < d
  below_one : d < 1
  old_front : AffineMap.lineMap u v c ∈ frontier P
  new_front : AffineMap.lineMap u v d ∈ frontier Q
  after_old : ∀ t, c < t → t ≤ 1 → AffineMap.lineMap u v t ∉ P
  before_new : ∀ t, c ≤ t → t < d → AffineMap.lineMap u v t ∈ interior Q

theorem cut_on_line {P Q : Set E} (hP : IsClosed P) (hQ : IsClosed Q)
    (nested : P ⊆ interior Q) {u v : E} (hu : u ∈ interior P) (hv : v ∉ Q) :
    ∃ c d, Cut P Q u v c d := by
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap u v
  have cont : Continuous L := AffineMap.lineMap_continuous
  have L0 : L 0 = u := AffineMap.lineMap_apply_zero u v
  have L1 : L 1 = v := AffineMap.lineMap_apply_one u v
  let innerHits := Icc (0:ℝ) 1 ∩ L ⁻¹' P
  have compactIn : IsCompact innerHits := isCompact_Icc.inter_right (hP.preimage cont)
  have at0 : (0:ℝ) ∈ innerHits := by
    refine ⟨⟨le_rfl,zero_le_one⟩,?_⟩
    change L 0 ∈ P
    rw [L0]
    exact interior_subset hu
  obtain ⟨c,hitC,last⟩ := compactIn.exists_isGreatest ⟨_,at0⟩
  have c01 : c ∈ Icc (0:ℝ) 1 := hitC.1
  have inP : L c ∈ P := hitC.2
  have c1 : c < 1 := c01.2.lt_of_ne (fun h => hv (L1 ▸ interior_subset (nested (h ▸ inP))))
  have past : ∀ t, c < t → t ≤ 1 → L t ∉ P := fun t hct ht h =>
    hct.not_ge (last (show t ∈ innerHits from ⟨⟨c01.1.trans hct.le,ht⟩,h⟩))
  have mapPast : MapsTo L (Ioo c 1) Pᶜ := fun t ht => past t ht.1 ht.2.le
  have ccl : c ∈ closure (Ioo c 1) := by rw [closure_Ioo c1.ne]; exact ⟨le_rfl,c1.le⟩
  have old : L c ∈ frontier P := by
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure inP,mapPast.closure cont ccl⟩
  have pos : 0 < c := c01.1.lt_of_ne (fun h => old.2 (by rwa [← h,L0]))
  let outerHits := Icc c 1 ∩ L ⁻¹' (interior Q)ᶜ
  have compactOut : IsCompact outerHits := isCompact_Icc.inter_right (isOpen_interior.isClosed_compl.preimage cont)
  have at1 : (1:ℝ) ∈ outerHits := ⟨⟨c1.le,le_rfl⟩,fun h => hv (L1 ▸ interior_subset h)⟩
  obtain ⟨d,hitD,first⟩ := compactOut.exists_isLeast ⟨_,at1⟩
  have dI : d ∈ Icc c 1 := hitD.1
  have outside : L d ∉ interior Q := hitD.2
  have cd : c < d := dI.1.lt_of_ne (fun h => outside (h ▸ nested inP))
  have before : ∀ t, c ≤ t → t < d → L t ∈ interior Q := by
    intro t ht hd
    by_contra h
    exact hd.not_ge (first (show t ∈ outerHits from ⟨⟨ht,hd.le.trans dI.2⟩,h⟩))
  have mapMid : MapsTo L (Ioo c d) Q := fun t ht => interior_subset (before t ht.1.le ht.2)
  have dcl : d ∈ closure (Ioo c d) := by rw [closure_Ioo cd.ne]; exact ⟨cd.le,le_rfl⟩
  have outer : L d ∈ frontier Q := ⟨mapMid.closure cont dcl,outside⟩
  have d1 : d < 1 := dI.2.lt_of_ne (fun h => hv (L1 ▸ h ▸ hQ.frontier_subset outer))
  exact ⟨c,d,pos,cd,d1,old,outer,past,before⟩

/-- The physical diameter bound uses the length of the uncut chord. -/
theorem cut_geometry {P Q : Set E} {u v : E} {c d : ℝ} (cut : Cut P Q u v c d)
    (hP : IsClosed P) (hQ : IsClosed Q) (nested : P ⊆ interior Q) :
    let x := AffineMap.lineMap u v c
    let y := AffineMap.lineMap u v d
    x ≠ y ∧ IsPLBall 1 (segment ℝ x y) ∧
      segment ℝ x y ⊆ segment ℝ u v ∩ Q ∧
      openSegment ℝ x y ⊆ interior Q \ P ∧
      diam (segment ℝ x y) ≤ dist u v := by
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap u v
  change L c ≠ L d ∧ _
  have neq : L c ≠ L d := by
    intro eq
    exact cut.new_front.2 (eq ▸ nested (hP.frontier_subset cut.old_front))
  have closedSeg : segment ℝ (L c) (L d) = L '' Icc c d := by
    rw [← image_segment, segment_eq_Icc cut.ordered.le]
  have openSeg : openSegment ℝ (L c) (L d) = L '' Ioo c d := by
    rw [← image_openSegment, openSegment_eq_Ioo cut.ordered]
  have hsub {t : ℝ} (ht : t ∈ Icc c d) : t ∈ Icc (0 : ℝ) 1 :=
    ⟨cut.positive.le.trans ht.1,ht.2.trans cut.below_one.le⟩
  refine ⟨neq,isPLBall_segment neq,?_,?_,?_⟩
  · change segment ℝ (L c) (L d) ⊆ _
    rw [closedSeg]
    rintro _ ⟨t,ht,rfl⟩
    refine ⟨lineMap_mem_segment ℝ u v (hsub ht),?_⟩
    rcases ht.2.lt_or_eq with h | h
    · exact interior_subset (cut.before_new _ ht.1 h)
    · subst t
      exact hQ.frontier_subset cut.new_front
  · change openSegment ℝ (L c) (L d) ⊆ _
    rw [openSeg]
    rintro _ ⟨t,ht,rfl⟩
    exact ⟨cut.before_new _ ht.1.le ht.2,cut.after_old _ ht.1 (ht.2.trans cut.below_one).le⟩
  · change diam (segment ℝ (L c) (L d)) ≤ _
    rw [closedSeg]
    apply diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    have hab : dist a b ≤ 1 := by
      rw [Real.dist_eq,abs_le]
      exact ⟨by linarith [(hsub ha).1,(hsub hb).2], by linarith [(hsub ha).2,(hsub hb).1]⟩
    change dist (AffineMap.lineMap u v a) (AffineMap.lineMap u v b) ≤ _
    rw [dist_lineMap_lineMap]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hab (dist_nonneg (x := u) (y := v))

/-- At a prescribed boundary mark and any paid inner stage below the radius,
every later filled terminal has an actual straight shell-crossing in the ball.
Both its physical diameter and its entire position obey the same radius. -/
theorem actual_short_crossing {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))) :
    ∃ D : ℕ → Set E, (∀ i, IsPLBall 3 (D i)) ∧
      (∀ i, frontier (D i) = terminal s i) ∧ (∀ i, D i ⊆ euclideanInside) ∧
      (∀ i j, i < j → D i ⊆ interior (D j)) ∧
      ∀ p ∈ fixedWordBoundary, ∀ k l, k < l → ∀ ε : ℝ, b k ≤ ε →
        ∃ x ∈ terminal s k, ∃ y ∈ terminal s l, x ≠ y ∧ IsPLBall 1 (segment ℝ x y) ∧
          segment ℝ x y ⊆ ball p ε ∩ D l ∧
          openSegment ℝ x y ⊆ interior (D l) \ D k ∧ diam (segment ℝ x y) < ε := by
  obtain ⟨D,hD,hfr,inside,nested⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  refine ⟨D,hD,hfr,inside,nested,?_⟩
  intro p hp k l hkl ε hε
  have outside : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  obtain ⟨z,hz,hnear⟩ := BingFiniteGeometricHistory.meets_every_boundary_point s k
    (F (k+1)).chart (s k).sphere_image p hp
  have zfront : (F (k+1)).chart z ∈ frontier (D k) := by
    rw [hfr]
    exact (s k).sphere_image.subset (mem_image_of_mem _ hz)
  have zcl : (F (k+1)).chart z ∈ closure (interior (D k)) := by
    rw [(hD k).closure_interior_of_finrank (by simp)]
    exact (hD k).isPolyhedron.isClosed.frontier_subset zfront
  obtain ⟨u,huB,hu⟩ := _root_.mem_closure_iff.mp zcl (ball p ε) isOpen_ball (hnear.trans_le hε)
  obtain ⟨c,d,cut⟩ := cut_on_line (hD k).isPolyhedron.isClosed (hD l).isPolyhedron.isClosed
    (nested k l hkl) hu (fun h => outside hp (inside l h))
  obtain ⟨neq,arc,full,mid,small⟩ := cut_geometry cut (hD k).isPolyhedron.isClosed
    (hD l).isPolyhedron.isClosed (nested k l hkl)
  have whole : segment ℝ u p ⊆ ball p ε :=
    (convex_ball p ε).segment_subset huB (mem_ball_self (pos_of_mem_ball huB))
  exact ⟨_,(hfr k).subset cut.old_front,_,(hfr l).subset cut.new_front,neq,arc,
    fun z h => ⟨whole (full h).1,(full h).2⟩,mid,small.trans_lt (mem_ball.mp huB)⟩

/-- The complete solid and its complete frontier in a physical open ball. -/
structure FlatEnd (D : Set E) (x direction : E) : Prop where
  neighborhood : ∃ r > 0, ∃ n : E, 0 < inner ℝ n direction ∧
    D ∩ ball x r = {z | inner ℝ n (z-x) ≤ 0} ∩ ball x r ∧
    frontier D ∩ ball x r = {z | inner ℝ n (z-x) = 0} ∩ ball x r

/-- On a smaller closed ball the whole closed planar disk is the surface
trace, including its bounding circle. -/
theorem FlatEnd.closed_patch {D : Set E} {x dir : E} (h : FlatEnd D x dir) :
    ∃ ρ > 0, ∃ n : E, 0 < inner ℝ n dir ∧
      D ∩ closedBall x ρ = {z | inner ℝ n (z-x) ≤ 0} ∩ closedBall x ρ ∧
      frontier D ∩ closedBall x ρ = {z | inner ℝ n (z-x) = 0} ∩ closedBall x ρ := by
  obtain ⟨r,hr,n,hn,hD,hS⟩ := h.neighborhood
  have sub : closedBall x (r/2) ⊆ ball x r := closedBall_subset_ball (half_lt_self hr)
  have restrict {K L : Set E} (eq : K ∩ ball x r = L ∩ ball x r) :
      K ∩ closedBall x (r/2) = L ∩ closedBall x (r/2) := by
    ext z
    exact ⟨fun hz => ⟨(eq.subset ⟨hz.1,sub hz.2⟩).1,hz.2⟩,
      fun hz => ⟨(eq.symm.subset ⟨hz.1,sub hz.2⟩).1,hz.2⟩⟩
  exact ⟨r/2,half_pos hr,n,hn,restrict hD,restrict hS⟩

private theorem flatEnd_of_half {D : Set E} {x dir n : E} {r : ℝ} (hr : 0 < r)
    (hn : 0 < inner ℝ n dir)
    (half : D ∩ ball x r = {z | inner ℝ n (z-x) ≤ 0} ∩ ball x r) : FlatEnd D x dir := by
  let L : E →L[ℝ] ℝ := innerSL ℝ n
  have hn' : L dir ≠ 0 := ne_of_gt hn
  have surj : Function.Surjective L := L.toLinearMap.surjective (by
    intro h
    exact hn' (LinearMap.congr_fun h dir))
  have H : {z : E | inner ℝ n (z-x) ≤ 0} = L ⁻¹' Iic (L x) := by
    ext z
    change inner ℝ n (z-x) ≤ 0 ↔ inner ℝ n z ≤ inner ℝ n x
    rw [inner_sub_right,sub_nonpos]
  have bd : frontier {z : E | inner ℝ n (z-x) ≤ 0} = {z | inner ℝ n (z-x) = 0} := by
    rw [H,L.frontier_preimage surj,frontier_Iic]
    ext z
    change inner ℝ n z = inner ℝ n x ↔ inner ℝ n (z-x) = 0
    rw [inner_sub_right,sub_eq_zero]
  refine ⟨r,hr,n,hn,half,?_⟩
  rw [← frontier_inter_open_inter isOpen_ball,half,frontier_inter_open_inter isOpen_ball,bd]

/- The private finite-face arguments below are adapted from the identically
named lemmas in DifferentialGeometry's Section34TubeGeneralPosition,
Section34TubeGeneralPath, Section34CompactFaceEnvelopes and Section34ThroughTube
(Apache 2.0, DifferentialGeometry contributors, 2026). Only the elementary
finite-complex and affine arguments are needed for this one chord. -/

private theorem side_of_frontier {A X : Set E} (hX : IsClosed X)
    (hA : IsPreconnected A) (hAX : Disjoint A (frontier X)) : A ⊆ interior X ∨ A ⊆ Xᶜ := by
  apply hA.subset_or_subset isOpen_interior hX.isOpen_compl
  · exact Set.disjoint_left.mpr (fun _ hi he => he (interior_subset hi))
  · intro x hx
    by_cases hi : x ∈ interior X
    · exact Or.inl hi
    · exact Or.inr fun h => Set.disjoint_left.mp hAX hx ⟨subset_closure h,hi⟩

private theorem exists_mem_forall_notMem_of_finite {𝒮 : Set (Set E)} (h𝒮 : 𝒮.Finite)
    (hcl : ∀ B ∈ 𝒮, IsClosed B) (hint : ∀ B ∈ 𝒮, interior B = ∅) {O : Set E} (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, ∀ B ∈ 𝒮, x ∉ B := by
  have hZ : IsClosed (⋃₀ 𝒮) ∧ interior (⋃₀ 𝒮) = ∅ := by
    induction 𝒮, h𝒮 using Set.Finite.induction_on with
    | empty => simp
    | @insert B 𝒯 _ _ ih =>
      obtain ⟨ihc, ihi⟩ := ih (fun B' hB' => hcl B' (mem_insert_of_mem _ hB'))
        (fun B' hB' => hint B' (mem_insert_of_mem _ hB'))
      rw [sUnion_insert, union_comm]
      exact ⟨ihc.union (hcl B (mem_insert _ _)),
        (interior_union_isClosed_of_interior_empty ihc (hint B (mem_insert _ _))).trans ihi⟩
  by_contra hno
  push Not at hno
  obtain ⟨x, hx⟩ := hne
  have hsub : O ⊆ ⋃₀ 𝒮 := fun y hy => by
    obtain ⟨B, hB, hyB⟩ := hno y hy
    exact ⟨B, hB, hyB⟩
  have := interior_maximal hsub hO hx
  rw [hZ.2] at this
  exact this

private theorem interior_affineSpan_eq_empty {s : Finset E} (hs : s.card ≤ 3) :
    interior (affineSpan ℝ (s : Set E) : Set E) = ∅ := by
  classical
  rcases s.eq_empty_or_nonempty with h0 | hpos
  · subst h0
    simp
  by_contra hne
  rw [← ne_eq, ← nonempty_iff_ne_empty] at hne
  have htop := affineSpan_eq_top_of_nonempty_interior
    (hne.mono (interior_mono (subset_convexHull ℝ _)))
  rw [AffineSubspace.affineSpan_coe] at htop
  have hdir := congrArg AffineSubspace.direction htop
  rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
  have hfin := congrArg (fun S : Submodule ℝ E => Module.finrank ℝ S) hdir
  simp only [finrank_top, finrank_euclideanSpace_fin] at hfin
  obtain ⟨n, hn⟩ : ∃ n, s.card = n + 1 := ⟨s.card - 1, by have := hpos.card_pos; omega⟩
  have hle := finrank_vectorSpan_image_finset_le ℝ (id : E → E) s hn
  rw [Finset.image_id] at hle
  omega

private theorem interior_setOf_inner_eq_eq_empty {n : E} (hn : n ≠ 0) (c : ℝ) :
    interior {x : E | inner ℝ n x = c} = ∅ := by
  by_contra hne
  rw [← ne_eq, ← nonempty_iff_ne_empty] at hne
  obtain ⟨y, hy⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior y hy
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
  set t := r / (2 * (‖n‖ + 1)) with ht
  have ht0 : 0 < t := div_pos hr (by positivity)
  have hmem : y + t • n ∈ ball y r := by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
      ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [norm_nonneg n]
  have h1 := interior_subset (hball hmem)
  have h2 := interior_subset hy
  simp only [mem_ofPred_eq] at h1 h2
  rw [inner_add_right, real_inner_smul_right, h2] at h1
  nlinarith

private theorem disjoint_segment_of_notMem_affineSpan {u v e₁ e₂ : E}
    (hu : u ∉ affineSpan ℝ ({e₁, e₂} : Set E))
    (hv : v ∉ affineSpan ℝ ({u, e₁, e₂} : Set E)) :
    Disjoint (segment ℝ u v) (segment ℝ e₁ e₂) := by
  refine Set.disjoint_left.mpr fun x hxuv hxe => ?_
  have hxA : x ∈ affineSpan ℝ ({e₁, e₂} : Set E) :=
    convexHull_subset_affineSpan _ (by rw [convexHull_pair]; exact hxe)
  rw [segment_eq_image'] at hxuv
  obtain ⟨t, ⟨ht0, -⟩, rfl⟩ := hxuv
  rcases ht0.lt_or_eq with htpos | htz
  · apply hv
    have hsub : affineSpan ℝ ({e₁, e₂} : Set E) ≤ affineSpan ℝ ({u, e₁, e₂} : Set E) :=
      affineSpan_mono ℝ (subset_insert _ _)
    have huA : u ∈ affineSpan ℝ ({u, e₁, e₂} : Set E) :=
      mem_affineSpan ℝ (mem_insert _ _)
    have hv' : v = AffineMap.lineMap u (u + t • (v - u)) (1 / t) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_smul, one_div,
        inv_mul_cancel₀ htpos.ne', one_smul]
      abel
    rw [hv']
    exact AffineMap.lineMap_mem _ huA (hsub hxA)
  · subst htz
    simp only [zero_smul, add_zero] at hxA
    exact hu hxA

private theorem card_le_three_of_interior_eq_empty (L : Geometry.SimplicialComplex ℝ E)
    (hint : interior L.space = ∅) {σ : Finset E} (hσ : σ ∈ L.faces) : σ.card ≤ 3 := by
  have hind := L.indep hσ
  have hle := hind.card_le_finrank_succ
  have hle2 := (vectorSpan ℝ (range ((↑) : σ → E))).finrank_le
  rw [Fintype.card_coe] at hle
  rw [finrank_euclideanSpace_fin] at hle2
  by_contra hgt
  have h4 : σ.card = Module.finrank ℝ E + 1 := by
    rw [finrank_euclideanSpace_fin]
    omega
  have hne : σ.Nonempty := Finset.card_pos.mp (by omega)
  have hopen := interior_convexHull_eq_openSimplex hind h4
  have hmem : σ.centroid ℝ id ∈ interior L.space :=
    interior_mono (L.convexHull_subset_space hσ) (hopen ▸ centroid_mem_openSimplex hne)
  rw [hint] at hmem
  exact hmem

private theorem exists_card_eq_three_inter_ball_subset (L : Geometry.SimplicialComplex ℝ E)
    [Finite L.faces] (hint : interior L.space = ∅) {p q x : E} (hx : x ∈ L.space)
    (hxs : x ∈ segment ℝ p q)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 → Disjoint (segment ℝ p q) (convexHull ℝ (σ : Set E))) :
    ∃ τ ∈ L.faces, τ.card = 3 ∧ x ∈ convexHull ℝ (τ : Set E) ∧
      ∃ ρ > 0, L.space ∩ ball x ρ ⊆ convexHull ℝ (τ : Set E) := by
  classical
  obtain ⟨τ, hτ, hxτ⟩ := exists_face_mem_openSimplex L hx
  have hxτc : x ∈ convexHull ℝ (τ : Set E) := openSimplex_subset_convexHull τ hxτ
  have hτ3 : τ.card = 3 := by
    have hle := card_le_three_of_interior_eq_empty L hint hτ
    by_contra hne
    exact Set.disjoint_left.mp (hedge τ hτ (by omega)) hxs hxτc
  set far := ⋃ σ ∈ {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E)}, convexHull ℝ (σ : Set E)
    with hfar
  have hfarc : IsClosed far := by
    have hfin : {σ ∈ L.faces | x ∉ convexHull ℝ (σ : Set E)}.Finite :=
      (Set.toFinite L.faces).subset fun σ hσ => hσ.1
    exact hfin.isClosed_biUnion fun σ _ =>
      (σ.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hxfar : x ∉ far := by
    intro h
    obtain ⟨σ, hσ, hxσ⟩ := mem_iUnion₂.mp h
    exact hσ.2 hxσ
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.isOpen_iff.mp hfarc.isOpen_compl x hxfar
  refine ⟨τ, hτ, hτ3, hxτc, ρ, hρ, ?_⟩
  rintro y ⟨hyL, hyb⟩
  obtain ⟨σ, hσ, hyσ⟩ := L.mem_space_iff.mp hyL
  have hxσ : x ∈ convexHull ℝ (σ : Set E) := by
    by_contra hxσ
    exact hρsub hyb (mem_iUnion₂.mpr ⟨σ, ⟨hσ, hxσ⟩, hyσ⟩)
  have hτσ := face_subset_of_mem_openSimplex_of_mem_convexHull L hτ hσ hxτ hxσ
  have hσ3 := card_le_three_of_interior_eq_empty L hint hσ
  have heq : τ = σ := Finset.eq_of_subset_of_card_le hτσ (by omega)
  rw [heq]
  exact hyσ

private theorem inter_ball_eq_of_frontier_subset_plane {X : Set E} {a n q : E} {ρ : ℝ}
    (hXc : IsClosed X) (hXcl : closure (interior X) = X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : 0 < inner ℝ n (q - a)) (hqX : q ∉ X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  have hcont : Continuous fun x : E => inner ℝ n (x - a) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  set Hp := {x : E | 0 < inner ℝ n (x - a)} ∩ ball a ρ with hHp
  set Hm := {x : E | inner ℝ n (x - a) < 0} ∩ ball a ρ with hHm
  have hHpc : IsPreconnected Hp := by
    have h1 : {x : E | 0 < inner ℝ n (x - a)} = {x | inner ℝ n a < innerₗ E n x} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_pos]
    rw [hHp, h1]
    exact ((convex_halfSpace_gt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hHmc : IsPreconnected Hm := by
    have h1 : {x : E | inner ℝ n (x - a) < 0} = {x | innerₗ E n x < inner ℝ n a} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_neg]
    rw [hHm, h1]
    exact ((convex_halfSpace_lt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hdisj : ∀ H ⊆ ball a ρ, H ⊆ {x | inner ℝ n (x - a) ≠ 0} → Disjoint H (frontier X) :=
    fun H hHb hH0 => Set.disjoint_left.mpr fun x hxH hxF =>
      hH0 hxH (hfr ⟨hxF, hHb hxH⟩)
  have hHpX : Hp ⊆ Xᶜ := by
    rcases side_of_frontier hXc hHpc
      (hdisj Hp inter_subset_right fun x hx => hx.1.ne') with h | h
    · exact absurd (interior_subset (h ⟨hqn, hq⟩)) hqX
    · exact h
  have hHmX : Hm ⊆ interior X := by
    rcases side_of_frontier hXc hHmc
      (hdisj Hm inter_subset_right fun x hx => hx.1.ne) with h | h
    · exact h
    · exfalso
      have haint : a ∈ closure (interior X) := by rw [hXcl]; exact hXc.frontier_subset ha
      obtain ⟨y, hyb, hyint⟩ := _root_.mem_closure_iff.mp haint (ball a ρ) isOpen_ball
        (mem_ball_self (pos_of_mem_ball hq))
      have hy0 : inner ℝ n (y - a) = 0 := by
        rcases lt_trichotomy (inner ℝ n (y - a)) 0 with h' | h' | h'
        · exact absurd (interior_subset hyint) (h ⟨h', hyb⟩)
        · exact h'
        · exact absurd (interior_subset hyint) (hHpX ⟨h', hyb⟩)
      obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.mp (isOpen_interior.inter isOpen_ball) y
        ⟨hyint, hyb⟩
      have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
      set t := r / (2 * (‖n‖ + 1)) with ht
      have ht0 : 0 < t := div_pos hr (by positivity)
      have hmem : y - t • n ∈ ball y r := by
        rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg n]
      obtain ⟨hmint, hmb⟩ := hrsub hmem
      have hneg : inner ℝ n (y - t • n - a) < 0 := by
        have : y - t • n - a = (y - a) - t • n := by abel
        rw [this, inner_sub_right, hy0, real_inner_smul_right]
        nlinarith
      exact h ⟨hneg, hmb⟩ (interior_subset hmint)
  ext x
  constructor
  · rintro ⟨hxX, hxb⟩
    refine ⟨?_, hxb⟩
    change inner ℝ n (x - a) ≤ 0
    by_contra hpos
    push Not at hpos
    exact hHpX ⟨hpos, hxb⟩ hxX
  · rintro ⟨hle, hxb⟩
    change inner ℝ n (x - a) ≤ 0 at hle
    refine ⟨?_, hxb⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset (hHmX ⟨hlt, hxb⟩)
    · rw [← hXc.closure_eq]
      have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
      have hdx : 0 < ρ - dist x a := sub_pos.mpr (mem_ball.mp hxb)
      refine _root_.mem_closure_iff.mpr fun U hU hxU => ?_
      obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
      set t := min r (ρ - dist x a) / (2 * (‖n‖ + 1)) with ht
      have ht0 : 0 < t := div_pos (lt_min hr hdx) (by positivity)
      have hdist : dist (x - t • n) x < min r (ρ - dist x a) := by
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg n, lt_min hr hdx]
      have hmb : x - t • n ∈ ball a ρ := by
        rw [mem_ball]
        have := dist_triangle (x - t • n) x a
        have := min_le_right r (ρ - dist x a)
        linarith
      have hneg : inner ℝ n (x - t • n - a) < 0 := by
        have : x - t • n - a = (x - a) - t • n := by abel
        rw [this, inner_sub_right, heq, real_inner_smul_right]
        nlinarith
      exact ⟨x - t • n, hrU (lt_of_lt_of_le hdist (min_le_left _ _)),
        interior_subset (hHmX ⟨hneg, hmb⟩)⟩

private theorem inter_ball_eq_of_frontier_subset_plane_of_mem_interior {X : Set E} {a n q : E}
    {ρ : ℝ} (hXc : IsClosed X) (ha : a ∈ frontier X) (hn : n ≠ 0)
    (hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0}) (hq : q ∈ ball a ρ)
    (hqn : inner ℝ n (q - a) < 0) (hqX : q ∈ interior X) :
    X ∩ ball a ρ = {x | inner ℝ n (x - a) ≤ 0} ∩ ball a ρ := by
  have hρ : 0 < ρ := pos_of_mem_ball hq
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.mpr hn
  set Hp := {x : E | 0 < inner ℝ n (x - a)} ∩ ball a ρ with hHp
  set Hm := {x : E | inner ℝ n (x - a) < 0} ∩ ball a ρ with hHm
  have hHpc : IsPreconnected Hp := by
    have h1 : {x : E | 0 < inner ℝ n (x - a)} = {x | inner ℝ n a < innerₗ E n x} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_pos]
    rw [hHp, h1]
    exact ((convex_halfSpace_gt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hHmc : IsPreconnected Hm := by
    have h1 : {x : E | inner ℝ n (x - a) < 0} = {x | innerₗ E n x < inner ℝ n a} := by
      ext x
      simp only [mem_ofPred_eq, innerₗ_apply_apply, inner_sub_right, sub_neg]
    rw [hHm, h1]
    exact ((convex_halfSpace_lt (innerₗ E n).isLinear _).inter (convex_ball a ρ)).isPreconnected
  have hdisj : ∀ H ⊆ ball a ρ, H ⊆ {x | inner ℝ n (x - a) ≠ 0} → Disjoint H (frontier X) :=
    fun H hHb hH0 => Set.disjoint_left.mpr fun x hxH hxF =>
      hH0 hxH (hfr ⟨hxF, hHb hxH⟩)
  have hHmX : Hm ⊆ interior X := by
    rcases side_of_frontier hXc hHmc
      (hdisj Hm inter_subset_right fun x hx => hx.1.ne) with h | h
    · exact h
    · exact absurd (interior_subset hqX) (h ⟨hqn, hq⟩)
  have hplane : ∀ x ∈ ball a ρ, inner ℝ n (x - a) = 0 → x ∈ X := by
    intro x hxb heq
    rw [← hXc.closure_eq]
    have hdx : 0 < ρ - dist x a := sub_pos.mpr (mem_ball.mp hxb)
    refine _root_.mem_closure_iff.mpr fun U hU hxU => ?_
    obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hU x hxU
    set t := min r (ρ - dist x a) / (2 * (‖n‖ + 1)) with ht
    have ht0 : 0 < t := div_pos (lt_min hr hdx) (by positivity)
    have hdist : dist (x - t • n) x < min r (ρ - dist x a) := by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, ht, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith [norm_nonneg n, lt_min hr hdx]
    have hmb : x - t • n ∈ ball a ρ := by
      rw [mem_ball]
      have := dist_triangle (x - t • n) x a
      have := min_le_right r (ρ - dist x a)
      linarith
    have hneg : inner ℝ n (x - t • n - a) < 0 := by
      have : x - t • n - a = (x - a) - t • n := by abel
      rw [this, inner_sub_right, heq, real_inner_smul_right]
      nlinarith
    exact ⟨x - t • n, hrU (lt_of_lt_of_le hdist (min_le_left _ _)),
      interior_subset (hHmX ⟨hneg, hmb⟩)⟩
  have hHpX : Hp ⊆ Xᶜ := by
    rcases side_of_frontier hXc hHpc
      (hdisj Hp inter_subset_right fun x hx => hx.1.ne') with h | h
    · exfalso
      apply ha.2
      refine interior_maximal (fun x hxb => ?_) isOpen_ball (mem_ball_self hρ)
      rcases lt_trichotomy (inner ℝ n (x - a)) 0 with h' | h' | h'
      · exact interior_subset (hHmX ⟨h', hxb⟩)
      · exact hplane x hxb h'
      · exact interior_subset (h ⟨h', hxb⟩)
    · exact h
  ext x
  constructor
  · rintro ⟨hxX, hxb⟩
    refine ⟨?_, hxb⟩
    change inner ℝ n (x - a) ≤ 0
    by_contra hpos
    push Not at hpos
    exact hHpX ⟨hpos, hxb⟩ hxX
  · rintro ⟨hle, hxb⟩
    change inner ℝ n (x - a) ≤ 0 at hle
    refine ⟨?_, hxb⟩
    rcases hle.lt_or_eq with hlt | heq
    · exact interior_subset (hHmX ⟨hlt, hxb⟩)
    · exact hplane x hxb heq

private theorem exists_flat_of_mem_frontier_of_mem_segment {X : Set E} (hX : IsPLBall 3 X)
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces] (hL : L.space = frontier X)
    {nrm g : Finset E → E}
    (hnrm : ∀ τ ∈ L.faces, τ.card = 3 → nrm τ ≠ 0 ∧
      ∀ x ∈ convexHull ℝ (τ : Set E), inner ℝ (nrm τ) (x - g τ) = 0)
    {u v : E} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (haX : u + t • (v - u) ∈ frontier X)
    (hedge : ∀ σ ∈ L.faces, σ.card ≤ 2 →
      Disjoint (segment ℝ u v) (convexHull ℝ (σ : Set E)))
    (hu : ∀ τ ∈ L.faces, τ.card = 3 → inner ℝ (nrm τ) (u - g τ) ≠ 0)
    (hside : (∃ ε > 0, ∀ s, t < s → s < t + ε → u + s • (v - u) ∉ X) ∨
      (∃ ε > 0, ∀ s, t - ε < s → s < t → u + s • (v - u) ∈ interior X)) :
    ∃ ρ > 0, ∃ n : E, 0 < inner ℝ n (v - u) ∧
      X ∩ ball (u + t • (v - u)) ρ =
        {x | inner ℝ n (x - (u + t • (v - u))) ≤ 0} ∩ ball (u + t • (v - u)) ρ := by
  set a := u + t • (v - u) with hadef
  have hXc : IsClosed X := hX.isPolyhedron.isClosed
  have hint : interior L.space = ∅ := by rw [hL]; exact interior_frontier hXc
  have haseg : a ∈ segment ℝ u v := by
    rw [segment_eq_image']
    exact ⟨t, ⟨ht0.le, ht1.le⟩, rfl⟩
  obtain ⟨τ, hτ, hτ3, haτ, ρ, hρ, hsub⟩ :=
    exists_card_eq_three_inter_ball_subset L hint (hL ▸ haX) haseg hedge
  obtain ⟨hn0, hplane⟩ := hnrm τ hτ hτ3
  have hfr : frontier X ∩ ball a ρ ⊆ {x | inner ℝ (nrm τ) (x - a) = 0} := by
    rintro x ⟨hxF, hxb⟩
    have hx := hplane x (hsub ⟨hL ▸ hxF, hxb⟩)
    have ha := hplane a haτ
    change inner ℝ (nrm τ) (x - a) = 0
    have : x - a = (x - g τ) - (a - g τ) := by abel
    rw [this, inner_sub_right, hx, ha, sub_zero]
  have hc : inner ℝ (nrm τ) (v - u) ≠ 0 := by
    intro hc0
    apply hu τ hτ hτ3
    have ha := hplane a haτ
    have : a - g τ = (u - g τ) + t • (v - u) := by rw [hadef]; abel
    rw [this, inner_add_right, real_inner_smul_right, hc0, mul_zero, add_zero] at ha
    exact ha
  set n := if 0 < inner ℝ (nrm τ) (v - u) then nrm τ else -nrm τ with hndef
  have hnpos : 0 < inner ℝ n (v - u) := by
    rw [hndef]
    split_ifs with h
    · exact h
    · rw [inner_neg_left]
      push Not at h
      exact neg_pos.mpr (lt_of_le_of_ne h hc)
  have hn0' : n ≠ 0 := by
    rw [hndef]
    split_ifs
    · exact hn0
    · exact neg_ne_zero.mpr hn0
  have hfr' : frontier X ∩ ball a ρ ⊆ {x | inner ℝ n (x - a) = 0} := by
    intro x hx
    have h0 : inner ℝ (nrm τ) (x - a) = 0 := hfr hx
    change inner ℝ n (x - a) = 0
    rw [hndef]
    split_ifs
    · exact h0
    · rw [inner_neg_left, h0, neg_zero]
  have hvu : 0 < ‖v - u‖ := norm_pos_iff.mpr (by
    intro h0
    rw [h0, inner_zero_right] at hnpos
    exact lt_irrefl _ hnpos)
  set δ := ρ / (2 * (‖v - u‖ + 1)) with hδ
  have hδ0 : 0 < δ := div_pos hρ (by positivity)
  have hdist : ∀ s : ℝ, |s - t| ≤ δ → u + s • (v - u) ∈ ball a ρ := by
    intro s hs
    rw [mem_ball, dist_eq_norm, hadef]
    have : u + s • (v - u) - (u + t • (v - u)) = (s - t) • (v - u) := by rw [sub_smul]; abel
    rw [this, norm_smul, Real.norm_eq_abs]
    calc |s - t| * ‖v - u‖ ≤ δ * ‖v - u‖ := by gcongr
      _ < ρ := by
        rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
  have hinner : ∀ s : ℝ, inner ℝ n (u + s • (v - u) - a) = (s - t) * inner ℝ n (v - u) := by
    intro s
    have : u + s • (v - u) - a = (s - t) • (v - u) := by rw [hadef, sub_smul]; abel
    rw [this, real_inner_smul_right]
  refine ⟨ρ, hρ, n, hnpos, ?_⟩
  rcases hside with ⟨ε, hε, hside⟩ | ⟨ε, hε, hside⟩
  · set s := t + min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t < s := by rw [hs]; linarith
    have hs2 : s < t + ε := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    refine inter_ball_eq_of_frontier_subset_plane hXc (hX.closure_interior_of_finrank (by simp))
      haX hn0' hfr' (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, add_sub_cancel_left, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_pos (by linarith) hnpos
  · set s := t - min (ε / 2) δ with hs
    have hm : 0 < min (ε / 2) δ := lt_min (half_pos hε) hδ0
    have hs1 : t - ε < s := by rw [hs]; linarith [min_le_left (ε / 2) δ]
    have hs2 : s < t := by rw [hs]; linarith
    refine inter_ball_eq_of_frontier_subset_plane_of_mem_interior hXc haX hn0' hfr'
      (hdist s ?_) ?_ (hside s hs1 hs2)
    · rw [hs, sub_sub_cancel_left, abs_neg, abs_of_pos hm]
      exact min_le_right _ _
    · rw [hinner]
      exact mul_neg_of_neg_of_pos (by linarith) hnpos

private theorem exists_unit_normal_of_card_eq_three {s : Finset E} (hs : s.card = 3) :
    ∃ n g : E, ‖n‖ = 1 ∧ ∀ x ∈ convexHull ℝ (s : Set E), inner ℝ n (x - g) = 0 := by
  classical
  have hle : Module.finrank ℝ (vectorSpan ℝ (s : Set E)) ≤ 2 := by
    have := finrank_vectorSpan_image_finset_le ℝ (id : E → E) s (n := 2) hs
    rwa [Finset.image_id] at this
  have hsum := (vectorSpan ℝ (s : Set E)).finrank_add_finrank_orthogonal
  rw [finrank_euclideanSpace_fin] at hsum
  have hne : (vectorSpan ℝ (s : Set E))ᗮ ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hsum
    omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨g, hg⟩ : s.Nonempty := Finset.card_pos.mp (by omega)
  refine ⟨(‖v‖⁻¹ : ℝ) • v, g, norm_smul_inv_norm (𝕜 := ℝ) hv0, fun x hx => ?_⟩
  have hxg : x -ᵥ g ∈ vectorSpan ℝ (s : Set E) :=
    vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan (convexHull_subset_affineSpan _ hx)
      (mem_affineSpan ℝ (Finset.mem_coe.mpr hg))
  rw [vsub_eq_sub] at hxg
  rw [real_inner_smul_left, (Submodule.mem_orthogonal' _ v).mp hv _ hxg, mul_zero]

private theorem disjoint_convexHull_of_card_le_two {A : Set E} {σ : Finset E} (hne : σ.Nonempty)
    (hσ : σ.card ≤ 2) (h : ∀ e₁ ∈ σ, ∀ e₂ ∈ σ, Disjoint A (segment ℝ e₁ e₂)) :
    Disjoint A (convexHull ℝ (σ : Set E)) := by
  have hpos := hne.card_pos
  rcases (show σ.card = 1 ∨ σ.card = 2 by omega) with h1 | h2
  · obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp h1
    have := h e (Finset.mem_singleton_self e) e (Finset.mem_singleton_self e)
    rwa [segment_same, ← convexHull_singleton (𝕜 := ℝ), ← Finset.coe_singleton] at this
  · obtain ⟨e₁, e₂, -, rfl⟩ := Finset.card_eq_two.mp h2
    have := h e₁ (Finset.mem_insert_self _ _) e₂
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rwa [← convexHull_pair (𝕜 := ℝ), ← Finset.coe_pair] at this

private theorem choose_generic (F : Finset E) {O : Set E} (hO : IsOpen O) (hne : O.Nonempty)
    {H : Set (Set E)} (fin : H.Finite) (closed : ∀ B ∈ H, IsClosed B)
    (thin : ∀ B ∈ H, interior B = ∅) :
    ∃ x ∈ O, (∀ B ∈ H, x ∉ B) ∧
      ∀ s : Finset E, s ⊆ F → s.card ≤ 3 → x ∉ affineSpan ℝ (s : Set E) := by
  classical
  let targets : Set (Set E) := H ∪
    ((F.powerset.filter fun s : Finset E => s.card ≤ 3).image
      fun s : Finset E => (affineSpan ℝ (↑s : Set E) : Set E) : Set (Set E))
  have finite : targets.Finite := fin.union (Finset.finite_toSet _)
  obtain ⟨x,hx,havoid⟩ := exists_mem_forall_notMem_of_finite finite (by
    rintro B (hB | hB)
    · exact closed B hB
    · obtain ⟨s,_,rfl⟩ := Finset.mem_coe.mp hB |> Finset.mem_image.mp
      exact AffineSubspace.closed_of_finiteDimensional _) (by
    rintro B (hB | hB)
    · exact thin B hB
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_coe.mp hB |> Finset.mem_image.mp
      exact interior_affineSpan_eq_empty (Finset.mem_filter.mp hs).2) hO hne
  refine ⟨x,hx,fun B hB => havoid B (Or.inl hB),fun s hs hc => havoid _ (Or.inr ?_)⟩
  exact Finset.mem_coe.mpr (Finset.mem_image.mpr
    ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hs,hc⟩,rfl⟩)

/-- Both endpoints of one straight crossing have complete transverse planar
sections. The chord can be perturbed inside the prescribed physical ball. -/
theorem regular_short_crossing {P Q : Set E} (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q)
    (nested : P ⊆ interior Q) {p : E} (hp : p ∉ Q) {ε : ℝ}
    (hit : (ball p ε ∩ frontier P).Nonempty) :
    ∃ x ∈ frontier P, ∃ y ∈ frontier Q, x ≠ y ∧ IsPLBall 1 (segment ℝ x y) ∧
      segment ℝ x y ⊆ ball p ε ∩ Q ∧ openSegment ℝ x y ⊆ interior Q \ P ∧
      diam (segment ℝ x y) < ε ∧ FlatEnd P x (y-x) ∧ FlatEnd Q y (y-x) := by
  classical
  obtain ⟨x₀,hball₀,hfront₀⟩ := hit
  have hcl : x₀ ∈ closure (interior P) := by
    rw [hP.closure_interior_of_finrank (by simp)]
    exact hP.isPolyhedron.isClosed.frontier_subset hfront₀
  have O₀ : (ball p ε ∩ interior P).Nonempty :=
    _root_.mem_closure_iff.mp hcl _ isOpen_ball hball₀
  obtain ⟨A,finA,eqA⟩ := hP.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  obtain ⟨B,finB,eqB⟩ := hQ.isPLSphere_frontier.isPolyhedron.exists_simplicialComplex
  have : Finite A.faces := finA.to_subtype
  have : Finite B.faces := finB.to_subtype
  have normal : ∀ τ : Finset E, ∃ n g : E, τ.card = 3 → n ≠ 0 ∧
      ∀ z ∈ convexHull ℝ (τ : Set E), inner ℝ n (z-g) = 0 := by
    intro τ
    by_cases h : τ.card = 3
    · obtain ⟨n,g,hn,hng⟩ := exists_unit_normal_of_card_eq_three h
      refine ⟨n,g,fun _ => ⟨fun h0 => ?_,hng⟩⟩
      rw [h0,norm_zero] at hn
      exact zero_ne_one hn
    · exact ⟨0,0,fun h' => (h h').elim⟩
  choose nrm g normals using normal
  let F : Finset E := finA.toFinset.biUnion id ∪ finB.toFinset.biUnion id
  let tris : Set (Finset E) := {τ | (τ ∈ A.faces ∨ τ ∈ B.faces) ∧ τ.card = 3}
  have tf : tris.Finite := (finA.union finB).subset (fun _ h => h.1)
  let H := (fun τ : Finset E => {z : E | inner ℝ (nrm τ) z = inner ℝ (nrm τ) (g τ)}) '' tris
  have hc : ∀ C ∈ H, IsClosed C := by
    rintro _ ⟨τ,_,rfl⟩
    exact isClosed_eq (continuous_const.inner continuous_id) continuous_const
  have ht : ∀ C ∈ H, interior C = ∅ := by
    rintro _ ⟨τ,hτ,rfl⟩
    exact interior_setOf_inner_eq_eq_empty (normals τ hτ.2).1 _
  obtain ⟨u,hu,uH,uF⟩ := choose_generic F (isOpen_ball.inter isOpen_interior) O₀ (tf.image _) hc ht
  have hvOpen : IsOpen ((ball p ε ∩ ball u ε) ∩ Qᶜ) :=
    (isOpen_ball.inter isOpen_ball).inter hQ.isPolyhedron.isClosed.isOpen_compl
  have hvExists : ((ball p ε ∩ ball u ε) ∩ Qᶜ).Nonempty :=
    ⟨p,⟨mem_ball_self (pos_of_mem_ball hu.1),by simpa only [mem_ball,dist_comm p u] using hu.1⟩,hp⟩
  obtain ⟨v,hv,_,vF⟩ := choose_generic (insert u F) hvOpen hvExists (tf.image _) hc ht
  have edges : ∀ e₁ ∈ F, ∀ e₂ ∈ F, Disjoint (segment ℝ u v) (segment ℝ e₁ e₂) := by
    intro e₁ he₁ e₂ he₂
    apply disjoint_segment_of_notMem_affineSpan
    · have hh := uF {e₁,e₂} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact he₁
        · rwa [Finset.mem_singleton.mp hz]) (Finset.card_le_two.trans (by norm_num))
      simpa using hh
    · have hh := vF {u,e₁,e₂} (by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_self _ _
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact Finset.mem_insert_of_mem he₁
        · rw [Finset.mem_singleton.mp hz]
          exact Finset.mem_insert_of_mem he₂) Finset.card_le_three
      simpa using hh
  have edgeA (σ) (hσ : σ ∈ A.faces) (hcσ : σ.card ≤ 2) :
      Disjoint (segment ℝ u v) (convexHull ℝ (σ : Set E)) := by
    have sub : σ ⊆ F := (Finset.subset_biUnion_of_mem id (finA.mem_toFinset.mpr hσ)).trans Finset.subset_union_left
    exact disjoint_convexHull_of_card_le_two (A.nonempty_of_mem_faces hσ) hcσ
      (fun e he f hf => edges e (sub he) f (sub hf))
  have edgeB (σ) (hσ : σ ∈ B.faces) (hcσ : σ.card ≤ 2) :
      Disjoint (segment ℝ u v) (convexHull ℝ (σ : Set E)) := by
    have sub : σ ⊆ F := (Finset.subset_biUnion_of_mem id (finB.mem_toFinset.mpr hσ)).trans Finset.subset_union_right
    exact disjoint_convexHull_of_card_le_two (B.nonempty_of_mem_faces hσ) hcσ
      (fun e he f hf => edges e (sub he) f (sub hf))
  have off (τ) (hτ : τ ∈ tris) : inner ℝ (nrm τ) (u-g τ) ≠ 0 := by
    intro h
    apply uH _ ⟨τ,hτ,rfl⟩
    exact sub_eq_zero.mp ((inner_sub_right ..).symm.trans h)
  obtain ⟨c,d,cut⟩ := cut_on_line hP.isPolyhedron.isClosed hQ.isPolyhedron.isClosed nested hu.2 hv.2
  let L : ℝ →ᵃ[ℝ] E := AffineMap.lineMap u v
  have param (t : ℝ) : L t = u + t • (v-u) := by
    change AffineMap.lineMap u v t = _
    rw [AffineMap.lineMap_apply_module',add_comm]
  have frontP : u + c • (v-u) ∈ frontier P := (param c) ▸ cut.old_front
  have frontQ : u + d • (v-u) ∈ frontier Q := (param d) ▸ cut.new_front
  obtain ⟨r,hr,n,hn,hface⟩ := exists_flat_of_mem_frontier_of_mem_segment hP A eqA
    (nrm := nrm) (g := g) (fun τ _ h => normals τ h) cut.positive (cut.ordered.trans cut.below_one)
    frontP edgeA (fun τ h hc => off τ ⟨Or.inl h,hc⟩)
    (Or.inl ⟨1-c,by linarith [cut.ordered,cut.below_one],fun t ht ht' =>
      (param t) ▸ cut.after_old _ ht (by linarith)⟩)
  obtain ⟨r',hr',n',hn',hface'⟩ := exists_flat_of_mem_frontier_of_mem_segment hQ B eqB
    (nrm := nrm) (g := g) (fun τ _ h => normals τ h) (cut.positive.trans cut.ordered) cut.below_one
    frontQ edgeB (fun τ h hc => off τ ⟨Or.inr h,hc⟩)
    (Or.inr ⟨d-c,sub_pos.mpr cut.ordered,fun t ht ht' =>
      (param t) ▸ cut.before_new _ (by linarith) ht'⟩)
  have dir : L d - L c = (d-c) • (v-u) := by rw [param,param,sub_smul]; abel
  have pos {n₀ : E} (hh : 0 < inner ℝ n₀ (v-u)) : 0 < inner ℝ n₀ (L d - L c) := by
    rw [dir,real_inner_smul_right]
    exact mul_pos (sub_pos.mpr cut.ordered) hh
  obtain ⟨neq,arc,full,mid,small⟩ := cut_geometry cut hP.isPolyhedron.isClosed hQ.isPolyhedron.isClosed nested
  have whole := (convex_ball p ε).segment_subset hu.1 hv.1.1
  refine ⟨L c,cut.old_front,L d,cut.new_front,neq,arc,fun z hz => ⟨whole (full hz).1,(full hz).2⟩,
    mid,small.trans_lt ?_,flatEnd_of_half hr (pos hn) ?_,flatEnd_of_half hr' (pos hn') ?_⟩
  · exact (dist_comm u v).trans_lt (mem_ball.mp hv.1.2)
  · rwa [param c]
  · rwa [param d]

/-- The two full flat sections occur at the endpoints of the very same
short physical chord on the original paid inside history. -/
theorem actual_regular_short_crossing {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1))) :
    ∃ D : ℕ → Set E, (∀ i, IsPLBall 3 (D i)) ∧
      (∀ i, frontier (D i) = terminal s i) ∧ (∀ i, D i ⊆ euclideanInside) ∧
      (∀ i j, i < j → D i ⊆ interior (D j)) ∧
      ∀ p ∈ fixedWordBoundary, ∀ k l, k < l → ∀ ε : ℝ, b k ≤ ε →
        ∃ x ∈ terminal s k, ∃ y ∈ terminal s l, x ≠ y ∧ IsPLBall 1 (segment ℝ x y) ∧
          segment ℝ x y ⊆ ball p ε ∩ D l ∧ openSegment ℝ x y ⊆ interior (D l) \ D k ∧
          diam (segment ℝ x y) < ε ∧ FlatEnd (D k) x (y-x) ∧ FlatEnd (D l) y (y-x) := by
  obtain ⟨D,hD,hfr,inside,nested,hits⟩ := actual_short_crossing ha s
  refine ⟨D,hD,hfr,inside,nested,?_⟩
  intro p hp k l hkl ε hε
  obtain ⟨z,hz,w,_,_,_,seg,_,_⟩ := hits p hp k l hkl ε hε
  have outside : fixedWordBoundary ⊆ euclideanInsideᶜ := by
    rw [fixedWordBoundary_eq_embedding_range,boundaryEmbedding_range,←euclideanOutside_union_boundary]
    exact subset_union_right
  have meet : (ball p ε ∩ frontier (D k)).Nonempty :=
    ⟨z,(seg (left_mem_segment ℝ z w)).1,(hfr k).symm.subset hz⟩
  obtain ⟨x,hx,y,hy,rest⟩ := regular_short_crossing (hD k) (hD l) (nested k l hkl)
    (fun h => outside hp (inside l h)) meet
  exact ⟨x,(hfr k).subset hx,y,(hfr l).subset hy,rest⟩

end RauzyN4.BingShortPhysicalCrossing
