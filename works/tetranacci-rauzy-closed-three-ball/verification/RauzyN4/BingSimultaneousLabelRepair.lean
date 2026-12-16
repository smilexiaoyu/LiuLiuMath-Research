import RauzyN4.BingProgressGeometryBundle

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSimultaneousLabelRepair
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPrescribedOpenHit BingAttachedAccessDomain BingDisjointAttachedBatch
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- A PL map with a prescribed action on each of finitely many mutually
disjoint supports. Outside all the supports the resulting map fixes points. -/
theorem assemble_disjoint {ι : Type} [DecidableEq ι] (S : Finset ι)
    (U : ι → Set E) (H : ι → E ≃ₜ E)
    (pl : ∀ i, IsPLHomeomorphOn (H i) univ univ)
    (fixed : ∀ i, EqOn (H i) id (U i)ᶜ)
    (sep : Pairwise (fun i j => Disjoint (U i) (U j))) :
    ∃ J : E ≃ₜ E, IsPLHomeomorphOn J univ univ ∧
      (∀ i ∈ S, EqOn J (H i) (U i)) ∧
      ∀ x, (∀ i ∈ S, x ∉ U i) → J x = x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Homeomorph.refl E,identity_PL,by simp,fun _ _ => rfl⟩
  | @insert i S hi ih =>
    obtain ⟨F,hF,onS,offS⟩ := ih
    refine ⟨F.trans (H i),hF.trans (pl i),?_,?_⟩
    · intro j hj x hx
      change H i (F x) = H j x
      obtain eqji | hj := Finset.mem_insert.mp hj
      · subst j
        rw [offS x (fun j hj => disjoint_left.mp (sep (fun h : i = j => hi (h.symm ▸ hj))) hx)]
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        have eq := onS j hj hx
        have hx' : H j x ∈ U j := stays (H j) (fixed j) hx
        rw [eq]
        exact fixed i (disjoint_left.mp (sep hji) hx')
    · intro x outside
      change H i (F x) = x
      rw [offS x (fun j hj => outside j (Finset.mem_insert_of_mem hj))]
      exact fixed i (outside i (Finset.mem_insert_self _ _))

/-- An exterior point in an actual connected open source domain chooses one
sphere foot before the requested inverse accuracy. Every later move takes
place in its own exterior component and fixes its complement pointwise. -/
theorem sphere_foot_before_tolerance {C : Set E} (ho : IsOpen C)
    (hc : IsPreconnected C) (touch : (C ∩ closedBall (0:E) 1).Nonempty)
    {x : E} (hx : x ∈ C \ closedBall (0:E) 1) :
    ∃ p : S2, p.val ∈ C ∧ ∀ η > 0, ∃ H : E ≃ₜ E,
      IsPLHomeomorphOn H univ univ ∧
      EqOn H id (connectedComponentIn (C \ closedBall (0:E) 1) x)ᶜ ∧
      dist (H x) p.val < η := by
  let V := connectedComponentIn (C \ closedBall (0:E) 1) x
  obtain ⟨p,hp,hpC,v,_,ray⟩ := component_access_ray isClosed_closedBall ho hc touch hx
  have hpSphere : p ∈ sphere (0:E) 1 := by
    simpa only [frontier_closedBall (0:E) (by norm_num : (1:ℝ) ≠ 0)] using hp
  refine ⟨⟨p,hpSphere⟩,hpC,?_⟩
  intro η hη
  have line : Continuous (fun t : ℝ => p+t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have atZero : (0:ℝ) ∈ (fun t : ℝ => p+t • v) ⁻¹' ball p η := by
    simpa only [mem_preimage,zero_smul,add_zero] using mem_ball_self hη
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage line).mem_nhds atZero)
  let τ := min (r/2) 1
  have hτ : 0 < τ := lt_min (half_pos hr) one_pos
  have hn : dist (p+τ • v) p < η := near (mem_ball_zero_iff.mpr (by
    simpa only [Real.norm_eq_abs,abs_of_pos hτ] using
      (show τ < r from (min_le_left ..).trans_lt (half_lt_self hr))))
  obtain ⟨H,hH,hfix,hm⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl
    (show IsOpen V from (ho.sdiff isClosed_closedBall).connectedComponentIn)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hx)
    (ray τ ⟨hτ,min_le_right ..⟩)
  exact ⟨H,hH,hfix,hm.symm ▸ hn⟩

private theorem common_radius {ι : Type} [Fintype ι] (f : ι → ℝ)
    (pos : ∀ i, 0 < f i) : ∃ r > 0, ∀ i, r ≤ f i := by
  classical
  have bound (S : Finset ι) : ∃ r > 0, ∀ i ∈ S, r ≤ f i := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,one_pos,by simp⟩
    | @insert i S _ ih =>
      obtain ⟨r,hr,le⟩ := ih
      refine ⟨min (f i) r,lt_min (pos i) hr,?_⟩
      intro j hj
      obtain rfl | hj := Finset.mem_insert.mp hj
      · exact min_le_left .. 
      · exact (min_le_right ..).trans (le j hj)
  obtain ⟨r,hr,le⟩ := bound Finset.univ
  exact ⟨r,hr,fun i => le i (Finset.mem_univ i)⟩

/-- A single positive radius for the whole finite set. Its balls are
disjoint, avoid the chosen closed set, and have small diameter in the
physical and old inverse coordinates. This radius is chosen before any
particular output of the physical visitation theorem. -/
theorem disjoint_shelters {a : E} (s : Stage {a} univ) (Q : Finset E)
    (Z : Set E) (hZ : IsClosed Z) (avoid : Disjoint (Q : Set E) Z)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ε : ↥Q → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ r > 0, Pairwise (fun i j : ↥Q => Disjoint (ball i.val r) (ball j.val r)) ∧
      (∀ i : ↥Q, Disjoint (ball i.val r) Z) ∧
      (∀ i : ↥Q, ball i.val r ⊆ ball i.val (ε i)) ∧
      (∀ (i : ↥Q) x, x ∈ ball i.val r → ∀ y ∈ ball i.val r, dist x y < α/4) ∧
      (∀ (i : ↥Q) x, x ∈ ball i.val r → ∀ y ∈ ball i.val r,
        dist (s.chart.symm x) (s.chart.symm y) < β/4) := by
  classical
  let gap (v : ↥Q × ↥Q) : ℝ := if v.1 = v.2 then 1 else dist v.1.val v.2.val / 2
  have hgap (v : ↥Q × ↥Q) : 0 < gap v := by
    dsimp only [gap]
    split_ifs with hv
    · exact one_pos
    · exact half_pos (dist_pos.mpr (fun h => hv (Subtype.ext h)))
  obtain ⟨d,hd,sep⟩ := common_radius gap hgap
  let O (i : ↥Q) := ((ball i.val (ε i) ∩ ball i.val (α/8)) ∩
    (s.chart.symm ⁻¹' ball (s.chart.symm i.val) (β/8))) ∩ Zᶜ
  have openO (i : ↥Q) : IsOpen (O i) := (((isOpen_ball.inter isOpen_ball).inter
    (isOpen_ball.preimage s.chart.symm.continuous)).inter hZ.isOpen_compl)
  have incl (i : ↥Q) : i.val ∈ O i :=
    ⟨⟨⟨mem_ball_self (hε i),mem_ball_self (by positivity)⟩,
      show s.chart.symm i.val ∈ ball (s.chart.symm i.val) (β/8) from
        mem_ball_self (by positivity)⟩,disjoint_left.mp avoid i.property⟩
  choose ρ hρ shelter using fun i : ↥Q => Metric.mem_nhds_iff.mp ((openO i).mem_nhds (incl i))
  obtain ⟨b,hb,ble⟩ := common_radius ρ hρ
  let r := min b d
  have sub (i : ↥Q) : ball i.val r ⊆ O i :=
    (ball_subset_ball ((min_le_left ..).trans (ble i))).trans (shelter i)
  refine ⟨r,lt_min hb hd,?_,fun i => disjoint_left.mpr (fun _ hx => (sub i hx).2),
    fun i _ hx => (sub i hx).1.1.1,?_,?_⟩
  · intro i j hij
    have hh := sep (i,j)
    simp only [gap,if_neg hij] at hh
    apply ball_disjoint_ball
    have hrd : r ≤ d := min_le_right .. 
    linarith
  · intro i x hx y hy
    exact (dist_triangle_right x y i.val).trans_lt (by
      linarith [mem_ball.mp (sub i hx).1.1.2,mem_ball.mp (sub i hy).1.1.2])
  · intro i x hx y hy
    have a₁ : dist (s.chart.symm x) (s.chart.symm i.val) < β/8 := (sub i hx).1.2
    have a₂ : dist (s.chart.symm y) (s.chart.symm i.val) < β/8 := (sub i hy).1.2
    exact (dist_triangle_right (s.chart.symm x) (s.chart.symm y) (s.chart.symm i.val)).trans_lt (by
      linarith only [a₁,a₂])

/-- The actual chart after an exterior source PL correction, including the
unchanged parametrization of the whole solid and both inverse equalities. -/
structure SourceCorrection {a : E} (t u : Stage {a} univ) (J : E ≃ₜ E)
    (Z : Set E) : Prop where
  pl : IsPLHomeomorphOn J univ univ
  fixBall : EqOn J id (closedBall (0:E) 1)
  carrier : u.carrier = t.carrier
  chart : u.chart = J.symm.trans t.chart
  solidChart : EqOn u.chart t.chart (closedBall (0:E) 1)
  solidInverse : EqOn u.chart.symm t.chart.symm t.carrier
  protectedInverse : EqOn u.chart.symm t.chart.symm Z

/-- A real intermediate stage whose carrier intersects every prescribed
physical room can serve all rooms at once. The labels are chosen before
the inverse tolerances. Each moved source point remains in a single
exterior component. The component diameters pay the bill only once. -/
theorem repair_in_touched_rooms {a : E} (t : Stage {a} univ) (Q : Finset E)
    (boundary : (Q : Set E) ⊆ range e) (W : ↥Q → Set E) (Z : Set E)
    (ho : ∀ i, IsOpen (W i)) (hc : ∀ i, IsPreconnected (W i))
    (self : ∀ i, i.val ∈ W i) (touch : ∀ i, (W i ∩ t.carrier).Nonempty)
    (sep : Pairwise (fun i j => Disjoint (W i) (W j)))
    (safe : ∀ i, Disjoint (W i) Z)
    {f g : ℝ} (hf : 0 < f) (hg : 0 < g)
    (wd : ∀ i x, x ∈ W i → ∀ y ∈ W i, dist x y < f)
    (sd : ∀ i x, x ∈ W i → ∀ y ∈ W i, dist (t.chart.symm x) (t.chart.symm y) < g) :
    ∃ p : ↥Q → S2, Function.Injective p ∧ (∀ i, t.chart (p i).val ∈ W i) ∧
      ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) → ∃ (u : Stage {a} univ) (J : E ≃ₜ E),
        SourceCorrection t u J Z ∧
        (∀ x, J x = x ∨ ∃ i : ↥Q,
          let V := connectedComponentIn ((t.chart ⁻¹' W i) \ closedBall (0:E) 1)
            (t.chart.symm i.val)
          x ∈ V ∧ J x ∈ V) ∧
        (∀ x, dist (u.chart x) (t.chart x) < f) ∧
        (∀ y, dist (u.chart.symm y) (t.chart.symm y) < g) ∧
        ∀ i, dist (u.chart.symm i.val) (p i).val < η i := by
  classical
  let C (i : ↥Q) := t.chart ⁻¹' W i
  let V (i : ↥Q) := connectedComponentIn (C i \ closedBall (0:E) 1) (t.chart.symm i.val)
  have outside (i : ↥Q) : i.val ∉ t.carrier := fun h =>
    actualComplementPair.left_subset_compl (t.inside h) (boundaryEmbedding_range.subset (boundary i.property))
  have cmem (i : ↥Q) : t.chart.symm i.val ∈ C i \ closedBall (0:E) 1 := by
    refine ⟨?_,?_⟩
    · change t.chart (t.chart.symm i.val) ∈ W i
      simpa only [t.chart.apply_symm_apply] using self i
    · intro hx
      exact outside i ((chart_solid t).subset ⟨_,hx,t.chart.apply_symm_apply i.val⟩)
  have meet (i : ↥Q) : (C i ∩ closedBall (0:E) 1).Nonempty := by
    obtain ⟨y,hyw,hyt⟩ := touch i
    obtain ⟨x,hx,rfl⟩ := (chart_solid t).symm.subset hyt
    exact ⟨x,hyw,hx⟩
  have subV (i : ↥Q) : V i ⊆ C i \ closedBall (0:E) 1 := connectedComponentIn_subset _ _
  have disC : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun _ _ h => (sep h).preimage t.chart
  have disV : Pairwise (fun i j => Disjoint (V i) (V j)) := fun i j h =>
    (disC h).mono ((subV i).trans sdiff_subset) ((subV j).trans sdiff_subset)
  choose p hp move using fun i : ↥Q => sphere_foot_before_tolerance
    ((ho i).preimage t.chart.continuous) (t.chart.isPreconnected_preimage.mpr (hc i))
    (meet i) (cmem i)
  have pinj : Function.Injective p := by
    intro i j eq
    by_contra hij
    exact disjoint_left.mp (disC hij) (hp i) (eq.symm ▸ hp j)
  refine ⟨p,pinj,hp,?_⟩
  intro η hη
  choose H hH fix near using fun i : ↥Q => move i (η i) (hη i)
  obtain ⟨J,hJ,onV,offV⟩ := assemble_disjoint Finset.univ V H hH fix disV
  have applyV (i : ↥Q) : EqOn J (H i) (V i) := onV i (Finset.mem_univ _)
  have conf (x : E) : J x = x ∨ ∃ i : ↥Q, x ∈ V i ∧ J x ∈ V i := by
    by_cases h : ∃ i, x ∈ V i
    · obtain ⟨i,hi⟩ := h
      exact Or.inr ⟨i,hi,(applyV i hi).symm ▸ stays (H i) (fix i) hi⟩
    · exact Or.inl (offV x (fun i _ hi => h ⟨i,hi⟩))
  have jBall : EqOn J id (closedBall (0:E) 1) := fun x hx =>
    offV x (fun i _ hi => (subV i hi).2 hx)
  have same : EqOn (J.symm.trans t.chart) t.chart (closedBall (0:E) 1) := by
    intro x hx
    change t.chart (J.symm x) = t.chart x
    exact congrArg t.chart (J.symm_apply_eq.mpr (jBall hx).symm)
  let u : Stage {a} univ := { t with
    chart := J.symm.trans t.chart
    boundary := (same.mono sphere_subset_closedBall).image_eq.trans t.boundary }
  have held (y : E) (hy : y ∈ Z) : u.chart.symm y = t.chart.symm y := by
    apply offV
    intro i _ hi
    have hW : t.chart (t.chart.symm y) ∈ W i := (subV i hi).1
    exact disjoint_left.mp (safe i) (t.chart.apply_symm_apply y ▸ hW) hy
  have invSolid : EqOn u.chart.symm t.chart.symm t.carrier := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (chart_solid t).symm.subset hy
    change J (t.chart.symm (t.chart x)) = t.chart.symm (t.chart x)
    simpa only [t.chart.symm_apply_apply,id_eq] using jBall hx
  refine ⟨u,J,⟨hJ,jBall,rfl,rfl,same,invSolid,held⟩,conf,?_,?_,?_⟩
  · intro x
    change dist (t.chart (J.symm x)) (t.chart x) < f
    obtain eq | ⟨i,hold,hnew⟩ := conf (J.symm x)
    · rw [J.apply_symm_apply] at eq
      rw [← eq,dist_self]
      exact hf
    · rw [J.apply_symm_apply] at hnew
      exact wd i _ (subV i hold).1 _ (subV i hnew).1
  · intro y
    change dist (J (t.chart.symm y)) (t.chart.symm y) < g
    obtain eq | ⟨i,hold,hnew⟩ := conf (t.chart.symm y)
    · rw [eq,dist_self]
      exact hg
    · have hi := sd i _ (subV i hnew).1 _ (subV i hold).1
      simpa only [t.chart.symm_apply_apply] using hi
  · intro i
    change dist (J (t.chart.symm i.val)) (p i).val < η i
    rw [applyV i (mem_connectedComponentIn (cmem i))]
    exact near i

/-- A monotone, two-sided-paid physical visit at every accuracy suffices.
The auxiliary predicate records any further facts carried by the physical
producer. One intermediate stage and its injective sphere labels are
chosen before all inverse tolerances. The final correction preserves
the inverse coordinates of a prescribed closed physical set. -/
theorem finite_common_labels_of_protected_physical_visits {a : E}
    (s : Stage {a} univ) (Q : Finset E) (boundary : (Q : Set E) ⊆ range e)
    (Z : Set E) (hZ : IsClosed Z) (avoid : Disjoint (Q : Set E) Z)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ε : ↥Q → ℝ) (hε : ∀ i, 0 < ε i) (A : Stage {a} univ → Prop)
    (visits : ∀ ζ > 0, ∃ t : Stage {a} univ, A t ∧ s.carrier ⊆ t.carrier ∧
      (∀ x, dist (t.chart x) (s.chart x) < α/4) ∧
      (∀ y, dist (t.chart.symm y) (s.chart.symm y) < β/4) ∧
      ∀ q ∈ Q, infDist q t.carrier < ζ) :
    ∃ (t : Stage {a} univ) (p : ↥Q → S2), A t ∧ s.carrier ⊆ t.carrier ∧
      Function.Injective p ∧ (∀ i, dist i.val (t.chart (p i).val) < ε i) ∧
      ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) → ∃ (u : Stage {a} univ) (J : E ≃ₜ E),
        SourceCorrection t u J Z ∧
        (∀ x, dist (u.chart x) (s.chart x) < α) ∧
        (∀ y, dist (u.chart.symm y) (s.chart.symm y) < β) ∧
        ∀ i, dist i.val (u.chart (p i).val) < ε i ∧ dist (u.chart.symm i.val) (p i).val < η i := by
  classical
  obtain ⟨r,hr,sep,safe,small,phys,orig⟩ := disjoint_shelters s Q Z hZ avoid hα hβ ε hε
  obtain ⟨t,hA,inc,fw,iv,served⟩ := visits r hr
  let W (i : ↥Q) := ball i.val r
  have touch (i : ↥Q) : (W i ∩ t.carrier).Nonempty := by
    have nonempty : t.carrier.Nonempty := ⟨a,interior_subset (t.core (mem_singleton a))⟩
    obtain ⟨y,hy,hd⟩ := (infDist_lt_iff nonempty).mp (served i.val i.property)
    exact ⟨y,mem_ball.mpr ((dist_comm y i.val).trans_lt hd),hy⟩
  have diam (i : ↥Q) (x : E) (hx : x ∈ W i) (y : E) (hy : y ∈ W i) :
      dist (t.chart.symm x) (t.chart.symm y) < 3*β/4 := by
    have right := iv y
    rw [dist_comm] at right
    linarith only [iv x,right,orig i x hx y hy,
      dist_triangle (t.chart.symm x) (s.chart.symm x) (t.chart.symm y),
      dist_triangle (s.chart.symm x) (s.chart.symm y) (t.chart.symm y)]
  obtain ⟨p,pinj,pW,update⟩ := repair_in_touched_rooms t Q boundary W Z
    (fun _ => isOpen_ball) (fun i => (convex_ball i.val r).isPreconnected)
    (fun _ => mem_ball_self hr) touch sep safe
    (show 0 < α/4 by positivity) (show 0 < 3*β/4 by positivity) phys diam
  have hit (i : ↥Q) : dist i.val (t.chart (p i).val) < ε i :=
    (dist_comm ..).trans_lt (mem_ball.mp (small i (pW i)))
  refine ⟨t,p,hA,inc,pinj,hit,?_⟩
  intro η hη
  obtain ⟨u,J,corr,_,uf,ui,acc⟩ := update η hη
  refine ⟨u,J,corr,?_,?_,?_⟩
  · intro x
    exact (dist_triangle _ (t.chart x) _).trans_lt (by linarith [uf x,fw x])
  · intro y
    exact (dist_triangle _ (t.chart.symm y) _).trans_lt (by linarith [ui y,iv y])
  · intro i
    exact ⟨(corr.solidChart (sphere_subset_closedBall (p i).property)).symm ▸ hit i,acc i⟩

/-- The callback form without a protected physical set. -/
theorem finite_common_labels_of_physical_visits {a : E} (s : Stage {a} univ)
    (Q : Finset E) (boundary : (Q : Set E) ⊆ range e)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (ε : ↥Q → ℝ) (hε : ∀ i, 0 < ε i) (A : Stage {a} univ → Prop)
    (visits : ∀ ζ > 0, ∃ t : Stage {a} univ, A t ∧ s.carrier ⊆ t.carrier ∧
      (∀ x, dist (t.chart x) (s.chart x) < α/4) ∧
      (∀ y, dist (t.chart.symm y) (s.chart.symm y) < β/4) ∧
      ∀ q ∈ Q, infDist q t.carrier < ζ) :
    ∃ (t : Stage {a} univ) (p : ↥Q → S2), A t ∧ s.carrier ⊆ t.carrier ∧
      Function.Injective p ∧ (∀ i, dist i.val (t.chart (p i).val) < ε i) ∧
      ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) → ∃ (u : Stage {a} univ) (J : E ≃ₜ E),
        SourceCorrection t u J ∅ ∧
        (∀ x, dist (u.chart x) (s.chart x) < α) ∧
        (∀ y, dist (u.chart.symm y) (s.chart.symm y) < β) ∧
        ∀ i, dist i.val (u.chart (p i).val) < ε i ∧ dist (u.chart.symm i.val) (p i).val < η i :=
  finite_common_labels_of_protected_physical_visits s Q boundary ∅ isClosed_empty
    (disjoint_empty _) hα hβ ε hε A visits

/-- The positive access scale is chosen before the finite set and its
errors. All elements get simultaneous, injectively assigned sphere
labels, one output stage and a global budget independent of cardinality.
The paid intermediate stage and the PL correction on it are retained. -/
theorem uniform_finite_paired_accuracy {a : E} (s : Stage {a} univ)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ (Q : Finset E), (Q : Set E) ⊆ range e →
      (∀ q ∈ Q, infDist q s.carrier < δ) →
      ∀ (Z : Set E), IsClosed Z → Disjoint (Q : Set E) Z →
      ∀ (ε : ↥Q → ℝ), (∀ i, 0 < ε i) →
      ∃ (W : Set E) (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t (α/4) (β/4))
        (p : ↥Q → S2), s.carrier ⊆ t.carrier ∧ Function.Injective p ∧
        (∀ i, dist i.val (t.chart (p i).val) < ε i) ∧
        ∀ (η : ↥Q → ℝ), (∀ i, 0 < η i) → ∃ (u : Stage {a} univ) (J : E ≃ₜ E),
          SourceCorrection t u J Z ∧ s.carrier ⊆ u.carrier ∧
          (∀ x, dist (u.chart x) (s.chart x) < α) ∧
          (∀ y, dist (u.chart.symm y) (s.chart.symm y) < β) ∧
          ∀ i, dist i.val (u.chart (p i).val) < ε i ∧ dist (u.chart.symm i.val) (p i).val < η i := by
  obtain ⟨δ,hδ,visit⟩ := BingFiniteBoundaryAccessBatch.uniform_finite_boundary_accuracy s hΩ heΩ
    (show 0 < α/4 by positivity) (show 0 < β/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro Q boundary near Z hZ avoid ε hε
  let A (t : Stage {a} univ) := ∃ W : Set E, Nonempty (ActualPaidBlock Ω W s t (α/4) (β/4))
  have visits (ζ : ℝ) (hζ : 0 < ζ) := visit Q boundary near ζ hζ
  obtain ⟨t,p,⟨W,⟨b⟩⟩,inc,pi,hit,repair⟩ :=
    finite_common_labels_of_protected_physical_visits s Q boundary Z hZ avoid hα hβ ε hε A
      (fun ζ hζ => by
        obtain ⟨W,t,b,inc,hit⟩ := visits ζ hζ
        exact ⟨t,⟨W,⟨b⟩⟩,inc,b.forward,b.inverse,hit⟩)
  refine ⟨W,t,b,p,inc,pi,hit,?_⟩
  intro η hη
  obtain ⟨u,J,corr,fw,iv,served⟩ := repair η hη
  exact ⟨u,J,corr,corr.carrier.symm ▸ inc,fw,iv,served⟩

/-- Direct same-stage form. The two errors for each target use the very
same sphere label, and the entire finite set uses one new actual stage. -/
theorem uniform_finite_same_stage_labels {a : E} (s : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ (Q : Finset E), (Q : Set E) ⊆ range e →
      (∀ q ∈ Q, infDist q s.carrier < δ) →
      ∀ (ε η : ↥Q → ℝ), (∀ i, 0 < ε i) → (∀ i, 0 < η i) →
      ∃ (u : Stage {a} univ) (p : ↥Q → S2), s.carrier ⊆ u.carrier ∧
        Function.Injective p ∧
        (∀ x, dist (u.chart x) (s.chart x) < α) ∧
        (∀ y, dist (u.chart.symm y) (s.chart.symm y) < β) ∧
        ∀ i, dist i.val (u.chart (p i).val) < ε i ∧ dist (u.chart.symm i.val) (p i).val < η i := by
  obtain ⟨δ,hδ,serve⟩ := uniform_finite_paired_accuracy s isOpen_univ (subset_univ _) hα hβ
  refine ⟨δ,hδ,?_⟩
  intro Q boundary near ε η hε hη
  obtain ⟨_,_,_,p,_,hinj,_,updates⟩ := serve Q boundary near ∅ isClosed_empty (disjoint_empty _) ε hε
  obtain ⟨u,_,_,inc,fw,iv,hit⟩ := updates η hη
  exact ⟨u,p,inc,hinj,fw,iv,hit⟩

end RauzyN4.BingSimultaneousLabelRepair
