import RauzyN4.BingInteriorCoreAccess

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingProtectedPhysicalMoves
open BingOriginalSphereRetraction BingActualPairedStage BingProtectedPhysicalAccess
open BingFiniteAccessClasses BingStableChartCorrection BingNearestOuterAdvance
open BingFiniteBoundaryAccessBatch BingOriginalPairedBoundaryAccess R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Pure physical motion preserves the inverse coordinates on the original
boundary; the finite set records old physical witnesses that must also stay put. -/
structure Move {a : E} (s t : Stage {a} univ) (F : Finset E) (κ : ℝ) where
  physical : E ≃ₜ E
  pl : IsPLHomeomorphOn physical univ univ
  chart : t.chart = s.chart.trans physical
  solid : t.carrier = physical '' s.carrier
  nested : s.carrier ⊆ t.carrier
  protectedPoints : EqOn physical id (F : Set E)
  exterior : EqOn physical id euclideanInsideᶜ
  small : ∀ y, dist (physical y) y < κ

theorem Move.inverse_boundary {a : E} {s t : Stage {a} univ} {F : Finset E} {κ : ℝ}
    (m : Move s t F κ) : EqOn t.chart.symm s.chart.symm (range e) := by
  intro q hq
  have fixed : m.physical q = q := m.exterior (fun h => actualComplementPair.left_subset_compl h (boundaryEmbedding_range.subset hq))
  rw [m.chart]
  change s.chart.symm (m.physical.symm q) = _
  rw [m.physical.symm_apply_eq.mpr fixed.symm]

theorem Move.inverse_small {a : E} {s t : Stage {a} univ} {F : Finset E} {κ β : ℝ}
    (m : Move s t F κ) (hβ : 0 < β)
    (modulus : ∀ x ∈ euclideanTile, ∀ y ∈ euclideanTile,
      dist x y < κ → dist (s.chart.symm x) (s.chart.symm y) < β) :
    ∀ y, dist (t.chart.symm y) (s.chart.symm y) < β := by
  have fix' : EqOn m.physical.symm id euclideanInsideᶜ := fun z hz =>
    m.physical.symm_apply_eq.mpr (m.exterior hz).symm
  intro y
  rw [m.chart]
  change dist (s.chart.symm (m.physical.symm y)) (s.chart.symm y) < β
  by_cases hy : y ∈ euclideanInside
  · have ht : euclideanInside ⊆ euclideanTile := fun _ h => interior_subset (euclideanInside_eq_interior ▸ h)
    have bound := m.small (m.physical.symm y)
    rw [m.physical.apply_symm_apply,dist_comm] at bound
    exact modulus _ (ht (stays m.physical.symm fix' hy)) _ (ht hy) bound
  · rw [fix' hy,id_eq,dist_self]
    exact hβ

private theorem mkMove {a : E} (s : Stage {a} univ) (F : Finset E) {κ : ℝ} {W : Set E}
    (P : E ≃ₜ E) (hP : IsPLHomeomorphOn P univ univ)
    (safe : W ⊆ (euclideanInside ∩ univ) \ {a}) (avoid : Disjoint W (F : Set E))
    (fixP : EqOn P id Wᶜ) (inc : s.carrier ⊆ P '' s.carrier) (bill : ∀ y, dist (P y) y < κ) :
    ∃ (t : Stage {a} univ) (m : Move s t F κ), m.physical = P := by
  let t := transferredStage s P (Homeomorph.refl E) hP
    (fixP.mono (compl_subset_compl.mpr safe)) (fun _ _ => rfl)
  refine ⟨t,⟨P,hP,?_,rfl,inc,fun z hz => fixP (fun hw => disjoint_left.mp avoid hw hz),
    fixP.mono (compl_subset_compl.mpr (safe.trans (fun _ h => h.1.1))),bill⟩,rfl⟩
  ext x
  rfl

/-- This access radius depends only on the original interior, anchor and
physical displacement cap. The incoming chart, old protected points, new
finite boundary tests and final accuracy are all chosen afterwards. -/
theorem uniform_protected_physical_fixing_core (a : E) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ (s : Stage {a} univ) (F Q : Finset E) (K : Set E),
      IsClosed K → K ⊆ interior s.carrier → (Q : Set E) ⊆ euclideanTile →
      (∀ q ∈ Q, infDist q s.carrier < δ) → ∀ η > 0,
      ∃ (t : Stage {a} univ) (m : Move s t F κ), EqOn m.physical id K ∧ ∀ q ∈ Q, infDist q t.carrier < η := by
  classical
  let T := euclideanTile
  have hF : IsCompact T := euclideanTile_isCompact
  obtain ⟨N,τ,hτ,hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  let r := κ / (16*((N:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have cert : r*(16*((N:ℝ)+1)) = κ := div_mul_cancel₀ _ (by positivity)
  have rn : 0 ≤ r*(N:ℝ) := mul_nonneg hr.le (Nat.cast_nonneg N)
  have cost : (N:ℝ)*(2*r) < κ := by nlinarith
  let pack : Besicovitch.BallPackage T E :=
    ⟨Subtype.val,(fun _ => r),(fun _ => hr),r,(fun _ => le_rfl)⟩
  obtain ⟨L,dis,covered⟩ := Besicovitch.exist_disjoint_covering_families hτ hN pack
  let J := Σ k : Fin N, ↥(L k)
  let B (j : J) := ball j.2.val.val r
  have cover : T ⊆ ⋃ j : J, B j := by
    intro x hx
    have hh := covered ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    obtain ⟨u,hu⟩ := mem_iUnion.mp hk
    obtain ⟨hu,hxu⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨k,⟨u,hu⟩⟩,hxu⟩
  obtain ⟨ρ,hρ,buffer⟩ := lebesgue_number_lemma_of_metric hF (fun _ : J => isOpen_ball) cover
  obtain ⟨d,hd,paths⟩ := original_small_paths ρ hρ
  refine ⟨d/4,by positivity,?_⟩
  intro s F Q K kc kd inTile close η hη
  let I := ↥(Q : Set E)
  let A := insert a F
  have pick (i : I) : ∃ x ∈ s.carrier, x ∈ T ∧ dist x i.val = infDist i.val s.carrier := by
    obtain ⟨x,hx,eq⟩ := s.pl.isPolyhedron.isCompact.exists_infDist_eq_dist
      ⟨a,interior_subset (s.core (mem_singleton a))⟩ i.val
    exact ⟨x,hx,interior_subset (euclideanInside_eq_interior ▸ s.inside hx),(dist_comm ..).trans eq.symm⟩
  choose x mem xf xd using pick
  choose j shelter using fun i : I => buffer (x i) (xf i)
  let c (i : I) := (j i).1
  let z (i : I) : T := (j i).2.val
  have zL (i : I) : z i ∈ L (c i) := (j i).2.property
  let W (i : I) := connectedComponentIn (euclideanInside ∩ ball (z i).val r) (x i)
  have sub (i : I) : W i ⊆ euclideanInside ∩ ball (z i).val r := connectedComponentIn_subset _ _
  have touch (i : I) : (W i ∩ s.carrier).Nonempty :=
    ⟨x i,mem_connectedComponentIn ⟨s.inside (mem i),shelter i (mem_ball_self hρ)⟩,mem i⟩
  have acc (i : I) : i.val ∈ closure (W i) :=
    closure_component_of_small_paths hd (s.inside (mem i)) (closureInside.symm ▸ inTile i.property)
      (shelter i) paths ((xd i).trans_lt (close i.val i.property))
  let V (i : I) := W i \ (A : Set E)
  have safe (i : I) : V i ⊆ (euclideanInside ∩ univ) \ {a} := by
    intro z hz
    exact ⟨⟨(sub i hz.1).1,mem_univ _⟩,
      fun h => hz.2 (Finset.mem_insert.mpr (Or.inl (mem_singleton_iff.mp h)))⟩
  have op (i : I) : IsOpen (W i) := (euclideanInside_isOpen.inter isOpen_ball).connectedComponentIn
  have vc (i : I) : IsConnected (V i) :=
    punctured_connected (op i) ⟨(touch i).mono inter_subset_left,isPreconnected_connectedComponentIn⟩ A
  have tv (i : I) : (V i ∩ s.carrier).Nonempty := punctured_touch s (op i) (touch i) A
  have av (i : I) : i.val ∈ closure (V i) :=
    closure_minimal (open_subset_closure_punctured (op i) A) isClosed_closure (acc i)
  have select (i : I) : ∃ y ∈ V i, dist y i.val < η := by
    obtain ⟨y,hyB,hyW⟩ := _root_.mem_closure_iff.mp (av i)
      (ball i.val η) isOpen_ball (mem_ball_self hη)
    exact ⟨y,hyW,hyB⟩
  choose y yw yq using select
  have same (i k : I) (eq : c i = c k) : W i = W k ∨ Disjoint (W i) (W k) := by
    by_cases hz : z i = z k
    · by_cases he : W i = W k
      · exact Or.inl he
      · refine Or.inr (disjoint_left.mpr ?_)
        intro u hui huk
        apply he
        have eqV : euclideanInside ∩ ball (z i).val r = euclideanInside ∩ ball (z k).val r :=
          congrArg (fun t : T => euclideanInside ∩ ball t.val r) hz
        calc
          W i = connectedComponentIn (euclideanInside ∩ ball (z i).val r) u :=
            connectedComponentIn_eq hui
          _ = connectedComponentIn (euclideanInside ∩ ball (z k).val r) u :=
            congrArg (fun T : Set E => connectedComponentIn T u) eqV
          _ = W k := (connectedComponentIn_eq huk).symm
    · exact Or.inr (((dis (c i)) (zL i) (eq.symm ▸ zL k) hz).mono
        ((sub i).trans (inter_subset_right.trans ball_subset_closedBall))
        ((sub k).trans (inter_subset_right.trans ball_subset_closedBall)))
  have pair (i : I) (u : E) (hu : u ∈ W i) (v : E) (hv : v ∈ W i) : dist u v ≤ 2*r :=
    (dist_triangle_right u v (z i).val).trans
      (by linarith [mem_ball.mp (sub i hu).2,mem_ball.mp (sub i hv).2])
  have separate (i j : I) (eq : c i = c j) : V i = V j ∨ Disjoint (V i) (V j) :=
    (same i j eq).imp (congrArg (fun Z : Set E => Z \ (A : Set E)))
      (fun h => h.mono sdiff_subset sdiff_subset)
  obtain ⟨P,hP,fix,core,inc,served,bill⟩ := BingInteriorCoreAccess.physical_classes_fixing_core s K kc kd c V y
    (fun i => (op i).sdiff A.finite_toSet.isClosed) (fun i => (vc i).isPreconnected)
    safe tv yw separate (by positivity)
    (fun i x hx y hy => pair i x hx.1 y hy.1)
  have avoid : Disjoint (⋃ i, V i) (F : Set E) := disjoint_left.mpr (by
    intro z hz hf
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact hi.2 (Finset.mem_insert_of_mem hf))
  obtain ⟨t,m,hp⟩ := mkMove s F P hP (iUnion_subset safe)
    avoid fix inc (fun y => (bill y).trans_lt cost)
  refine ⟨t,m,hp.symm ▸ core,?_⟩
  intro q hq
  let i : I := ⟨q,hq⟩
  have hy : y i ∈ t.carrier := (m.solid.trans (congrArg (fun H : E ≃ₜ E => H '' s.carrier) hp)).symm ▸
    served i
  exact (infDist_le_dist_of_mem hy).trans_lt ((dist_comm q (y i)).trans_lt (yq i))

/-- The original finite-point API follows by choosing the empty closed core. -/
theorem uniform_protected_physical (a : E) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ (s : Stage {a} univ) (F Q : Finset E), (Q : Set E) ⊆ euclideanTile →
      (∀ q ∈ Q, infDist q s.carrier < δ) → ∀ η > 0,
      ∃ (t : Stage {a} univ) (_m : Move s t F κ), ∀ q ∈ Q, infDist q t.carrier < η := by
  obtain ⟨δ,hδ,go⟩ := uniform_protected_physical_fixing_core a hκ
  refine ⟨δ,hδ,?_⟩
  intro s F Q hQ near η hη
  obtain ⟨t,m,_,hit⟩ := go s F Q ∅ isClosed_empty (empty_subset _) hQ near η hη
  exact ⟨t,m,hit⟩

/-- The preparatory move needs no access assumption. A single bounded
physical payment serves an arbitrary finite set to any final accuracy,
while preserving any finite list of old physical locations. -/
theorem global_protected_physical_fixing_core {a : E} (ha : a ∈ euclideanInside) :
    ∃ κ > 0, ∀ (s : Stage {a} univ) (F Q : Finset E) (K : Set E),
      IsClosed K → K ⊆ interior s.carrier → (Q : Set E) ⊆ euclideanTile → ∀ η > 0,
      ∃ (t : Stage {a} univ) (m : Move s t F κ), EqOn m.physical id K ∧ ∀ q ∈ Q, infDist q t.carrier < η := by
  classical
  obtain ⟨R,hR,rad⟩ := euclideanTile_isCompact.isBounded.subset_ball_lt 0 a
  refine ⟨2*R+1,by positivity,?_⟩
  intro s F Q K kc kd boundary η hη
  let A := insert a F
  let W := euclideanInside \ (A : Set E)
  have conn := punctured_connected euclideanInside_isOpen euclideanInside_isConnected A
  have touch : (W ∩ s.carrier).Nonempty :=
    punctured_touch s euclideanInside_isOpen ⟨a,ha,interior_subset (s.core (mem_singleton a))⟩ A
  have safe : W ⊆ (euclideanInside ∩ univ) \ {a} := by
    intro w hw
    exact ⟨⟨hw.1,mem_univ _⟩,fun eq => hw.2 (Finset.mem_insert.mpr (Or.inl (mem_singleton_iff.mp eq)))⟩
  have bd (x : E) (hx : x ∈ W) : dist x a < R :=
    rad (interior_subset (euclideanInside_eq_interior ▸ hx.1))
  let I := ↥(Q : Set E)
  have pick (i : I) : ∃ y ∈ W, dist y i.val < η := by
    have hq : i.val ∈ closure euclideanInside := closureInside.symm ▸ boundary i.property
    have hw : i.val ∈ closure W := closure_minimal (open_subset_closure_punctured euclideanInside_isOpen A)
      isClosed_closure hq
    obtain ⟨y,hb,hy⟩ := _root_.mem_closure_iff.mp hw (ball i.val η) isOpen_ball (mem_ball_self hη)
    exact ⟨y,hy,hb⟩
  choose y hy close using pick
  obtain ⟨P,hP,fix,core,inc,hits,cost⟩ := BingInteriorCoreAccess.physical_classes_fixing_core s K kc kd (fun _ : I => (0 : Fin 1)) (fun _ => W) y
    (fun _ => euclideanInside_isOpen.sdiff A.finite_toSet.isClosed)
    (fun _ => conn.isPreconnected) (fun _ => safe) (fun _ => touch) hy
    (fun _ _ _ => Or.inl rfl) (show 0 < 2*R by positivity)
    (fun _ x hx z hz => (dist_triangle_right x z a).trans (by linarith [bd x hx,bd z hz]))
  have avoid : Disjoint (⋃ _ : I, W) (F : Set E) := disjoint_left.mpr (by
    intro x hx hf
    obtain ⟨_,hw⟩ := mem_iUnion.mp hx
    exact hw.2 (Finset.mem_insert_of_mem hf))
  obtain ⟨t,m,hp⟩ := mkMove (κ := 2*R+1) s F P hP (iUnion_subset (fun _ : I => safe)) avoid fix inc
    (fun z => by have h := cost z; norm_num at h; linarith)
  refine ⟨t,m,hp.symm ▸ core,?_⟩
  intro q hq
  let i : I := ⟨q,hq⟩
  have inside : y i ∈ t.carrier :=
    (m.solid.trans (congrArg (fun H : E ≃ₜ E => H '' s.carrier) hp)).symm ▸ hits i
  exact (infDist_le_dist_of_mem inside).trans_lt ((dist_comm q (y i)).trans_lt (close i))

/-- The original global finite-point API uses the empty core. -/
theorem global_protected_physical {a : E} (ha : a ∈ euclideanInside) :
    ∃ κ > 0, ∀ (s : Stage {a} univ) (F Q : Finset E), (Q : Set E) ⊆ euclideanTile → ∀ η > 0,
      ∃ (t : Stage {a} univ) (_m : Move s t F κ), ∀ q ∈ Q, infDist q t.carrier < η := by
  obtain ⟨κ,hκ,go⟩ := global_protected_physical_fixing_core ha
  refine ⟨κ,hκ,?_⟩
  intro s F Q hQ η hη
  obtain ⟨t,m,_,hit⟩ := go s F Q ∅ isClosed_empty (empty_subset _) hQ η hη
  exact ⟨t,m,hit⟩

/-- This finite inverse allowance is fixed for all physical approximations
of one incoming chart. It does not require a common inverse modulus of a
sequence of charts. -/
theorem inverse_allowance {a : E} (s : Stage {a} univ) :
    ∃ b > 0, ∀ {t : Stage {a} univ} {F : Finset E} {κ : ℝ} (_m : Move s t F κ),
      ∀ y, dist (t.chart.symm y) (s.chart.symm y) < b := by
  obtain ⟨R,hR,ball⟩ := (euclideanTile_isCompact.image s.chart.symm.continuous).isBounded.subset_ball_lt 0 (0:E)
  refine ⟨2*R,by positivity,?_⟩
  intro t F κ m
  apply m.inverse_small (by positivity)
  intro x hx y hy _
  have h₁ : dist (s.chart.symm x) (0:E) < R := ball (mem_image_of_mem _ hx)
  have h₂ : dist (s.chart.symm y) (0:E) < R := ball (mem_image_of_mem _ hy)
  exact (dist_triangle_right _ _ (0:E)).trans_lt (by linarith)

end RauzyN4.BingProtectedPhysicalMoves
