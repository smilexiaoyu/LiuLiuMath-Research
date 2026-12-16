/- The local-cut assembly reuses, with modifications, the authors' Apache-2.0 Pentanacci proof. The order-six witness and certificates are different. -/
import RauzyNonball.LowSourcesOriginal

/-!
# The classical Hexanacci central tile: a local obstruction

We specialize to the original projected prefix-count closure for the six-letter
substitution.  The explicit local conclusion uses its own bounded-residual
certificate and a depth-six short-step cut.
-/

noncomputable section
namespace RauzyNonball.Hexanacci

open Set Sources LowSources
set_option maxRecDepth 200000
set_option maxHeartbeats 0

/-- The projection of (-6453, -3253, -1638, -828, -418, -213)/5. -/
def witness : Plane 6 := codePoint 5 5 [-6453,-3253,-1638,-828,-418,-213] (by decide)

def leftWord : Word := bits "001110"
def rightWord : Word := bits "111000"

private def live : Transition := prune low6.edge low6.rank

private theorem live_iff (w : ℕ → Bool) :
    (Legal 6 w ∧ address 6 w = witness) ↔ GraphPath live 0 w := by
  have hf : BoundedCode 5 low6.denominator low6.rows[0]!.v w ↔ address 6 w = witness :=
    boundedCode_iff_actual_address (p := 5) (by decide) 5 (by decide)
      [-6453,-3253,-1638,-828,-418,-213] (by decide) w
  rw [← hf, bounded_graph_iff (c := low6) (p := 5) rfl low6_transition_check
    (by decide +kernel) scalar_graph6]
  exact (path_prune_iff (low6.pruning (by decide +kernel)) (s := 0) (by decide +kernel) w).symm

/-- A residue class in the eventual six-cycle. -/
def phase (m t : ℕ) : ℕ := if t < m then t else m + ((t-m) % 6)

private theorem phase_lt (m t : ℕ) : phase m t < m+6 := by
  unfold phase
  split <;> omega

private theorem phase_step (m t : ℕ) : phase m (t+1) = phase m (phase m t + 1) := by
  unfold phase
  split_ifs <;> omega

def leftAddress (t : ℕ) : Bool :=
  (bits "00111011100010001110")[phase 14 t]!

def rightAddress (t : ℕ) : Bool :=
  (bits "1110000011100110001110")[phase 16 t]!

private theorem lasso (w : Word) (v : List ℕ) (m : ℕ)
    (start : v[phase m 0]! = 0)
    (step : ∀ i : Fin (m+6), live v[i.val]! w[i.val]! = some v[phase m (i.val+1)]!) :
    GraphPath live 0 (fun t => w[phase m t]!) := by
  refine ⟨fun t => v[phase m t]!,start,fun t => ?_⟩
  have h := step ⟨phase m t,phase_lt m t⟩
  simpa only [← phase_step] using h

private theorem left_realized : GraphPath live 0 leftAddress :=
  lasso (bits "00111011100010001110")
    [0,1,3,5,8,10,12,14,16,18,20,22,24,26,28,30,32,33,34,35]
    14 (by decide +kernel) (by decide +kernel)

private theorem right_realized : GraphPath live 0 rightAddress :=
  lasso (bits "1110000011100110001110")
    [0,2,4,6,9,11,13,15,17,19,21,23,25,27,29,31,28,30,32,33,34,35]
    16 (by decide +kernel) (by decide +kernel)

private theorem deterministic {w u : ℕ → Bool} (hw : GraphPath live 0 w)
    (hu : GraphPath live 0 u) (eq0 : w 0 = u 0) : w = u := by
  obtain ⟨p,p0,hp⟩ := hw
  obtain ⟨q,q0,hq⟩ := hu
  have bound : ∀ i : Fin 36, ∀ a : Bool,
      0 < (live i.val a).getD 1 ∧ (live i.val a).getD 1 < 36 := by decide +kernel
  have uniq : ∀ i : Fin 36, 0 < i.val → ∀ a b : Bool,
      (live i.val a).isSome = true → (live i.val b).isSome = true → a = b := by
    decide +kernel
  have sync (t : ℕ) : p t = q t ∧ p t < 36 ∧ (t = 0 ∨ 0 < p t) ∧ w t = u t := by
    induction t with
    | zero => exact ⟨p0.trans q0.symm,by omega,Or.inl rfl,eq0⟩
    | succ t ih =>
      have hg := hp t
      rw [ih.1,ih.2.2.2,hq t] at hg
      have he : p (t+1) = q (t+1) := (Option.some.inj hg).symm
      have hb := bound ⟨p t,ih.2.1⟩ (w t)
      change 0 < (live (p t) (w t)).getD 1 ∧ (live (p t) (w t)).getD 1 < 36 at hb
      rw [hp t] at hb
      change 0 < p (t+1) ∧ p (t+1) < 36 at hb
      refine ⟨he,hb.2,Or.inr hb.1,uniq ⟨p (t+1),hb.2⟩ hb.1 _ _ ?_ ?_⟩
      · change (live (p (t+1)) (w (t+1))).isSome = true
        rw [hp]; rfl
      · change (live (p (t+1)) (u (t+1))).isSome = true
        rw [he,hq]; rfl
  exact funext fun t => (sync t).2.2.2

/-- There are exactly two *infinite* legal addresses of the marked point.
A collision alone does not prove non-ballness. -/
theorem exactly_two_addresses (w : ℕ → Bool) :
    (Legal 6 w ∧ address 6 w = witness) ↔ w = leftAddress ∨ w = rightAddress := by
  rw [live_iff]
  constructor
  · intro h
    cases hw : w 0 with
    | false => exact Or.inl (deterministic h left_realized (by rw [hw]; decide +kernel))
    | true => exact Or.inr (deterministic h right_realized (by rw [hw]; decide +kernel))
  · rintro (rfl|rfl)
    · exact left_realized
    · exact right_realized

theorem addresses_distinct : leftAddress ≠ rightAddress := by
  intro e
  exact (by decide +kernel : leftAddress 0 ≠ rightAddress 0) (congrFun e 0)

/-- Both sources are realized and there are no others at depth six.
The underlying certificate ranges over *all* infinite legal continuations. -/
theorem exact_columns (a : Fin 6 → Bool) :
    witness ∈ Geometry.depthColumn 6 6 a ↔
      List.ofFn a ∈ [leftWord, rightWord] := by
  exact cylinder_iff_certified_prefix (p := 5) (by decide) low6
    (by decide +kernel) (by decide +kernel) bounded_prefix6 a

/-- Neither of the two truncated sources separates earlier by this test. -/
theorem before_six : ∀ i : Fin 6,
    nu (wordState 6 (leftWord.take i.val) - wordState 6 (rightWord.take i.val)) ≤ 1 := by
  decide +kernel

/-- The first strict crossing is the integer two, not a floating-point estimate. -/
theorem cut_value : nu (wordState 6 leftWord - wordState 6 rightWord) = 2 := by
  decide +kernel

theorem carry_vector :
    List.ofFn (wordState 6 leftWord - wordState 6 rightWord) = [-1,0,1,1,0,-1] := by
  decide +kernel

/-- Within a neighborhood of the marked point, two closed sides cover the
tile. They cannot meet in its ambient interior, but their open interiors
both accumulate at the marked point. -/
theorem witness_separates : witness ∈ standardFixedTile 6 ∧
    ∃ N A B : Set (Plane 6), IsOpen N ∧ witness ∈ N ∧ IsClosed A ∧ IsClosed B ∧
      A ⊆ standardFixedTile 6 ∧ B ⊆ standardFixedTile 6 ∧ standardFixedTile 6 ∩ N ⊆ A ∪ B ∧
      Disjoint (interior (standardFixedTile 6) ∩ N) (A ∩ B) ∧
      witness ∈ closure (interior A) ∧ witness ∈ closure (interior B) := by
  rw [standardFixedTile_eq_fullTile (by decide : 2 ≤ 6)]
  apply Geometry.standard_local_separation (by decide : 2 ≤ 6) 6 witness
    (fun a => (List.ofFn a).headD false)
  · intro a b ha hb hab
    have hc (w : Fin 6 → Bool) (hw : witness ∈ Geometry.depthColumn 6 6 w) :
        List.ofFn w = leftWord ∨ List.ofFn w = rightWord := by
      simpa using (exact_columns w).mp hw
    change nu (wordState 6 (List.ofFn a) - wordState 6 (List.ofFn b)) ≤ 1 at hab
    rcases hc a ha with ha'|ha' <;> rcases hc b hb with hb'|hb' <;>
      rw [ha',hb'] at hab ⊢
    · rw [cut_value] at hab; omega
    · rw [nu_sub_comm,cut_value] at hab; omega
  · intro b
    obtain ⟨u, hu, hb⟩ := both6 b
    obtain ⟨w, _, he⟩ := (bounded_prefix6 u).mpr hu
    let a : Fin 6 → Bool := fun i => w i.val
    have he' : List.ofFn a = u := he
    refine ⟨a, (exact_columns a).mpr ?_, ?_⟩
    · rw [he']; exact hu
    · rw [he']; exact hb

theorem witness_mem_frontier : witness ∈ frontier (standardFixedTile 6) := by
  obtain ⟨hx,N,A,B,_,hxN,hA,hB,_,_,_,hsep,hxA,hxB⟩ := witness_separates
  refine ⟨subset_closure hx, fun hi => ?_⟩
  exact Set.disjoint_left.mp hsep ⟨hi,hxN⟩
    ⟨closure_minimal interior_subset hA hxA, closure_minimal interior_subset hB hxB⟩

/-- Every sufficiently small open ambient neighborhood of the mark
meets the interior of the original tile in a disconnected set. -/
theorem locally_disconnected_interior :
    ∃ N : Set (Plane 6), IsOpen N ∧ witness ∈ N ∧
      ∀ U : Set (Plane 6), IsOpen U → witness ∈ U → U ⊆ N →
        ¬ IsPreconnected (U ∩ interior (standardFixedTile 6)) := by
  obtain ⟨_,N,A,B,hN,hxN,hA,hB,hAK,hBK,hcover,hsep,hxA,hxB⟩ := witness_separates
  refine ⟨N,hN,hxN,?_⟩
  intro U hU hxU hUN hconn
  have meet (T : Set (Plane 6)) (hTK : T ⊆ standardFixedTile 6)
      (hxT : witness ∈ closure (interior T)) :
      ((U ∩ interior (standardFixedTile 6)) ∩ T).Nonempty := by
    obtain ⟨y,hyU,hyT⟩ := mem_closure_iff.mp hxT _ hU hxU
    exact ⟨y,⟨hyU,interior_mono hTK hyT⟩,interior_subset hyT⟩
  have cov : U ∩ interior (standardFixedTile 6) ⊆ A ∪ B :=
    fun _ h => hcover ⟨interior_subset h.2,hUN h.1⟩
  obtain ⟨y,⟨hyU,hyK⟩,hyAB⟩ := isPreconnected_closed_iff.mp hconn A B hA hB
    cov (meet A hAK hxA) (meet B hBK hxB)
  exact Set.disjoint_left.mp hsep ⟨hyK,hUN hyU⟩ hyAB

/-- No subset of the original tile containing a relative neighborhood of the
witness can be a closed five-ball, even by an abstract homeomorphism. -/
theorem hexanacci_no_ball_neighborhood
    {S W : Set (Plane 6)} (hS : S ⊆ standardFixedTile 6) (hW : IsOpen W)
    (hw : witness ∈ W) (hs : W ∩ standardFixedTile 6 ⊆ S) :
    ¬ Nonempty (S ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) := by
  rintro ⟨e⟩
  have : CompactSpace ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall ..)
  have hSclosed : IsClosed S := (isCompact_iff_compactSpace.mpr e.symm.compactSpace).isClosed
  obtain ⟨hx,N,A,B,hN,hxN,hA,hB,hAK,hBK,hcover,hsep,hxA,hxB⟩ := witness_separates
  have acc (T : Set (Plane 6)) (ht : T ⊆ standardFixedTile 6)
      (hxT : witness ∈ closure (interior T)) :
      witness ∈ closure (interior (T ∩ S)) := by
    apply mem_closure_iff.mpr
    intro U hU hxU
    obtain ⟨y,⟨hyU,hyW⟩,hyT⟩ := mem_closure_iff.mp hxT _ (hU.inter hW) ⟨hxU,hw⟩
    refine ⟨y,hyU,interior_maximal ?_ (isOpen_interior.inter hW) ⟨hyT, hyW⟩⟩
    rintro z ⟨hzT,hzW⟩
    exact ⟨interior_subset hzT,hs ⟨hzW,ht (interior_subset hzT)⟩⟩
  have cov : S ∩ N ⊆ (A ∩ S) ∪ (B ∩ S) := by
    rintro z ⟨hzS,hzN⟩
    rcases hcover ⟨hS hzS,hzN⟩ with h|h
    · exact Or.inl ⟨h,hzS⟩
    · exact Or.inr ⟨h,hzS⟩
  have sep : Disjoint (interior S ∩ N) ((A ∩ S) ∩ (B ∩ S)) := by
    apply Set.disjoint_left.mpr
    rintro z ⟨hzS,hzN⟩ ⟨⟨ha,_⟩,⟨hb,_⟩⟩
    exact Set.disjoint_left.mp hsep ⟨interior_mono hS hzS,hzN⟩ ⟨ha,hb⟩
  exact RauzyNonball.Topology.not_homeomorphic_euclideanClosedBall_of_local_separation 5
    (plane_finrank 6 (by decide)) (hs ⟨hw,hx⟩) hN hxN (hA.inter hSclosed) (hB.inter hSclosed)
    inter_subset_right inter_subset_right cov sep (acc A hAK hxA) (acc B hBK hxB) ⟨e.symm⟩

/-- The central Hexanacci Rauzy tile is not a topological closed five-ball. -/
theorem hexanacci_not_closed_five_ball :
    ¬ Nonempty ((standardFixedTile 6) ≃ₜ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
  hexanacci_no_ball_neighborhood (Set.Subset.refl _) isOpen_univ (Set.mem_univ _) inter_subset_right

#print axioms exactly_two_addresses
#print axioms addresses_distinct
#print axioms exact_columns
#print axioms before_six
#print axioms carry_vector
#print axioms cut_value
#print axioms witness_separates
#print axioms witness_mem_frontier
#print axioms locally_disconnected_interior
#print axioms hexanacci_no_ball_neighborhood
#print axioms hexanacci_not_closed_five_ball

end RauzyNonball.Hexanacci

