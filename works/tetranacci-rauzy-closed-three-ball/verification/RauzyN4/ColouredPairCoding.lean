import RauzyN4.ColouredPairDynamics

/-! Bidirectional original-set semantics of all infinite paths in the finite
coloured contact graph. The forward direction follows arbitrary original
points; bounded errors vanish. Periodic addresses are not substituted for
all addresses. -/
noncomputable section
open Set Metric
namespace RauzyN4.Coloured.Kernel
set_option maxHeartbeats 4000000

def PathFrom (s0 : StateId) (s : ℕ → StateId) (a b : ℕ → Fin 7) : Prop :=
  s 0=s0 ∧ (∀ n,LiveBranch (s n) (a n) (b n)) ∧
    ∀ n,s (n+1)=successor (s n) (a n) (b n)

theorem pathFrom_value_mem {s0 : StateId} {s : ℕ → StateId} {a b : ℕ → Fin 7}
    (h : PathFrom s0 s a b) :
    originalCode (fun n => edgeDigit (a n)) ∈ pairSet (state s0) := by
  have ht (n : ℕ) : pairChild (state (s n)) (a n) (b n)=state (s (n+1)) := by
    rw [h.2.2 n]
    exact (successor_spec _ _ _ (h.2.1 n).2.1).symm
  have hm := infinite_pair_path_mem s a b (fun n => (h.2.1 n).1) ht
  rwa [h.1] at hm

/-- Every point, including every nonperiodic address and finite exit, has an
infinite path in the verified graph with exactly the original value. -/
theorem original_point_has_pair_path {s0 : StateId} {x : R4}
    (hx : x ∈ pairSet (state s0)) :
    ∃ (s : ℕ → StateId) (a b : ℕ → Fin 7),
      PathFrom s0 s a b ∧ originalCode (fun n => edgeDigit (a n))=x := by
  classical
  let Ω := {z : StateId × R4 // z.2 ∈ pairSet (state z.1)}
  have hc (z : Ω) : ∃ a b : Fin 7,∃ y : R4,
      LiveBranch z.val.1 a b ∧ y ∈ pairSet (state (successor z.val.1 a b)) ∧
      digitMap (edgeDigit a) y=z.val.2 := by
    have hz := z.property
    rw [original_pair_graph_equation] at hz
    obtain ⟨a,hz⟩ := mem_iUnion.mp hz
    obtain ⟨b,hb,y,hy,he⟩ := mem_iUnion₂.mp hz
    exact ⟨a,b,y,hb,hy,he⟩
  choose ea eb py hbr hmem hrec using hc
  let next : Ω → Ω := fun z => ⟨(successor z.val.1 (ea z) (eb z),py z),hmem z⟩
  let w : ℕ → Ω := fun n => (next^[n]) ⟨(s0,x),hx⟩
  have hw (n : ℕ) : w (n+1)=next (w n) := Function.iterate_succ_apply' _ _ _
  let s : ℕ → StateId := fun n => (w n).val.1
  let a : ℕ → Fin 7 := fun n => ea (w n)
  let b : ℕ → Fin 7 := fun n => eb (w n)
  have hpath : PathFrom s0 s a b := by
    refine ⟨rfl,fun n => hbr (w n),?_⟩
    intro n
    change (w (n+1)).val.1=_
    rw [hw]
  let d : Digits := fun n => edgeDigit (a n)
  let err : ℕ → R4 := fun n => (w n).val.2-originalCode (drop n d)
  have hp (n : ℕ) : (w n).val.2 ∈ originalTile := tile_subset _ (w n).property.1
  have hplane : ∀ n,err n ∈ stablePlane := fun n =>
    stable_difference (originalTile_subset_plane (hp n)) (originalCode_mem_plane _)
  obtain ⟨M,hM⟩ := originalTile_isCompact.isBounded.exists_norm_le
  have hbound : Bornology.IsBounded (range err) := by
    apply (Metric.isBounded_closedBall (x := (0:R4)) (r := M+M)).subset
    rintro z ⟨n,rfl⟩
    change dist (err n) 0≤M+M
    rw [dist_zero_right]
    exact (norm_sub_le _ _).trans (add_le_add (hM _ (hp n)) (hM _ (binary_code_mem_tile _)))
  have he (n : ℕ) : (w n).val.2=digitMap (d n) (w (n+1)).val.2 := by
    rw [hw]
    exact (hrec (w n)).symm
  have hstep (n : ℕ) : err n=H (err (n+1)) := by
    dsimp only [err]
    conv_lhs => rw [he n,code_tail_step d n]
    simp only [digitMap,H,M_sub,P_sub]
    abel
  have hz := bounded_H_orbit_zero err hbound hplane hstep 0
  have hdrop : drop 0 d=d := by funext n; simp [drop]
  change x-originalCode (drop 0 d)=0 at hz
  rw [hdrop] at hz
  exact ⟨s,a,b,hpath,(sub_eq_zero.mp hz).symm⟩

/-- Exact set equality in elementwise form; both inclusions are verified. -/
theorem original_pair_membership_iff_path (s0 : StateId) (x : R4) :
    x ∈ pairSet (state s0) ↔
    ∃ (s : ℕ → StateId) (a b : ℕ → Fin 7),
      PathFrom s0 s a b ∧ originalCode (fun n => edgeDigit (a n))=x := by
  constructor
  · exact original_point_has_pair_path
  · rintro ⟨s,a,b,hp,rfl⟩
    exact pathFrom_value_mem hp

end RauzyN4.Coloured.Kernel
