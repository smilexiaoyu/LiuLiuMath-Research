import RauzyNonball.SourcesWords

namespace RauzyNonball.Sources

abbrev Transition := ℕ → Bool → Option ℕ

def GraphPath (g : Transition) (root : ℕ) (w : ℕ → Bool) : Prop :=
  ∃ v : ℕ → ℕ, v 0=root ∧ ∀ t, g (v t) (w t)=some (v (t+1))

def walk (g : Transition) (root : ℕ) : Word → Option ℕ
  | [] => some root
  | a::w => (g root a).bind fun s => walk g s w

def branches (g : Transition) (s : ℕ) : ℕ → List Word
  | 0 => [[]]
  | k+1 => [false,true].flatMap fun a =>
      (g s a).toList.flatMap fun j => (branches g j k).map (a :: ·)

/-- A certificate labels productive states by zero and all other states by a
strictly decreasing positive rank along every outgoing edge. -/
structure Pruning (g : Transition) (rank : ℕ → ℕ) (bound : ℕ) : Prop where
  closed : ∀ s, s<bound → ∀ a j, g s a = some j → j<bound
  descends : ∀ s, s<bound → 0<rank s → ∀ a j, g s a=some j → 0<rank j ∧ rank j<rank s
  live : ∀ s, s<bound → rank s=0 → ∃ a j, g s a=some j ∧ rank j=0

def prune (g : Transition) (rank : ℕ → ℕ) (s : ℕ) (a : Bool) : Option ℕ :=
  (g s a).filter (fun j => rank j == 0)

private theorem stays_live {g : Transition} {r : ℕ → ℕ} {b : ℕ} (P : Pruning g r b)
    {w : ℕ → Bool} {v : ℕ → ℕ} (start : v 0 < b) (step : ∀ t, g (v t) (w t)=some (v (t+1))) :
    ∀ t, v t<b ∧ r (v t)=0 := by
  have hbound : ∀ t, v t<b := by
    intro t; induction t with
    | zero => exact start
    | succ t ht => exact P.closed _ ht _ _ (step t)
  have noDead : ∀ m t, r (v t)=m → m=0 := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro t hm
      by_cases hz : m=0
      · exact hz
      have d := P.descends _ (hbound t) (by omega) _ _ (step t)
      have hn := ih _ (by omega : r (v (t+1)) < m) (t+1) rfl
      omega
  exact fun t => ⟨hbound t,noDead _ t rfl⟩

theorem path_prune_iff {g : Transition} {r : ℕ → ℕ} {b s : ℕ} (P : Pruning g r b)
    (hs : s<b) (w : ℕ → Bool) : GraphPath (prune g r) s w ↔ GraphPath g s w := by
  constructor
  · rintro ⟨v,hv,step⟩
    refine ⟨v,hv,fun t => ?_⟩
    have hh := step t
    cases h : g (v t) (w t) <;> simp_all [prune,Option.filter]
  · rintro ⟨v,hv,step⟩
    have hh := stays_live P (hv ▸ hs) step
    exact ⟨v,hv,fun t => by simp [prune,step,(hh (t+1)).2]⟩

def prefixOf (w : ℕ → Bool) (h : ℕ) : Word := List.ofFn fun i : Fin h => w i

private theorem prefix_succ (w : ℕ → Bool) (h : ℕ) :
    prefixOf w (h+1)=w 0 :: prefixOf (fun t => w (t+1)) h := by
  simp [prefixOf,List.ofFn_succ]

theorem graphPath_prefix_mem {g : Transition} {s : ℕ} {w : ℕ → Bool}
    (hw : GraphPath g s w) (h : ℕ) : prefixOf w h ∈ branches g s h := by
  induction h generalizing s w with
  | zero => simp [prefixOf,branches]
  | succ h ih =>
    obtain ⟨v, hv, step⟩ := hw
    have ht := ih (s := v 1) (w := fun t => w (t+1)) ⟨fun t => v (t+1),rfl,fun t => step (t+1)⟩
    rw [prefix_succ]; simp only [branches,List.mem_flatMap,List.mem_map]
    refine ⟨w 0,by cases w 0 <;> simp,v 1,?_,_,ht,rfl⟩
    rw [← hv, step]; simp

def liveTransition (g : Transition) (r : ℕ → ℕ) (s : ℕ) : Bool × ℕ :=
  match prune g r s false with
  | some j => (false,j)
  | none => (true,(prune g r s true).getD 0)

private theorem liveTransition_spec {g : Transition} {r : ℕ → ℕ} {b s : ℕ}
    (P : Pruning g r b) (hs : s<b) (hr : r s=0) :
    g s (liveTransition g r s).1=some (liveTransition g r s).2 ∧
    (liveTransition g r s).2 < b ∧ r (liveTransition g r s).2=0 := by
  obtain ⟨a,j,hj,hrj⟩ := P.live s hs hr
  cases h : g s false with
  | none =>
    cases a <;> simp_all [liveTransition,prune,Option.filter]
    exact P.closed _ hs _ _ hj
  | some k =>
    by_cases hk : r k=0
    · simp [liveTransition,prune,Option.filter,h,hk,P.closed _ hs _ _ h]
    · cases a <;> simp_all [liveTransition,prune,Option.filter]
      exact P.closed _ hs _ _ hj

private theorem extend_live {g : Transition} {r : ℕ → ℕ} {b s : ℕ}
    (P : Pruning g r b) (hs : s<b) (hr : r s=0) : ∃ w, GraphPath g s w := by
  let v (t : ℕ) := (fun k => (liveTransition g r k).2)^[t] s
  have step (t : ℕ) : v (t+1)=(liveTransition g r (v t)).2 := Function.iterate_succ_apply' _ _ _
  have good : ∀ t, v t < b ∧ r (v t)=0 := by
    intro t; induction t with
    | zero => exact ⟨hs,hr⟩
    | succ t ih => rw [step]; exact (liveTransition_spec P ih.1 ih.2).2
  exact ⟨fun t => (liveTransition g r (v t)).1,v,rfl, fun t => by
    rw [step]; exact (liveTransition_spec P (good t).1 (good t).2).1⟩

/-- Exact finite prefixes of infinite paths in a certified finite graph. -/
theorem prefixes_iff {g : Transition} {r : ℕ → ℕ} {b s : ℕ}
    (P : Pruning g r b) (hs : s<b) (hr : r s=0) (h : ℕ) (u : Word) :
    u ∈ branches (prune g r) s h ↔ ∃ w, GraphPath g s w ∧ prefixOf w h=u := by
  constructor
  · induction h generalizing s u with
    | zero =>
      intro hu
      have hnil : u=[] := by simpa [branches] using hu
      obtain ⟨w,hw⟩ := extend_live P hs hr
      exact ⟨w,hw,by simp [prefixOf,hnil]⟩
    | succ h ih =>
      simp only [branches,List.mem_flatMap,List.mem_map]
      rintro ⟨a,_,j,hj,u',hu',rfl⟩
      have hp : prune g r s a=some j := by simpa [Option.mem_toList] using hj
      have edge : g s a=some j ∧ r j=0 := by
        cases he : g s a <;> simp_all [prune,Option.filter]
      obtain ⟨w,⟨v,hv,steps⟩,pw⟩ := ih (P.closed s hs a j edge.1) edge.2 u' hu'
      refine ⟨fun t => Nat.casesOn t a w,⟨fun t => Nat.casesOn t s v,rfl,?_⟩,?_⟩
      · intro t; cases t with
        | zero => simpa [hv] using edge.1
        | succ t => exact steps t
      · rw [prefix_succ]; exact congrArg (a :: ·) pw
  · rintro ⟨w,hw,rfl⟩
    exact graphPath_prefix_mem ((path_prune_iff P hs w).2 hw) h

#print axioms prefixes_iff
end RauzyNonball.Sources
