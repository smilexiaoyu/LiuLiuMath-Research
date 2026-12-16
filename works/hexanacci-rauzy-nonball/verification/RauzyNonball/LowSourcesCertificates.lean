import RauzyNonball.LowSourcesWindow
import RauzyNonball.SourcesLow

namespace RauzyNonball.LowSources
open Sources

structure Probe where
  row : Row
  horizon : ℕ
  band : Band
  deriving Inhabited

structure Certificate where
  cap : ℤ
  probes : Array Probe
  labels : Array (ℕ × ℕ)

def Probe.valid (p : Probe) (n : ℕ) : Bool :=
  decide (36 ≤ p.horizon ∧ p.row.length=n ∧ scan p.horizon p.row=p.band)

def Probe.rejects (p : Probe) (v : Row) (D B : ℤ) : Bool :=
  let y := dot p.row v
  decide (y < p.band.neg*D - p.band.err*B ∨ y > p.band.pos*D + p.band.err*B)

def Certificate.probeIndex (e : Certificate) (s : ℕ) (a : Bool) : ℕ :=
  let l := e.labels[s]!
  if a then l.2 else l.1

def edgeCheck (c : LowCase) (e : Certificate) (s : ℕ) (a : Bool) : Bool :=
  match c.edge s a with
  | some _ => true
  | none =>
    let r := c.rows[s]!
    if (if a then r.run+1 else 0) < c.n then
      let i := e.probeIndex s a
      decide (i < e.probes.size) && (e.probes[i]!).rejects
        (residualStep c.denominator r.v a) c.denominator e.cap
    else true

def coverCheck (c : LowCase) (e : Certificate) : Bool :=
  (List.range c.rows.size).all fun s => edgeCheck c e s false && edgeCheck c e s true

theorem probe_cannot_reject (z : ℤ → ℤ) (p : Probe) (n : ℕ) (D B t : ℤ) (hn : 0<n)
    (hp : p.valid n=true) (ht : 0 ≤ t) (bounded : ∀ s ≥ 36, |z s|≤B)
    (forced : ∀ s≥t, 0≤eval (mask n) z s ∧ eval (mask n) z s≤D) :
    p.rejects (window z t n) D B=false := by
  obtain ⟨h36,hg,hs⟩ := (decide_eq_true_eq.mp hp : 36 ≤ p.horizon ∧ p.row.length=n ∧ scan p.horizon p.row = p.band)
  have h := scan_bound z p.row p.horizon n D B t hn hg (fun s hs => bounded s (by omega)) forced
  rw [hs] at h
  have hd : dot p.row (window z t n)=eval p.row z t := hg ▸ dot_window z t p.row
  simp [Probe.rejects,hd,not_lt_of_ge h.1,not_lt_of_ge h.2]

theorem residualStep_window (z : ℤ → ℤ) (t : ℤ) (n : ℕ) (hn : 0<n) (D : ℤ) (a : Bool)
    (f : eval (mask n) z t = if a then D else 0) :
    residualStep D (window z t n) a = window z (t+1) n := by
  cases n with
  | zero => omega
  | succ n =>
    rw [eval_mask,window_right z (t+1) n] at f
    simp only [List.sum_append,List.sum_cons,List.sum_nil,add_zero] at f
    rw [window_right z (t+1) n]
    simp [residualStep,window]; omega

def run (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => if w t then run w t+1 else 0

def follow (g : Transition) (w : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 => (g (follow g w t) (w t)).getD 0

/-- Any bounded companion stream whose one-runs are legal follows the literal
finite graph. Every missing, permitted edge is justified by its labeled filter. -/
theorem scalar_graph {c : LowCase} {e : Certificate} {w z}
    (h : ScalarStream c.n c.denominator c.rows[0]!.v w z) (good : ∀t, run w t < c.n)
    (gstart : 0<c.rows.size ∧ c.rows[0]!.run=0)
    (hnD : 0<c.n ∧ 0≤c.denominator) (bounded : ∀ s ≥ 36, |z s| ≤ e.cap)
     (hprobes : ∀ i<e.probes.size, e.probes[i]!.valid c.n=true)
    (hcover : coverCheck c e=true) (htrans : c.checkTransitions=true) : GraphPath c.edge 0 w := by
  let s := follow c.edge w
  have step (t : ℕ) (hs : s t<c.rows.size) (hv : c.rows[s t]!.v=window z t c.n)
      (hr : c.rows[s t]!.run=run w t) : ∃ j, c.edge (s t) (w t)=some j := by
    cases he : c.edge (s t) (w t) with
    | some j => exact ⟨j,rfl⟩
    | none =>
      have chk := List.all_eq_true.mp hcover _ (List.mem_range.mpr hs)
      simp only [Bool.and_eq_true] at chk
      have ha : edgeCheck c e (s t) (w t)=true := by
        cases w t with
        | false => exact chk.1
        | true => exact chk.2
      have hr' : (if w t then c.rows[s t]!.run+1 else 0)<c.n := by rw [hr]; exact good (t+1)
      simp only [edgeCheck,he,if_pos hr',Bool.and_eq_true,decide_eq_true_eq] at ha
      let p := e.probes[e.probeIndex (s t) (w t)]!
      have hp : p.valid c.n=true := hprobes _ ha.1
      have update :=  residualStep_window z t c.n hnD.1 c.denominator (w t) (h.forcing t)
      have bad : p.rejects (window z ((t:ℤ)+1) c.n) c.denominator e.cap=true := by
        simpa only [hv,update] using ha.2
      have nobad := probe_cannot_reject z p c.n c.denominator e.cap ((t:ℤ)+1) hnD.1 hp (by omega) bounded
        (fun k hk => h.digit_range hnD.2 k (by omega))
      rw [nobad] at bad
      contradiction
  have state : ∀ t, s t<c.rows.size ∧ c.rows[s t]!.v=window z t c.n ∧ c.rows[s t]!.run=run w t := by
    intro t; induction t with
    | zero => exact ⟨gstart.1,h.initial.symm,gstart.2⟩
    | succ t ih =>
      obtain ⟨j,hj⟩ := step t ih.1 ih.2.1 ih.2.2
      have spec := c.transition_spec htrans ih.1 (w t) hj
      have sj : s (t+1)=j := by change (c.edge (s t) (w t)).getD 0=j; rw [hj]; rfl
      rw [sj]
      refine ⟨spec.1,?_,?_⟩
      · rw [spec.2.1,ih.2.1,residualStep_window _ _ _ hnD.1 _ _ (h.forcing t)]; simp
      · rw [spec.2.2,ih.2.2]; rfl
  refine ⟨s,rfl,fun t => ?_⟩
  obtain ⟨j,hj⟩ := step t (state t).1 (state t).2.1 (state t).2.2
  have sj : s (t+1)=j := by change (c.edge (s t) (w t)).getD 0=j; rw [hj]; rfl
  rwa [sj]

#print axioms scalar_graph
end RauzyNonball.LowSources
