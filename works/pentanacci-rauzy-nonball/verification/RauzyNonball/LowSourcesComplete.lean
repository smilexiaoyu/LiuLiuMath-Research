import RauzyNonball.LowSourcesPath
import RauzyNonball.LowSourcesCase5

namespace RauzyNonball.LowSources
open Sources

/-- The initial rational numerator and the completely specified companion
recursion. Boundedness is the sole condition on the future residual orbit. -/
def BoundedCode (p : ℕ) (D : ℤ) (seed : Row) (w : ℕ→Bool) : Prop :=
  ∃ v : ℕ→Fin (p+1)→ℤ, List.ofFn (v 0)=seed ∧
    (∀t, v (t+1)=carryStep (v t) (-(if w t then D else 0))) ∧
    ∃C:ℤ, 0≤C ∧ ∀t i, |v t i|≤C

theorem bounded_graph_iff {c : LowCase} {p : ℕ} (hn : c.n=p+1)
    (htrans : c.checkTransitions=true) (start : 0<c.rows.size ∧ c.rows[0]!.run=0)
    (cert : ∀ {w z}, ScalarStream c.n c.denominator c.rows[0]!.v w z →
       (∀t, run w t<c.n) → GraphPath c.edge 0 w) (w : ℕ→Bool) :
    Legal (p+1) w ∧ BoundedCode p c.denominator c.rows[0]!.v w ↔ GraphPath c.edge 0 w := by
  constructor
  · rintro ⟨hw,v,seed,step,C,hC,bd⟩
    have h := scalar_of_orbit c.denominator w v step ⟨C,hC,fun t => bd t 0⟩
    rw [seed] at h
    apply cert (by simpa only [hn] using h)
    intro t; rw [hn]; exact legal_run hw t
  · intro h; exact graph_orbit hn h htrans start

theorem bounded_prefix_iff {c : LowCase} {p : ℕ} (hn : c.n=p+1)
    (htrans : c.checkTransitions=true) (start : 0<c.rows.size ∧ c.rows[0]!.run=0)
    (cert : ∀ {w z}, ScalarStream c.n c.denominator c.rows[0]!.v w z →
       (∀t, run w t<c.n) → GraphPath c.edge 0 w) (hpr : c.certifiedPrefixes=true) (u : Word) :
    (∃w, (Legal (p+1) w ∧ BoundedCode p c.denominator c.rows[0]!.v w) ∧ prefixOf w c.cut=u) ↔
      u∈c.expected := by
  simp_rw [bounded_graph_iff hn htrans start cert]
  exact c.graph_sources hpr u

def SignedCut (c : LowCase) : Prop :=
  ∀u∈c.expected, ∀v∈c.expected, nu (wordState c.n u - wordState c.n v)≤1 →
    u.headD false=v.headD false

def cutCheck (c : LowCase) : Bool := c.expected.all fun u => c.expected.all fun v =>
  decide (u.headD false=v.headD false ∨ 1<nu (wordState c.n u - wordState c.n v))

def bothCheck (c : LowCase) : Bool :=
  (c.expected.any fun v => v.headD false == false) && (c.expected.any fun v => v.headD false == true)

theorem signedCut_of_check (c : LowCase) (h : cutCheck c=true) : SignedCut c := by
  intro u hu v hv hle
  have b := List.all_eq_true.mp (List.all_eq_true.mp h u hu) v hv
  rcases decide_eq_true_eq.mp b with eq | gt
  · exact eq
  · omega

theorem both_of_check (c : LowCase) (h : bothCheck c=true) : ∀b:Bool, ∃w∈c.expected,w.headD false=b := by
  intro b
  simp only [bothCheck,Bool.and_eq_true] at h
  obtain ⟨h₀,h₁⟩ := h
  cases b with
  | false => simpa only [List.any_eq_true,beq_iff_eq] using h₀
  | true => simpa only [List.any_eq_true,beq_iff_eq] using h₁

set_option maxRecDepth 200000
set_option maxHeartbeats 0

theorem bounded_prefix5 (u : Word) :
    (∃ w, (Legal 5 w ∧ BoundedCode 4 low5.denominator low5.rows[0]!.v w) ∧ prefixOf w low5.cut=u) ↔ u∈low5.expected :=
  bounded_prefix_iff (c:=low5) (p:=4) rfl low5_transition_check (by decide +kernel) scalar_graph5 low5_prefix_check u

theorem cut5 : SignedCut low5 := signedCut_of_check _ (by decide +kernel)
theorem both5 : ∀b:Bool, ∃w∈low5.expected,w.headD false=b := both_of_check _ (by decide +kernel)
#print axioms bounded_prefix5
#print axioms cut5
#print axioms both5

end RauzyNonball.LowSources
