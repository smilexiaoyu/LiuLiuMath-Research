import RauzyNonball.LowSourcesOrbit

namespace RauzyNonball.LowSources
open Sources Finset
open scoped BigOperators

def vectorOf {n : ℕ} (v : Row) (h : v.length=n) (i : Fin n) : ℤ :=
  v[i.val]'(by rw [h]; exact i.isLt)

@[simp] theorem ofFn_vectorOf {n : ℕ} (v : Row) (h : v.length=n) : List.ofFn (vectorOf v h)=v := by
  subst n; exact List.ofFn_getElem

theorem residualStep_ofFn {p : ℕ} (v : Fin (p+1)→ℤ) (D : ℤ) (a : Bool) :
    residualStep D (List.ofFn v) a = List.ofFn (carryStep v (-(if a then D else 0))) := by
  rw [List.ofFn_succ' (carryStep v _)]
  have hhead : (List.ofFn v).head! = v 0 := by rw [List.ofFn_succ]; rfl
  have htail : (List.ofFn v).tail=List.ofFn (fun i : Fin p => v i.succ) := by rw [List.ofFn_succ]; rfl
  simp only [residualStep,htail,hhead,List.sum_ofFn,carryStep_castSucc,carryStep_last,List.concat_eq_append]
  congr 2 <;> ring

theorem row_facts {c : LowCase} (h : c.checkTransitions=true) {s : ℕ} (hs : s<c.rows.size) :
    c.rows[s]!.v.length=c.n ∧ c.rows[s]!.run<c.n := by
  have hh := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  simp only [Bool.and_eq_true] at hh
  exact decide_eq_true_eq.mp hh.1.1

/-- An arbitrary infinite path in the literal finite graph has a legal stream
and an actual uniformly bounded integral numerator orbit, including its seed. -/
theorem graph_orbit {c : LowCase} {p : ℕ} (hn : c.n=p+1) {w : ℕ→Bool}
    (hp : GraphPath c.edge 0 w) (htrans : c.checkTransitions=true)
    (start : 0<c.rows.size ∧ c.rows[0]!.run=0) :
    Legal (p+1) w ∧ ∃ v : ℕ→Fin (p+1)→ℤ,
      List.ofFn (v 0)=c.rows[0]!.v ∧
      (∀t, v (t+1)=carryStep (v t) (-(if w t then c.denominator else 0))) ∧
      ∃ C:ℤ, 0≤C ∧ ∀t i, |v t i|≤C := by
  obtain ⟨s,hs₀,edge⟩ := hp
  have ib : ∀ t,s t<c.rows.size := by
    intro t; induction t with
    | zero => simpa [hs₀] using start.1
    | succ t ih => exact (c.transition_spec htrans ih _ (edge t)).1
  have sr : ∀t,c.rows[s t]!.run=run w t := by
    intro t; induction t with
    | zero => simpa [hs₀,run] using start.2
    | succ t ih => rw [(c.transition_spec htrans (ib t) _ (edge t)).2.2,ih]; rfl
  have hh (t : ℕ) := row_facts htrans (ib t)
  refine ⟨legal_of_run fun t => ?_,?_⟩
  · rw [←hn,←sr]; exact (hh t).2
  · let v := fun t => vectorOf c.rows[s t]!.v ((hh t).1.trans hn)
    have vo (t : ℕ) : List.ofFn (v t)=c.rows[s t]!.v := ofFn_vectorOf ..
    have vstep (t : ℕ) : v (t+1)=carryStep (v t) (-(if w t then c.denominator else 0)) := by
      apply List.ofFn_injective
      rw [vo,←residualStep_ofFn,vo]
      exact (c.transition_spec htrans (ib t) _ (edge t)).2.1
    refine ⟨v,by rw [vo,hs₀],vstep,∑ i : Fin c.rows.size, maxAbs c.rows[i.val]!.v,?_,?_⟩
    · exact Finset.sum_nonneg (fun _ _ => maxAbs_nonneg _)
    · intro t i
      have hit : v t i ∈ c.rows[s t]!.v := by rw [←vo]; exact List.mem_ofFn.mpr ⟨i,rfl⟩
      exact (abs_le_maxAbs_of_mem hit).trans (Finset.single_le_sum
        (f := fun j : Fin c.rows.size => maxAbs c.rows[j.val]!.v) (fun _ _ => maxAbs_nonneg _)
        (mem_univ (⟨s t,ib t⟩ : Fin c.rows.size)))

#print axioms graph_orbit
end RauzyNonball.LowSources
