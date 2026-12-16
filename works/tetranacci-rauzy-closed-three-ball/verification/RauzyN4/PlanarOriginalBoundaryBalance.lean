import RauzyN4.PlanarOriginalIndexedWords

/-! Cancellation of the actual regional flags. At a vertex incident to
two distinct unpaired edges their signed traversals join head-to-tail. -/
noncomputable section
open Set
open scoped BigOperators Classical
namespace RauzyN4.PlanarOriginalBoundaryBalance
open PlanarMesh
variable {V F I : Type} (w : PolygonWords V F I)
set_option autoImplicit false

def Single (d : WordDart w.size) : Prop := ∀ b, w.edge b=w.edge d → b=d
def head (d : WordDart w.size) := w.start (wordNext w.size d)

private def other (d : WordDart w.size) := if h : ∃ b, b≠d ∧ w.edge b=w.edge d then h.choose else d

private theorem other_is {a b : WordDart w.size} (ne : b≠a) (same : w.edge b=w.edge a) : other w a=b := by
  have h : ∃ d, d≠a ∧ w.edge d=w.edge a := ⟨b,ne,same⟩
  rw [other,dif_pos h]
  exact w.two h.choose_spec.1 ne h.choose_spec.2 same

private theorem same_edge (a : WordDart w.size) : w.edge (other w a)=w.edge a := by
  unfold other
  split_ifs with h
  · exact h.choose_spec.2
  · rfl

private theorem invol (a : WordDart w.size) : other w (other w a)=a := by
  by_cases h : other w a=a
  · exact (congrArg (other w) h).trans h
  · exact other_is w (Ne.symm h) (same_edge w a).symm

private theorem fixed (a : WordDart w.size) : other w a=a ↔ Single w a := by
  constructor
  · intro fixed b eq
    by_contra ne
    exact ne ((other_is w ne eq).symm.trans fixed)
  · intro one
    exact one _ (same_edge w a)

/-- The total oriented contribution of single-occurrence darts is zero
for every vertex potential, on every subset of the registered polygons. -/
theorem boundary_sum [Fintype F] (p : V → ℤ) :
    (∑ a : WordDart w.size, if Single w a then p (w.start a)-p (head w a) else 0)=0 := by
  classical
  let flux (a : WordDart w.size) := p (w.start a)-p (head w a)
  let paired (a : WordDart w.size) := if Single w a then 0 else flux a
  let mate : Equiv.Perm (WordDart w.size) := ⟨other w,other w,invol w,invol w⟩
  have total : (∑ a, flux a)=0 := by
    have e := Equiv.sum_comp (wordNext w.size) (fun a => p (w.start a))
    simpa only [flux,head,Finset.sum_sub_distrib,sub_eq_zero] using e.symm
  have antisymm (a : WordDart w.size) : paired (mate a) = -paired a := by
    by_cases e : other w a=a
    · change paired (other w a)=_
      rw [e]
      simp [paired,(fixed w a).mp e]
    · have moved : ¬Single w (other w a) := by
        intro h
        exact e ((invol w a).symm.trans ((fixed w _).mpr h)).symm
      have rev := w.opposed e (same_edge w a)
      change paired (other w a)=_
      simp only [paired,if_neg moved,if_neg (fun h => e ((fixed w a).mpr h)),flux,head,rev.1,rev.2,neg_sub]
  have sum1 := Equiv.sum_comp mate paired
  have sum2 : (∑ a, paired (mate a)) = -(∑ a, paired a) := by simp only [antisymm,Finset.sum_neg_distrib]
  have stop : (∑ a, paired a)=0 := by omega
  calc
    _ = ∑ a, (flux a-paired a) := by
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : Single w a <;> simp [paired,h,flux]
    _ = 0 := by rw [Finset.sum_sub_distrib,total,stop,sub_zero]

/-- The two singly occurring boundary flags at any one vertex have
compatible directions. All internal cycles have been eliminated. -/
theorem joins [Fintype F] (v : V) {a b : WordDart w.size}
    (ne : a≠b) (sa : Single w a) (sb : Single w b)
    (an : w.start a ≠ head w a) (bn : w.start b ≠ head w b)
    (av : w.start a=v ∨ head w a=v) (bv : w.start b=v ∨ head w b=v)
    (rest : ∀ d, Single w d → d≠a → d≠b → w.start d≠v ∧ head w d≠v) :
    (w.start a=v ↔ head w b=v) ∧ (head w a=v ↔ w.start b=v) := by
  classical
  let p (x : V) : ℤ := if x=v then 1 else 0
  let f (z : WordDart w.size) : ℤ := if Single w z then p (w.start z)-p (head w z) else 0
  have supp : (∑ d∈({a,b} : Finset (WordDart w.size)), f d) = ∑ d, f d := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro d _ outside
    by_cases s : Single w d
    · have da : d≠a := fun eq => outside (by simp [eq])
      have db : d≠b := fun eq => outside (by simp [eq])
      have away := rest d s da db
      simp [f,p,s,away.1,away.2]
    · simp [f,s]
  have balance := supp.trans (boundary_sum w p)
  simp only [Finset.sum_insert (by simpa using ne : a ∉ ({b} : Finset _)),Finset.sum_singleton,
    f,if_pos sa,if_pos sb] at balance
  rcases av with a0 | a1 <;> rcases bv with b0 | b1 <;> simp_all [p,eq_comm]

end RauzyN4.PlanarOriginalBoundaryBalance
