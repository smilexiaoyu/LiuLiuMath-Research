import RauzyN4.FiniteNerveContraction
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UrysohnsLemma

/-! A maximum-coordinate realization of a finite nerve. Its closed maximal
coordinate regions are useful for extending CLOSED covers exactly, unlike
ordinary subordinate partitions of unity. No original carrier is redefined. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.MaxNerve
set_option maxHeartbeats 3000000
variable {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]

abbrev Weights := V → ℝ

def top (x : Weights (V := V)) : ℝ := Finset.univ.sup' Finset.univ_nonempty x

def low (x : Weights (V := V)) : ℝ := Finset.univ.inf' Finset.univ_nonempty x-1

theorem le_top (x : Weights (V := V)) (v : V) : x v ≤ top x := Finset.le_sup' x (Finset.mem_univ v)

theorem exists_top (x : Weights (V := V)) : ∃ v,x v=top x := by
  obtain ⟨v,_,h⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty x
  exact ⟨v,h.symm⟩

theorem low_lt (x : Weights (V := V)) (v : V) : low x < x v := by
  have h := Finset.inf'_le x (Finset.mem_univ v)
  dsimp only [low]
  linarith

theorem top_eq_of_bounds (x : Weights (V := V)) (M : ℝ) (h : ∀ v,x v≤M)
    (he : ∃ v,x v=M) : top x=M := by
  apply le_antisymm
  · exact Finset.sup'_le Finset.univ_nonempty x (fun v _ => h v)
  · obtain ⟨v,rfl⟩ := he
    exact le_top x v

theorem continuous_top : Continuous (top : Weights (V := V) → ℝ) :=
  Continuous.finset_sup'_apply Finset.univ_nonempty (fun v _ => continuous_apply v)

theorem continuous_low : Continuous (low : Weights (V := V) → ℝ) :=
  (Continuous.finset_inf'_apply Finset.univ_nonempty (fun v _ => continuous_apply v)).sub continuous_const

/-- All maximum coordinates must belong to one permitted face. -/
def region (F : NerveCollapse.Faces V) : Set (Weights (V := V)) :=
  {x | ∃ s∈F,∀ v,v∉s → x v<top x}

theorem region_isOpen (F : NerveCollapse.Faces V) : IsOpen (region F) := by
  have hs (s : Finset V) : IsOpen {x : Weights (V := V) | ∀ v,v∉s → x v<top x} := by
    simp only [setOf_forall]
    apply isOpen_iInter_of_finite
    intro v
    by_cases hv : v∈s
    · simp [hv]
    · simpa [hv] using isOpen_lt (continuous_apply v) continuous_top
  have he : region F=⋃ s∈F,{x : Weights (V := V) | ∀ v,v∉s → x v<top x} := by
    ext x;simp [region]
  rw [he]
  exact isOpen_iUnion (fun s => isOpen_iUnion (fun _ => hs s))

def mix (t : unitInterval) (a b : ℝ) : ℝ := (1-(t:ℝ))*a+(t:ℝ)*b

theorem mix_le (t : unitInterval) {a b M : ℝ} (ha : a≤M) (hb : b≤M) : mix t a b≤M := by
  have h1 := mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2)
  have h2 := mul_le_mul_of_nonneg_left hb t.property.1
  dsimp only [mix]
  nlinarith

theorem mix_lt (t : unitInterval) {a b M : ℝ} (ha : a<M) (hb : b<M) : mix t a b<M :=
  lt_of_le_of_lt (mix_le t (le_max_left a b) (le_max_right a b)) (max_lt ha hb)

@[simp] theorem mix_zero (a b : ℝ) : mix 0 a b=a := by simp [mix]
@[simp] theorem mix_one (a b : ℝ) : mix 1 a b=b := by simp [mix]
@[simp] theorem mix_same (t : unitInterval) (a : ℝ) : mix t a a=a := by unfold mix;ring

def raise (a b : V) (t : unitInterval) (x : Weights (V := V)) : Weights (V := V) :=
  fun v => if v=b then mix t (x b) (max (x a) (x b)) else x v

def fall (a b : V) (t : unitInterval) (x : Weights (V := V)) : Weights (V := V) :=
  fun v => if v=a then mix t (x a) (low x) else raise a b 1 x v

theorem top_raise (a b : V) (t : unitInterval) (x : Weights (V := V)) : top (raise a b t x)=top x := by
  apply top_eq_of_bounds
  · intro v
    by_cases hv : v=b
    · subst v
      simpa [raise] using mix_le t (le_top x b) (max_le (le_top x a) (le_top x b))
    · simpa [raise,hv] using le_top x v
  · obtain ⟨v,hv⟩ := exists_top x
    refine ⟨v,?_⟩
    by_cases h : v=b
    · subst v
      have hm : max (x a) (x b)=x b := max_eq_right ((le_top x a).trans_eq hv.symm)
      simp only [raise,ite_true]
      rw [hm,mix_same,hv]
    · simpa [raise,h] using hv

theorem top_fall {a b : V} (hab : a≠b) (t : unitInterval) (x : Weights (V := V)) : top (fall a b t x)=top x := by
  apply top_eq_of_bounds
  · intro v
    by_cases hv : v=a
    · subst v
      simpa [fall] using mix_le t (le_top x a) ((low_lt x a).le.trans (le_top x a))
    · simpa only [fall,if_neg hv,top_raise] using le_top (raise a b 1 x) v
  · obtain ⟨v,hv⟩ := exists_top x
    by_cases ha : v=a
    · subst v
      refine ⟨b,?_⟩
      have hm : max (x a) (x b)=x a := max_eq_left ((le_top x b).trans_eq hv.symm)
      simp only [fall,if_neg hab.symm,raise,ite_true,mix_one]
      exact hm.trans hv
    · refine ⟨v,?_⟩
      simp only [fall,if_neg ha]
      by_cases hb : v=b
      · subst v
        have hm : max (x a) (x b)=x b := max_eq_right ((le_top x a).trans_eq hv.symm)
        simp only [raise,ite_true,mix_one]
        exact hm.trans hv
      · simpa [raise,hb] using hv

end RauzyN4.MaxNerve
