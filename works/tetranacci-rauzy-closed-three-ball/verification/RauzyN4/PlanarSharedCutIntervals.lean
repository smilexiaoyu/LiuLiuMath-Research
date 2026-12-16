import RauzyN4.PlanarMeshGlobalSchedule

/-! Consecutive intervals in a finite ordered set of marked unit-interval parameters. -/
noncomputable section
open Set
namespace RauzyN4.PlanarSharedCutIntervals
open PlanarMesh
set_option autoImplicit false

/-- The consecutive elements of a finite subset of the real line, in increasing order. -/
def Gap (s : Finset ℝ) := {p : ↥s × ↥s // p.1.val < p.2.val ∧
  ∀ t ∈ s, p.1.val < t → t < p.2.val → False}

instance (s : Finset ℝ) : Finite (Gap s) := by unfold Gap; infer_instance

namespace Gap
variable {s : Finset ℝ}

def left (p : Gap s) : ℝ := p.val.1.val
def right (p : Gap s) : ℝ := p.val.2.val

theorem left_mem (p : Gap s) : p.left ∈ s := p.val.1.property
theorem right_mem (p : Gap s) : p.right ∈ s := p.val.2.property
theorem proper (p : Gap s) : p.left < p.right := p.property.1

def param (p : Gap s) (t : ℝ) := (p.right-p.left)*t+p.left

theorem param_zero (p : Gap s) : p.param 0 = p.left := by simp [param]
theorem param_one (p : Gap s) : p.param 1 = p.right := by simp [param]

theorem param_mem (p : Gap s) {t : ℝ} (ht : t ∈ Icc 0 1) :
    p.param t ∈ Icc p.left p.right := by
  have slope := (sub_pos.mpr p.proper).le
  have pos := mul_nonneg slope ht.1
  have bound := mul_le_mul_of_nonneg_left ht.2 slope
  constructor <;> dsimp [param] <;> linarith

theorem param_mem_open (p : Gap s) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    p.param t ∈ Ioo p.left p.right := by
  have slope := sub_pos.mpr p.proper
  have pos := mul_pos slope ht.1
  have bound := mul_lt_mul_of_pos_left ht.2 slope
  constructor <;> dsimp [param] <;> linarith

theorem mark_is_end (p : Gap s) {t : ℝ} (ht : t ∈ Icc 0 1) (hm : p.param t ∈ s) :
    ∃ b, t = portParam b := by
  by_contra h
  have ht0 : 0 < t := lt_of_le_of_ne ht.1 (fun e => h ⟨false,e.symm⟩)
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 (fun e => h ⟨true,e⟩)
  have inside := p.param_mem_open ⟨ht0,ht1⟩
  exact p.property.2 _ hm inside.1 inside.2

private theorem eq_of_meet_open (p q : Gap s) {x : ℝ} (hp : x ∈ Ioo p.left p.right)
    (hq : x ∈ Ioo q.left q.right) : p = q := by
  have el : p.left = q.left := le_antisymm
    (le_of_not_gt fun lt => q.property.2 _ p.left_mem lt (hp.1.trans hq.2))
    (le_of_not_gt fun lt => p.property.2 _ q.left_mem lt (hq.1.trans hp.2))
  have er : p.right = q.right := le_antisymm
    (le_of_not_gt fun lt => p.property.2 _ q.right_mem (hp.1.trans hq.2) lt)
    (le_of_not_gt fun lt => q.property.2 _ p.right_mem (hq.1.trans hp.2) lt)
  exact Subtype.ext (Prod.ext (Subtype.ext el) (Subtype.ext er))

theorem meet_is_mark (p q : Gap s) (hne : p ≠ q) {x : ℝ}
    (hp : x ∈ Icc p.left p.right) (hq : x ∈ Icc q.left q.right) : x ∈ s := by
  by_contra hn
  have strict (w : Gap s) (hw : x ∈ Icc w.left w.right) : x ∈ Ioo w.left w.right :=
    ⟨lt_of_le_of_ne hw.1 (fun e => hn (e ▸ w.left_mem)),
     lt_of_le_of_ne hw.2 (fun e => hn (e.symm ▸ w.right_mem))⟩
  exact hne (eq_of_meet_open p q (strict p hp) (strict q hq))

/-- The closed consecutive intervals cover the entire real interval. -/
theorem cover (s : Finset ℝ) (h0 : (0 : ℝ) ∈ s) (h1 : (1 : ℝ) ∈ s)
    {t : ℝ} (ht : t ∈ Icc 0 1) : ∃ p : Gap s, t ∈ Icc p.left p.right := by
  classical
  by_cases last : t = 1
  · subst t
    let L := s.filter (· < 1)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,zero_lt_one⟩⟩
    let a := L.max' hL
    have haL : a ∈ L := Finset.max'_mem _ _
    obtain ⟨ha,ha1⟩ := Finset.mem_filter.mp haL
    refine ⟨⟨(⟨a,ha⟩,⟨1,h1⟩),ha1,?_⟩,ha1.le,le_rfl⟩
    intro x hx ax x1
    exact (not_lt_of_ge (Finset.le_max' L x (Finset.mem_filter.mpr ⟨hx,x1⟩))) ax
  · have t1 := lt_of_le_of_ne ht.2 last
    let L := s.filter (· ≤ t)
    let U := s.filter (t < ·)
    have hL : L.Nonempty := ⟨0,Finset.mem_filter.mpr ⟨h0,ht.1⟩⟩
    have hU : U.Nonempty := ⟨1,Finset.mem_filter.mpr ⟨h1,t1⟩⟩
    let a := L.max' hL
    let b := U.min' hU
    have haL : a ∈ L := Finset.max'_mem _ _
    have hbU : b ∈ U := Finset.min'_mem _ _
    obtain ⟨ha,hat⟩ := Finset.mem_filter.mp haL
    obtain ⟨hb,htb⟩ := Finset.mem_filter.mp hbU
    refine ⟨⟨(⟨a,ha⟩,⟨b,hb⟩),hat.trans_lt htb,?_⟩,hat,htb.le⟩
    intro x hx ax xb
    by_cases xt : x ≤ t
    · exact (not_lt_of_ge (Finset.le_max' L x (Finset.mem_filter.mpr ⟨hx,xt⟩))) ax
    · exact (not_lt_of_ge (Finset.min'_le U x (Finset.mem_filter.mpr ⟨hx,lt_of_not_ge xt⟩))) xb

end Gap
end RauzyN4.PlanarSharedCutIntervals
