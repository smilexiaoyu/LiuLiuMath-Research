import RauzyN4.R148LoopOscillationEnergy
import Mathlib.Topology.Order.OrderClosed

/-! Two complementary operations at an actual return. Original time is NOT
rescaled. Both operations preserve every fixed continuity modulus and do not
increase the oscillation on any original parameter interval. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148LoopReturnOperations
open R148ProtectedFreeLoops R148ProtectedLoopCompactness R148LoopOscillationEnergy
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {X : Type} [MetricSpace X]

def keepMap (f : C(I,X)) (a b : I) : C(I,X) :=
  ⟨fun t => f (min (max t a) b),f.continuous.comp
    ((continuous_id.max continuous_const).min continuous_const)⟩

theorem keep_before (f : C(I,X)) {a b t : I} (hab : a ≤ b) (ht : t ≤ a) :
    keepMap f a b t = f a := by simp only [keepMap,ContinuousMap.coe_mk,max_eq_right ht,min_eq_left hab]

theorem keep_after (f : C(I,X)) {a b t : I} (ht : b ≤ t) :
    keepMap f a b t = f b := by
  simp only [keepMap,ContinuousMap.coe_mk,min_eq_right (ht.trans (le_max_left _ _))]

theorem keep_middle (f : C(I,X)) {a b t : I} (ht : t ∈ Icc a b) :
    keepMap f a b t = f t := by simp only [keepMap,ContinuousMap.coe_mk,max_eq_left ht.1,min_eq_left ht.2]

def eraseMap (f : C(I,X)) (a b : I) (hab : a ≤ b) (he : f a = f b) : C(I,X) := by
  classical
  refine ⟨fun t => if t ≤ a then f t else if t ≤ b then f a else f t,?_⟩
  apply f.continuous.if_le
    (continuous_const.if_le f.continuous continuous_id continuous_const ?_)
    continuous_id continuous_const ?_
  · intro t ht
    exact he.trans (congrArg f ht.symm)
  · intro t ht
    change t = a at ht
    subst t
    simp [hab]

theorem erase_before (f : C(I,X)) {a b t : I} (hab : a ≤ b) (he : f a = f b) (ht : t ≤ a) :
    eraseMap f a b hab he t = f t := by simp only [eraseMap,ContinuousMap.coe_mk,if_pos ht]

theorem erase_middle (f : C(I,X)) {a b t : I} (hab : a ≤ b) (he : f a = f b)
    (ht : t ∈ Icc a b) : eraseMap f a b hab he t = f a := by
  classical
  change (if t ≤ a then f t else if t ≤ b then f a else f t) = f a
  split_ifs with hta htb
  · exact congrArg f (le_antisymm hta ht.1)
  · rfl
  · exact (htb ht.2).elim

theorem erase_after (f : C(I,X)) {a b t : I} (hab : a ≤ b) (he : f a = f b) (ht : b ≤ t) :
    eraseMap f a b hab he t = f t := by
  classical
  change (if t ≤ a then f t else if t ≤ b then f a else f t) = f t
  split_ifs with hta htb
  · rfl
  · exact he.trans (congrArg f (le_antisymm ht htb))
  · rfl

def keep (f : ClosedLoop X) (a b : I) (hab : a ≤ b) (he : f.val a = f.val b) : ClosedLoop X :=
  ⟨keepMap f.val a b,(keep_before f.val hab a.property.1).trans
    (he.trans (keep_after f.val b.property.2).symm)⟩

def erase (f : ClosedLoop X) (a b : I) (hab : a ≤ b) (he : f.val a = f.val b) : ClosedLoop X :=
  ⟨eraseMap f.val a b hab he,(erase_before f.val hab he a.property.1).trans
    (f.property.trans (erase_after f.val hab he b.property.2).symm)⟩

/-- A convenient sufficient condition that keeps the old parameter windows. -/
theorem dominates_of_window_images (f g : C(I,X))
    (h : ∀ s t : I, s ≤ t →
      (g '' Icc s t ⊆ f '' Icc s t) ∨ ∃ x : X, ∀ u ∈ Icc s t, g u = x) :
    Dominates f g := by
  intro s t
  apply oscillation_le
  intro u hu v hv
  have hu' : u ∈ Icc (min s t) (max s t) := hu
  have hv' : v ∈ Icc (min s t) (max s t) := hv
  rcases h (min s t) (max s t) min_le_max with hi | ⟨x,hx⟩
  · obtain ⟨u',hu',heU⟩ := hi ⟨u,hu',rfl⟩
    obtain ⟨v',hv',heV⟩ := hi ⟨v,hv',rfl⟩
    rw [← heU,← heV]
    exact dist_le_oscillation f s t hu' hv'
  · rw [hx u hu',hx v hv',dist_self]
    exact oscillation_nonneg f s t

theorem keep_dominated (f : C(I,X)) (a b : I) (hab : a ≤ b) :
    Dominates f (keepMap f a b) := by
  apply dominates_of_window_images
  intro s t hst
  by_cases hta : t ≤ a
  · exact Or.inr ⟨f a,fun u hu => keep_before f hab (hu.2.trans hta)⟩
  by_cases hbs : b ≤ s
  · exact Or.inr ⟨f b,fun u hu => keep_after f (hbs.trans hu.1)⟩
  refine Or.inl ?_
  rintro _ ⟨u,hu,rfl⟩
  refine ⟨min (max u a) b,⟨?_,?_⟩,rfl⟩
  · exact le_min (hu.1.trans (le_max_left _ _)) (le_of_lt (lt_of_not_ge hbs))
  · exact (min_le_left _ _).trans (max_le hu.2 (le_of_lt (lt_of_not_ge hta)))

theorem erase_dominated (f : C(I,X)) (a b : I) (hab : a ≤ b) (he : f a = f b) :
    Dominates f (eraseMap f a b hab he) := by
  classical
  apply dominates_of_window_images
  intro s t hst
  by_cases hmiddle : a ≤ s ∧ t ≤ b
  · exact Or.inr ⟨f a,fun u hu => erase_middle f hab he
      ⟨hmiddle.1.trans hu.1,hu.2.trans hmiddle.2⟩⟩
  refine Or.inl ?_
  rintro _ ⟨u,hu,rfl⟩
  by_cases hua : u ≤ a
  · exact ⟨u,hu,(erase_before f hab he hua).symm⟩
  by_cases hbu : b ≤ u
  · exact ⟨u,hu,(erase_after f hab he hbu).symm⟩
  have hum : u ∈ Icc a b := ⟨(lt_of_not_ge hua).le,(lt_of_not_ge hbu).le⟩
  rw [erase_middle f hab he hum]
  by_cases hsa : s ≤ a
  · exact ⟨a,⟨hsa,hum.1.trans hu.2⟩,rfl⟩
  · have hbt : b ≤ t := le_of_not_ge fun htb => hmiddle ⟨(lt_of_not_ge hsa).le,htb⟩
    exact ⟨b,⟨hu.1.trans hum.2,hbt⟩,he.symm⟩

theorem keep_matches (f : ClosedLoop X) (a b : I) (hab : a ≤ b) (he : f.val a = f.val b)
    (M : Modulus) (hf : M.Matches f.val) : M.Matches (keep f a b hab he).val :=
  dominates_matches (keep_dominated f.val a b hab) M hf

theorem erase_matches (f : ClosedLoop X) (a b : I) (hab : a ≤ b) (he : f.val a = f.val b)
    (M : Modulus) (hf : M.Matches f.val) : M.Matches (erase f a b hab he).val :=
  dominates_matches (erase_dominated f.val a b hab he) M hf

end RauzyN4.R148LoopReturnOperations
