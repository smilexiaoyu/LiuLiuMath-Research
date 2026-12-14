import LiuLiuMath.CRC.SuspensionCech
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Transition cocycles for continuous circle maps

Choose real lifts with oscillation less than a half on each open set.
Their differences are single integers on entire pairwise intersections,
even if those intersections are disconnected.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension.Cech
open Set Filter Topology

lemma integral_of_zero {a : ℝ} (h : (a : Circle) = 0) : ∃ n : ℤ, (n : ℝ) = a := by
  simpa only [zsmul_eq_mul,mul_one] using (AddCircle.coe_eq_zero_iff _).mp h

lemma close_lifts {a b : ℝ} (he : (a : Circle) = (b : Circle)) (hs : |a-b| < 1) :
    a = b := by
  obtain ⟨n,hn⟩ := integral_of_zero (a := a-b) (by rw [AddCircle.coe_sub,he,sub_self])
  rw [← hn] at hs
  have hz : |n| < 1 := by exact_mod_cast hs
  rw [Int.abs_lt_one_iff.mp hz,Int.cast_zero] at hn
  exact sub_eq_zero.mp hn.symm

variable {X : Type*} [TopologicalSpace X]

def Represents (f : C(X,Circle)) (a : cycles X) : Prop :=
  ∃ (U : Cover X) (G : X → X → ℝ),
    (∀ i p, p ∈ U.sets i → ContinuousAt (G i) p) ∧
    (∀ i p, p ∈ U.sets i → (G i p : Circle) = f p) ∧
    ∀ i j p, p ∈ U.sets i → p ∈ U.sets j → (a.val i j : ℝ) = G i p - G j p

lemma small_branch (f : C(X,Circle)) (x : X) :
    ∃ (U : Set X) (g : X → ℝ), IsOpen U ∧ x ∈ U ∧
      ∀ p ∈ U, ContinuousAt g p ∧ (g p : Circle) = f p ∧ |g p - g x| < 1/4 := by
  obtain ⟨a,_,ha⟩ := AddCircle.eq_coe_Ico (f x)
  obtain ⟨e,he,hcoe⟩ := AddCircle.isLocalHomeomorph_coe (1 : ℝ) a
  have hx : f x ∈ e.target := by
    rw [← ha]
    change ((↑) : ℝ → Circle) a ∈ e.target
    rw [hcoe]
    exact e.map_source he
  let g := e.symm ∘ f
  have hc : ContinuousAt g x := (e.continuousAt_symm hx).comp f.continuous.continuousAt
  have ht : ∀ᶠ p in 𝓝 x, f p ∈ e.target :=
    f.continuous.continuousAt.eventually (e.open_target.eventually_mem hx)
  have hb : ∀ᶠ p in 𝓝 x, |g p - g x| < 1/4 :=
    (hc.sub continuousAt_const).abs.eventually_lt continuousAt_const (by norm_num [g])
  obtain ⟨U,hU,ho,hu⟩ := mem_nhds_iff.mp (ht.and hb)
  refine ⟨U,g,ho,hu,fun p hp => ?_⟩
  obtain ⟨ht',hb'⟩ := hU hp
  refine ⟨(e.continuousAt_symm ht').comp f.continuous.continuousAt,?_,hb'⟩
  change ((↑) : ℝ → Circle) (e.symm (f p)) = f p
  rw [hcoe,e.right_inv ht']

theorem exists_rep (f : C(X,Circle)) : ∃ a : cycles X, Represents f a := by
  choose U G ho hm hG using small_branch f
  let V : Cover X := ⟨U,ho,hm⟩
  have hz (i j p : X) (hi : p ∈ U i) (hj : p ∈ U j) :
      ((G i p - G j p : ℝ) : Circle) = 0 := by
    rw [AddCircle.coe_sub,(hG i p hi).2.1,(hG j p hj).2.1,sub_self]
  have transition (i j : X) : ∃ q : ℚ, ∀ p ∈ U i, p ∈ U j → (q : ℝ) = G i p - G j p := by
    by_cases h : ∃ p, p ∈ U i ∧ p ∈ U j
    · obtain ⟨p,hi,hj⟩ := h
      obtain ⟨n,hn⟩ := integral_of_zero (hz i j p hi hj)
      refine ⟨n,fun y hy hy' => ?_⟩
      rw [Rat.cast_intCast,hn]
      apply close_lifts ((hz i j p hi hj).trans (hz i j y hy hy').symm)
      have h₁ := abs_lt.mp (hG i p hi).2.2
      have h₂ := abs_lt.mp (hG j p hj).2.2
      have h₃ := abs_lt.mp (hG i y hy).2.2
      have h₄ := abs_lt.mp (hG j y hy').2.2
      rw [abs_lt]
      constructor <;> linarith
    · exact ⟨0,fun p hi hj => (h ⟨p,hi,hj⟩).elim⟩
  choose a ha using transition
  have htri : Triangle V.sets a := by
    intro i j k p hi hj hk
    apply Rat.cast_injective (α := ℝ)
    rw [Rat.cast_add,ha i j p hi hj,ha j k p hj hk,ha i k p hi hk,sub_add_sub_cancel]
  exact ⟨⟨a,V,htri⟩,V,G,fun i p hp => (hG i p hp).1,fun i p hp => (hG i p hp).2.1,ha⟩

variable {f g : C(X,Circle)} {a b : cycles X}

lemma Represents.sub (h : Represents f a) (k : Represents g b) :
    Represents (f-g) (a-b) := by
  obtain ⟨U,F,hF,hf,ha⟩ := h
  obtain ⟨V,G,hG,hg,hb⟩ := k
  refine ⟨U.meet V,fun i p => F i p - G i p,
    fun i p hp => (hF i p hp.1).sub (hG i p hp.2),?_,?_⟩
  · intro i p hp
    rw [AddCircle.coe_sub,hf i p hp.1,hg i p hp.2,ContinuousMap.sub_apply]
  · intro i j p hi hj
    change ((a.val i j - b.val i j : ℚ) : ℝ) = _
    rw [Rat.cast_sub,ha i j p hi.1 hj.1,hb i j p hi.2 hj.2,sub_sub_sub_comm]

lemma Represents.add (h : Represents f a) (k : Represents g b) :
    Represents (f+g) (a+b) := by
  obtain ⟨U,F,hF,hf,ha⟩ := h
  obtain ⟨V,G,hG,hg,hb⟩ := k
  refine ⟨U.meet V,fun i p => F i p + G i p,
    fun i p hp => (hF i p hp.1).add (hG i p hp.2),?_,?_⟩
  · intro i p hp
    rw [AddCircle.coe_add,hf i p hp.1,hg i p hp.2,ContinuousMap.add_apply]
  · intro i j p hi hj
    change ((a.val i j + b.val i j : ℚ) : ℝ) = _
    rw [Rat.cast_add,ha i j p hi.1 hj.1,hb i j p hi.2 hj.2,add_sub_add_comm]

end LiuLiuMath.CRC.Suspension.Cech
