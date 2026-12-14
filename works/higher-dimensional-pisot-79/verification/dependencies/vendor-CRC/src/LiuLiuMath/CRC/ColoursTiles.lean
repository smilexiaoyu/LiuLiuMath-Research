import LiuLiuMath.CRC.ColoursClasses

/-!
# Indicator labels and the geometric Tiles instance

The observation of a placed letter tests membership in its actual local
class. On a word exactly the covering letter can contribute. Its class
is the forward image of the parent's class for a substituted word.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c : ℕ}

lemma total_nonneg (G : Geometry L A) (w : List A) : 0 ≤ G.len (total G.ℓ w) := by
  induction w with
  | nil => simp [total]
  | cons i w ih => rw [total,map_add]; exact add_nonneg (G.pos i).le ih

namespace Generic
variable {H : G.Generic c}

namespace Obs

def Represents (q : H.Obs) (p : L × A) : Prop :=
  ∃ a : G.Mark, a.tile = p ∧ colour a = q.val

variable {q : H.Obs} {p : L × A}

lemma Represents.covers (h : q.Represents p) : G.Covers q.time p := by
  obtain ⟨a,rfl,ha⟩ := h
  rw [time,← ha]
  exact a.covers

lemma Represents.move (h : q.Represents p) (v : L) :
    (v +ᵥ q).Represents (v + p.1,p.2) := by
  obtain ⟨a,rfl,ha⟩ := h
  exact ⟨v +ᵥ a,rfl,by rw [← Colour.move_colour,ha,val_move]⟩

lemma represents_iff (a : G.Mark) (ht : a.time = q.time) :
    q.Represents a.tile ↔ colour a = q.val := by
  refine ⟨?_,fun h => ⟨a,rfl,h⟩⟩
  rintro ⟨b,hb,he⟩
  have ht' : b.time = q.time := congrArg Colour.time he
  rw [← Mark.ext (ht'.trans ht.symm) hb]
  exact he

open Classical in
def indicator (q : H.Obs) (p : L × A) : ℤ := if q.Represents p then 1 else 0

lemma indicator_of_not_covers (hn : ¬ G.Covers q.time p) : q.indicator p = 0 := by
  rw [indicator,ite_eq_right (fun h => hn h.covers)]

lemma indicator_move (q : H.Obs) (x : L) (i : A) :
    ((-x) +ᵥ q).indicator (0,i) = q.indicator (x,i) := by
  have he : ((-x) +ᵥ q).Represents (0,i) ↔ q.Represents (x,i) := by
    constructor
    · intro h
      simpa only [vadd_neg_vadd,add_zero] using h.move x
    · intro h
      simpa only [neg_add_cancel] using h.move (-x)
  unfold indicator
  split <;> split <;> first | rfl | tauto

lemma indicator_step (q : H.Obs) (a : G.Mark) (ht : a.time = q.down.time) :
    q.down.indicator a.tile = q.indicator a.step.tile := by
  have hs : a.step.time = q.time := by
    change G.ρ * a.time = _
    rw [ht,q.reduce]
  have he : q.down.Represents a.tile ↔ q.Represents a.step.tile := by
    rw [represents_iff a ht,represents_iff a.step hs,← Colour.up_colour,
      ← Colour.up_injective.eq_iff (a := colour a) (b := q.down.val)]
    have hq : q.down.val.up = q.val := congrArg Obs.val q.up_down
    rw [hq]
  unfold indicator
  split <;> split <;> first | rfl | tauto

end Obs

variable (H)

def label (i : A) (q : H.Obs) : ℤ := q.indicator (0,i)

lemma support (i : A) (q : H.Obs) (h : q.time < 0 ∨ G.len (G.ℓ i) ≤ q.time) :
    H.label i q = 0 := by
  apply Obs.indicator_of_not_covers
  simp only [Covers,map_zero,zero_add]
  rintro ⟨hl,hr⟩
  exact h.elim hl.not_gt hr.not_ge

def eval (x : L) (w : List A) (q : H.Obs) : ℤ :=
  (X x • word G.ℓ (tile G.ℓ H.label) w).2 q

lemma eval_cons (x : L) (i : A) (w : List A) (q : H.Obs) :
    H.eval x (i::w) q = q.indicator (x,i) + H.eval (x + G.ℓ i) w q := by
  rw [eval,word,smul_add,← mul_smul,← X_add,Prod.snd_add,Pi.add_apply,
    Prod.smul_snd,X_act]
  exact congrArg (· + H.eval (x + G.ℓ i) w q) (q.indicator_move x i)

lemma eval_outside (x : L) (w : List A) (q : H.Obs) (h : ¬ G.Inside x w q.time) :
    H.eval x w q = 0 := by
  induction w generalizing x with
  | nil => simp [eval,word]
  | cons i w ih =>
    rw [eval_cons,Obs.indicator_of_not_covers,zero_add]
    · apply ih
      intro hw
      obtain ⟨hl,hr⟩ := hw
      rw [map_add] at hl
      exact h ⟨by linarith [G.pos i], by rw [total,← add_assoc]; exact hr⟩
    · intro hp
      apply h
      refine ⟨hp.1,?_⟩
      rw [total,← add_assoc,map_add G.len (x + G.ℓ i)]
      exact hp.2.trans_le (le_add_of_nonneg_right (G.total_nonneg w))

lemma eval_hit {x : L} {w : List A} {p : L × A} (q : H.Obs)
    (h : G.Hit x w q.time p) : H.eval x w q = q.indicator p := by
  induction w generalizing x with
  | nil => exact False.elim (no_hit_nil h)
  | cons i w ih =>
    rw [eval_cons]
    rcases (hit_cons i).mp h with ⟨rfl,hp⟩ | hw
    · rw [eval_outside _ _ _ _ (fun ht => hp.2.not_ge ht.1),add_zero]
    · rw [Obs.indicator_of_not_covers (fun hp => hp.2.not_ge hw.inside.1),zero_add,ih hw]

theorem refineTile (i : A) :
    H.label i ∘ Obs.down = (word G.ℓ (tile G.ℓ H.label) (G.σ i)).2 := by
  funext q
  have he : (word G.ℓ (tile G.ℓ H.label) (G.σ i)).2 q = H.eval 0 (G.σ i) q := by
    rw [eval,X_zero,one_smul]
  rw [Function.comp_apply,he]
  by_cases h : G.Covers q.down.time (0,i)
  · let a : G.Mark := ⟨q.down.time,(0,i),h⟩
    have hh : G.Hit 0 (G.σ i) q.time a.step.tile := by
      have hh := a.step_hit
      change G.Hit (G.B 0) (G.σ i) (G.ρ * q.down.time) a.step.tile at hh
      rwa [map_zero,q.reduce] at hh
    rw [H.eval_hit q hh]
    exact q.indicator_step a rfl
  · have hn : ¬ G.Inside 0 (G.σ i) q.time := by
      have hi := (inside_substitution (p := ((0 : L),i)) (G := G) (t := q.down.time)).not.mpr h
      simpa only [map_zero,q.reduce] using hi
    rw [label,Obs.indicator_of_not_covers h,H.eval_outside _ _ q hn]

/-- All geometric fields, including the two observation identities, are
constructed from the substitution and generic class count. -/
def tiles : Tiles L H.Obs A where
  D := H.axis
  B := G.B
  ρ := G.ρ
  positive := G.positive
  scale := G.scale
  down := Obs.down
  cov := Obs.cov
  reduce := Obs.reduce
  ℓ := G.ℓ
  gen := G.gen
  pos := G.pos
  σ := G.σ
  lengths := G.lengths
  label := H.label
  support := H.support
  refineTile := H.refineTile

theorem row_hit {x : L} {w : List A} {p : L × A} (q : H.Obs)
    (h : G.Hit x w q.time p) : (H.tiles.row x w).2 q = q.indicator p :=
  H.eval_hit q h

end Generic
end LiuLiuMath.CRC.Geometry
