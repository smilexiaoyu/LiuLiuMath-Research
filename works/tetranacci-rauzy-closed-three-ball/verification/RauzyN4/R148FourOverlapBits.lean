import RauzyN4.R148CubicalLabelClosure

/-! Four simultaneous thresholds of finite bit sets, computed in one pass. -/
namespace RauzyN4.R148FourOverlapBits
set_option autoImplicit false
set_option Elab.async false

structure Tally where
  one : ℕ
  two : ℕ
  three : ℕ
  four : ℕ

def insert (a : ℕ) (t : Tally) : Tally :=
  ⟨t.one ||| a,t.two ||| (a &&& t.one),t.three ||| (a &&& t.two),t.four ||| (a &&& t.three)⟩

noncomputable def tally : List ℕ → Tally
  | [] => ⟨0,0,0,0⟩
  | a::r => insert a (tally r)

def count (L : List ℕ) (n : ℕ) : ℕ := (L.filter (fun a=>a.testBit n)).length

private theorem and_true (a b : Bool) : (a&&b)=true ↔ a=true ∧ b=true := by cases a <;> cases b <;> decide
private theorem or_true (a b : Bool) : (a||b)=true ↔ a=true ∨ b=true := by cases a <;> cases b <;> decide

theorem sufficient (L : List ℕ) (n : ℕ) :
    ((tally L).one.testBit n=true ↔ 1≤count L n) ∧
    ((tally L).two.testBit n=true ↔ 2≤count L n) ∧
    ((tally L).three.testBit n=true ↔ 3≤count L n) ∧
    ((tally L).four.testBit n=true ↔ 4≤count L n) := by
  induction L with
  | nil => simp [tally,count]
  | cons a L ih =>
    obtain ⟨h1,h2,h3,h4⟩ := ih
    simp only [tally,insert,Nat.testBit_lor,Nat.testBit_land,or_true,and_true,h1,h2,h3,h4]
    cases he : a.testBit n
    · have hh : count (a::L) n=count L n := by simp [count,he]
      simp [hh]
    · have hh : count (a::L) n=count L n+1 := by simp [count,he]
      simp [hh] <;> omega

end RauzyN4.R148FourOverlapBits
