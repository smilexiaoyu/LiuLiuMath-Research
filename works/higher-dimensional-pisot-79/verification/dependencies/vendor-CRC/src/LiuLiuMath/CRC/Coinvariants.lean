import LiuLiuMath.CRC.Collars

/-!
# Local rational functions modulo shift coboundaries

Reads uses forward orbit segments. A local function is determined by
a fixed number of symbols on both sides. For a two-sided subshift this
is the usual finite-window description of a locally constant function.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC

structure Coding (A Z : Type*) where
  shift : Z → Z
  symbol : Z → A

namespace Coding
variable {A Z : Type*} (X : Coding A Z)

def Reads : Z → List A → Prop
  | _, [] => True
  | z, i :: w => X.symbol z = i ∧ Reads (X.shift z) w

lemma reads_append (z : Z) (l r : List A) :
    X.Reads z (l ++ r) ↔ X.Reads z l ∧ X.Reads (X.shift^[l.length] z) r := by
  induction l generalizing z with
  | nil => simp [Reads]
  | cons i l ih =>
    rw [List.cons_append,Reads,Reads,ih,List.length_cons,Function.iterate_succ_apply,and_assoc]

def locals : Submodule ℚ (Z → ℚ) where
  carrier := { f | ∃ (k : ℕ) (B : List A × List A → ℚ),
    ∀ z l r p, X.Reads z (l ++ r) → Sees k l r p →
      f (X.shift^[l.length] z) = B p }
  zero_mem' := ⟨0, fun _ => 0, fun _ _ _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨k,B,hB⟩ ⟨m,C,hC⟩
    refine ⟨max k m,fun p => B p + C p,?_⟩
    intro z l r p h hp
    rw [Pi.add_apply,hB z l r p h (hp.shrink (le_max_left ..)),
      hC z l r p h (hp.shrink (le_max_right ..))]
  smul_mem' := by
    rintro a f ⟨k,B,hB⟩
    refine ⟨k,fun p => a • B p,?_⟩
    intro z l r p h hp
    rw [Pi.smul_apply,hB z l r p h hp]

def differences : Submodule ℚ X.locals where
  carrier := { f | ∃ g : X.locals, ∀ z, f.val z = g.val (X.shift z) - g.val z }
  zero_mem' := ⟨0, fun _ => (sub_self _).symm⟩
  add_mem' := by
    rintro f g ⟨u,hu⟩ ⟨v,hv⟩
    refine ⟨u+v,fun z => ?_⟩
    change f.val z + g.val z =
      (u.val (X.shift z) + v.val (X.shift z)) - (u.val z + v.val z)
    rw [hu,hv,add_sub_add_comm]
  smul_mem' := by
    rintro a f ⟨u,hu⟩
    refine ⟨a • u,fun z => ?_⟩
    change a • f.val z = a • u.val (X.shift z) - a • u.val z
    rw [hu,smul_sub]

abbrev Coinvariants := X.locals ⧸ X.differences

def letter : Weight A →ₗ[ℚ] X.locals where
  toFun f := ⟨fun z => f (Finsupp.single (X.symbol z) 1), by
    refine ⟨1,fun p => match p.2 with
      | [] => 0
      | i :: _ => f (Finsupp.single i 1),?_⟩
    rintro z l r ⟨u,v⟩ h ⟨_,hv,_,w,hw⟩
    cases v with
    | nil => simp at hv
    | cons i v =>
      have hr := ((X.reads_append z l r).mp h).2
      change r = (i :: v) ++ w at hw
      rw [hw,List.cons_append,Reads] at hr
      simp only [hr.1]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def letterClass : Weight A →ₗ[ℚ] X.Coinvariants :=
  X.differences.mkQ.comp X.letter

lemma telescope (f : Weight A) (g : Z → ℚ)
    (h : ∀ z, f (Finsupp.single (X.symbol z) 1) = g (X.shift z) - g z)
    (z : Z) (w : List A) (hw : X.Reads z w) :
    f (pop w) = g (X.shift^[w.length] z) - g z := by
  induction w generalizing z with
  | nil => simp [pop]
  | cons i w ih =>
    obtain ⟨rfl,hw⟩ := hw
    rw [pop,map_add,h,ih _ hw,List.length_cons,Function.iterate_succ_apply,add_comm,
      sub_add_sub_cancel]

/-- Every legal finite word occurs in a forward orbit segment. -/
def Realizes (σ : A → List A) : Prop := ∀ w, Legal σ w → ∃ z, X.Reads z w

lemma kernel {σ : A → List A} (hr : X.Realizes σ) :
    X.letterClass.ker ≤ boundaries σ := by
  intro f hf
  have he : X.differences.mkQ (X.letter f) = 0 := hf
  obtain ⟨g,hg⟩ := (Submodule.Quotient.mk_eq_zero X.differences).mp he
  obtain ⟨k,B,hB⟩ := g.property
  refine ⟨k,B,?_⟩
  intro l w r hl p q hp hq
  obtain ⟨z,hz⟩ := hr _ hl
  have hz' : X.Reads z (l ++ (w ++ r)) := by rwa [← List.append_assoc]
  have hw := ((X.reads_append _ _ _).mp ((X.reads_append _ _ _).mp hz').2).1
  have h₁ := hB z l (w ++ r) p hz' hp
  have h₂ := hB z (l ++ w) r q hz hq
  rw [List.length_append,add_comm,Function.iterate_add_apply] at h₂
  rw [X.telescope f g.val hg _ w hw,h₁,h₂]

theorem letter_dimension [Finite A] [Module.Finite ℚ X.Coinvariants]
    {σ : A → List A} (hr : X.Realizes σ) :
    Module.finrank ℚ (LetterClasses σ) ≤ Module.finrank ℚ X.Coinvariants := by
  let e : (A → ℚ) ≃ₗ[ℚ] Weight A := Finsupp.basisSingleOne.constr ℚ
  let : Module.Finite ℚ (Weight A) := Module.Finite.equiv e
  have h₁ := (boundaries σ).finrank_quotient_add_finrank
  have h₂ := X.letterClass.finrank_range_add_finrank_ker
  have h₃ := Submodule.finrank_mono (X.kernel hr)
  have h₄ := X.letterClass.range.finrank_le
  unfold LetterClasses
  omega

end Coding
end LiuLiuMath.CRC
