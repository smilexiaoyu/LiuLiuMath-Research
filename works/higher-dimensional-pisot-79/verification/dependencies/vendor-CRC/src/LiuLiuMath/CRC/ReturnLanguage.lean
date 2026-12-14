import LiuLiuMath.CRC.ReturnSplit

/-! # Recognition of whole blocks of return words -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open List
variable {A : Type} {S : RealSubstitution A} {a : A}

lemma parse_prefix (x y : List (S.Returns a))
    (h : x.flatMap decode ++ [a] <+: y.flatMap decode ++ [a]) : x <+: y := by
  induction x generalizing y with
  | nil => exact nil_prefix
  | cons i x ih =>
    cases y with
    | nil =>
      have e := h.length_le
      simp [decode] at e
    | cons j y =>
      obtain ⟨w,hw⟩ := starts_mark x
      obtain ⟨v,hv⟩ := starts_mark y
      obtain ⟨p,hp⟩ := h
      rw [flatMap_cons,flatMap_cons,append_assoc (decode i),append_assoc (decode j),
        append_assoc (decode i)] at hp
      have e := hp
      rw [hw,hv,cons_append,decode,decode,cons_append,cons_append] at e
      have hij : i = j := Subtype.ext (same_gap i.property.1 j.property.1 (cons.inj e).2)
      subst j
      have e' := List.append_cancel_left hp
      obtain ⟨p',h'⟩ := ih y ⟨p,e'⟩
      exact ⟨p',by rw [cons_append,h']⟩

lemma parse_infix (x y : List (S.Returns a))
    (h : x.flatMap decode ++ [a] <:+: y.flatMap decode ++ [a]) : x <:+: y := by
  induction y with
  | nil =>
    have e := h.length_le
    cases x with
    | nil => exact infix_rfl
    | cons i w => simp [decode] at e
  | cons j y ih =>
    obtain ⟨v,hv⟩ := starts_mark x
    rw [hv,flatMap_cons,decode,append_assoc,cons_append] at h
    rcases infix_cons_iff.mp h with h|h
    · apply IsPrefix.isInfix
      apply parse_prefix
      rwa [hv,flatMap_cons,decode,append_assoc,cons_append]
    · apply infix_cons
      apply ih
      rw [hv]
      exact skip_gap j.property.1 h

lemma decode_infix {x y : List (S.Returns a)} (h : x <:+: y) :
    x.flatMap decode ++ [a] <:+: y.flatMap decode ++ [a] := by
  obtain ⟨p,q,rfl⟩ := h
  obtain ⟨r,hr⟩ := starts_mark q
  refine ⟨p.flatMap decode,r,?_⟩
  simp only [flatMap_append,append_assoc,hr]
  simp

lemma flat_infix {u v : List A} (h : u <:+: v) {B : Type} (f : A → List B) :
    u.flatMap f <:+: v.flatMap f := by
  obtain ⟨l,r,rfl⟩ := h
  exact ⟨l.flatMap f,r.flatMap f,by simp⟩

end LiuLiuMath.CRC.RealSubstitution
