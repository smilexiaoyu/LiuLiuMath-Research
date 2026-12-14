import LiuLiuMath.CRC.Levels

/-!
# Pointed tiles and local descendants

The inputs are metric substitution data only. A mark records a real time
and an actual covering tile (lattice start, letter). The word lookup uses
half-open intervals, including at every internal subdivision boundary.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC

structure Geometry (L A : Type*) [AddCommGroup L] where
  len : L →+ ℝ
  faithful : Function.Injective len
  B : L →+ L
  ρ : ℝ
  positive : 0 < ρ
  scale : ∀ x, len (B x) = ρ * len x
  ℓ : A → L
  gen : AddSubgroup.closure (Set.range ℓ) = ⊤
  pos : ∀ i, 0 < len (ℓ i)
  σ : A → List A
  lengths : ∀ i, total ℓ (σ i) = B (ℓ i)

namespace Geometry
variable {L A : Type*} [AddCommGroup L] (G : Geometry L A)

def Covers (t : ℝ) (p : L × A) : Prop :=
  G.len p.1 ≤ t ∧ t < G.len (p.1 + G.ℓ p.2)

def Inside (x : L) (w : List A) (t : ℝ) : Prop :=
  G.len x ≤ t ∧ t < G.len (x + total G.ℓ w)

def Hit (x : L) (w : List A) (t : ℝ) (p : L × A) : Prop :=
  ∃ u v : List A, w = u ++ (p.2 :: v) ∧ x + total G.ℓ u = p.1 ∧ G.Covers t p

variable {G} {x : L} {w : List A} {t : ℝ} {p q : L × A}

lemma Hit.covers (h : G.Hit x w t p) : G.Covers t p := by
  obtain ⟨_,_,_,_,hp⟩ := h
  exact hp

lemma hit_cons (i : A) :
    G.Hit x (i :: w) t p ↔ (p = (x,i) ∧ G.Covers t p) ∨ G.Hit (x + G.ℓ i) w t p := by
  constructor
  · rintro ⟨u,v,he,hx,hp⟩
    cases u with
    | nil =>
      simp only [List.nil_append,List.cons.injEq] at he
      rw [total, add_zero] at hx
      exact Or.inl ⟨Prod.ext hx.symm he.1.symm, hp⟩
    | cons j u =>
      rw [List.cons_append,List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      rw [total, ← add_assoc] at hx
      exact Or.inr ⟨u,v,he,hx,hp⟩
  · rintro (⟨rfl,hp⟩ | ⟨u,v,he,hx,hp⟩)
    · exact ⟨[],w,rfl,by simp [total],hp⟩
    · exact ⟨i::u,v,by rw [List.cons_append,he],by rw [total,← add_assoc,hx],hp⟩

lemma no_hit_nil : ¬ G.Hit x [] t p := by
  rintro ⟨u,v,he,_⟩
  cases u <;> cases he

lemma Hit.inside (h : G.Hit x w t p) : G.Inside x w t := by
  induction w generalizing x with
  | nil => exact False.elim (no_hit_nil h)
  | cons i w ih =>
    have hn : 0 ≤ G.len (total G.ℓ w) := by
      clear h ih
      induction w with
      | nil => simp [total]
      | cons j w hj => rw [total,map_add]; exact add_nonneg (G.pos j).le hj
    unfold Inside
    rw [total, ← add_assoc, map_add G.len (x + G.ℓ i)]
    rcases (hit_cons i).mp h with ⟨rfl,hp⟩ | hw
    · exact ⟨hp.1,hp.2.trans_le (le_add_of_nonneg_right hn)⟩
    · obtain ⟨hl,hr⟩ := ih hw
      rw [map_add] at hr hl
      exact ⟨by linarith [G.pos i],hr⟩

lemma Hit.unique (hp : G.Hit x w t p) (hq : G.Hit x w t q) : p = q := by
  induction w generalizing x with
  | nil => exact False.elim (no_hit_nil hp)
  | cons i w ih =>
    rcases (hit_cons i).mp hp with ⟨rfl,hp⟩ | hp <;>
      rcases (hit_cons i).mp hq with ⟨rfl,hq⟩ | hq
    · rfl
    · exact False.elim (hp.2.not_ge hq.inside.1)
    · exact False.elim (hq.2.not_ge hp.inside.1)
    · exact ih hp hq

lemma Inside.exists_hit (h : G.Inside x w t) : ∃ p, G.Hit x w t p := by
  induction w generalizing x with
  | nil =>
    simp only [Inside,total,add_zero] at h
    exact False.elim (h.2.not_ge h.1)
  | cons i w ih =>
    rcases lt_or_ge t (G.len (x + G.ℓ i)) with ht | ht
    · exact ⟨(x,i),(hit_cons i).mpr (Or.inl ⟨rfl,h.1,ht⟩)⟩
    · obtain ⟨p,hp⟩ := ih (x := x + G.ℓ i) ⟨ht,by rw [add_assoc]; exact h.2⟩
      exact ⟨p,(hit_cons i).mpr (Or.inr hp)⟩

lemma Covers.move (h : G.Covers t p) (v : L) :
    G.Covers (G.len v + t) (v + p.1,p.2) := by
  simp only [Covers,add_assoc,map_add]
  exact ⟨add_le_add_right h.1 _,add_lt_add_right (by simpa only [map_add] using h.2) _⟩

lemma Hit.move (h : G.Hit x w t p) (v : L) :
    G.Hit (v + x) w (G.len v + t) (v + p.1,p.2) := by
  obtain ⟨u,y,he,hx,hp⟩ := h
  exact ⟨u,y,he,by rw [add_assoc,hx],hp.move v⟩

lemma inside_substitution :
    G.Inside (G.B p.1) (G.σ p.2) (G.ρ * t) ↔ G.Covers t p := by
  rw [Inside,G.lengths,← map_add,G.scale,G.scale,Covers,
    mul_le_mul_iff_right₀ G.positive,mul_lt_mul_iff_right₀ G.positive]

/-- All marked placed tiles, before imposing any restriction on times. -/
@[ext] structure Mark (G : Geometry L A) where
  time : ℝ
  tile : L × A
  covers : G.Covers time tile

namespace Mark

def move (v : L) (a : G.Mark) : G.Mark :=
  ⟨G.len v + a.time,(v + a.tile.1,a.tile.2),a.covers.move v⟩

instance : AddAction L G.Mark where
  vadd := move
  zero_vadd a := by
    change move 0 a = a
    ext <;> simp [move]
  add_vadd v w a := by
    change move (v+w) a = move v (move w a)
    ext <;> simp [move,add_assoc]

lemma time_move (v : L) (a : G.Mark) : (v +ᵥ a).time = G.len v + a.time := rfl

lemma child_exists (a : G.Mark) :
    ∃ p, G.Hit (G.B a.tile.1) (G.σ a.tile.2) (G.ρ * a.time) p :=
  (inside_substitution.mpr a.covers).exists_hit

def step (a : G.Mark) : G.Mark :=
  ⟨G.ρ * a.time, a.child_exists.choose, a.child_exists.choose_spec.covers⟩

lemma step_hit (a : G.Mark) :
    G.Hit (G.B a.tile.1) (G.σ a.tile.2) (G.ρ * a.time) a.step.tile :=
  a.child_exists.choose_spec

lemma step_move (v : L) (a : G.Mark) : (v +ᵥ a).step = G.B v +ᵥ a.step := by
  have he : G.ρ * (G.len v + a.time) = G.len (G.B v) + G.ρ * a.time := by
    rw [G.scale,mul_add]
  apply Mark.ext he
  apply (step_hit (v +ᵥ a)).unique
  change G.Hit (G.B (v+a.tile.1)) (G.σ a.tile.2) (G.ρ * (G.len v + a.time))
    (G.B v + a.step.tile.1,a.step.tile.2)
  rw [map_add,he]
  exact a.step_hit.move _

lemma iterate_move (n : ℕ) (v : L) (a : G.Mark) :
    step^[n] (v +ᵥ a) = (G.B : L → L)^[n] v +ᵥ step^[n] a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',ih,step_move,
      Function.iterate_succ_apply',Function.iterate_succ_apply']

lemma time_iterate (n : ℕ) (a : G.Mark) : (step^[n] a).time = G.ρ ^ n * a.time := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,← ih]
    rfl

end Mark
end Geometry
end LiuLiuMath.CRC
