import LiuLiuMath.CRC.ColoursLengths

/-!
# Literal local coincidence and the fixed-time quotient

At a regular time equality of colours means that the two inflated words
have a common placed letter on an open neighbourhood of the scaled time.
At arbitrary times the common placed letter still persists to the right.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Filter Topology
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {t : ℝ}

/-- Actual finite words obtained by iterating geometric substitution. -/
def descendants (G : Geometry L A) (p : L × A) : ℕ → L × List A
  | 0 => (p.1,[p.2])
  | n+1 => (G.B (descendants G p n).1, (descendants G p n).2.flatMap G.σ)

def Crossing (G : Geometry L A) (p : L × A) (n : ℕ) (t : ℝ) (k : L × A) : Prop :=
  G.Hit (G.descendants p n).1 (G.descendants p n).2 (G.ρ ^ n * t) k

def Local (G : Geometry L A) (t : ℝ) (p q : L × A) : Prop :=
  ∃ n k, ∀ᶠ y in 𝓝 t, G.Crossing p n y k ∧ G.Crossing q n y k

lemma Mark.descendant_hit (a : G.Mark) (n : ℕ) :
    G.Crossing a.tile n a.time (Mark.step^[n] a).tile := by
  unfold Crossing
  rw [← Mark.time_iterate]
  induction n with
  | zero => exact ⟨[],[],rfl,by simp [descendants,total],a.covers⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',descendants]
    exact ih.expand

lemma Crossing.unique {p : L × A} {n : ℕ} {k k' : L × A}
    (h : G.Crossing p n t k) (h' : G.Crossing p n t k') : k = k' := Hit.unique h h'

lemma Crossing.later {p k : L × A} {n : ℕ} {y : ℝ} (h : G.Crossing p n t k)
    (hl : t ≤ y) (hr : y < G.len (k.1 + G.ℓ k.2) / G.ρ ^ n) :
    G.Crossing p n y k := by
  have hp := pow_pos G.positive n
  apply Hit.later h (mul_le_mul_of_nonneg_left hl hp.le)
  rw [mul_comm]
  exact (lt_div_iff₀ hp).mp hr

lemma Crossing.near {p k : L × A} {n : ℕ} (h : G.Crossing p n t k) (ht : G.Regular t) :
    ∀ᶠ y in 𝓝 t, G.Crossing p n y k := by
  have hp := pow_pos G.positive n
  have hc := Hit.covers h
  have hl : G.len k.1 / G.ρ ^ n < t := (div_lt_iff₀ hp).mpr
    (by rw [mul_comm]; exact lt_of_le_of_ne hc.1 (ht n _).symm)
  have hr : t < G.len (k.1 + G.ℓ k.2) / G.ρ ^ n :=
    (lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact hc.2)
  filter_upwards [Ioo_mem_nhds hl hr] with y hy
  obtain ⟨u,v,he,hx,_⟩ := h
  refine ⟨u,v,he,hx,?_,?_⟩
  · rw [mul_comm]; exact ((div_lt_iff₀ hp).mp hy.1).le
  · rw [mul_comm]; exact (lt_div_iff₀ hp).mp hy.2

lemma colour_eq_iff_crossing {a b : G.Mark} (ht : a.time = b.time) :
    colour a = colour b ↔ ∃ n k,
      G.Crossing a.tile n a.time k ∧ G.Crossing b.tile n a.time k := by
  rw [colour_eq]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,_,a.descendant_hit n,by rw [ht,hn]; exact b.descendant_hit n⟩
  · rintro ⟨n,k,ha,hb⟩
    rw [ht] at hb
    refine ⟨n,Mark.ext ?_ (((a.descendant_hit n).unique ha).trans
      (hb.unique (b.descendant_hit n)))⟩
    rw [Mark.time_iterate,Mark.time_iterate,ht]

theorem colour_eq_iff_local {a b : G.Mark} (ht : a.time = b.time) (hr : G.Regular a.time) :
    colour a = colour b ↔ G.Local a.time a.tile b.tile := by
  rw [colour_eq_iff_crossing ht]
  constructor
  · rintro ⟨n,k,ha,hb⟩
    exact ⟨n,k,(ha.near hr).and (hb.near hr)⟩
  · rintro ⟨n,k,h⟩
    exact ⟨n,k,h.self_of_nhds⟩

abbrev At (G : Geometry L A) (t : ℝ) := {p : L × A // G.Covers t p}

def markAt (p : G.At t) : G.Mark := ⟨t,p.val,p.property⟩

/-- The defining relation here mentions only literal word crossings in
a neighbourhood, without referring to the quotient of marked tiles. -/
def localSetoid (hr : G.Regular t) : Setoid (G.At t) where
  r p q := G.Local t p.val q.val
  iseqv := by
    have e (p q : G.At t) : G.Local t p.val q.val ↔ colour (markAt p) = colour (markAt q) :=
      (colour_eq_iff_local (a := markAt p) (b := markAt q) rfl hr).symm
    exact ⟨fun p => (e p p).mpr rfl,fun {p q} h => (e q p).mpr ((e p q).mp h).symm,
      fun {p q r} h h' => (e p r).mpr (((e p q).mp h).trans ((e q r).mp h'))⟩

def localMap (hr : G.Regular t) : Quotient (localSetoid hr) → G.Fibre t :=
  Quotient.lift (fun p => ⟨colour (markAt p),rfl⟩)
    (fun p q h => Subtype.ext ((colour_eq_iff_local (a := markAt p) (b := markAt q)
      rfl hr).mpr h))

/-- The global colour fibre at each regular time is the actual local
eventual-coincidence quotient of all tiles covering that time. -/
def localEquiv (hr : G.Regular t) : Quotient (localSetoid hr) ≃ G.Fibre t :=
  Equiv.ofBijective (localMap hr) (by
    constructor
    · intro x y
      obtain ⟨p,rfl⟩ := Quotient.exists_rep x
      obtain ⟨q,rfl⟩ := Quotient.exists_rep y
      intro h
      apply Quotient.sound
      exact (colour_eq_iff_local (a := markAt p) (b := markAt q) rfl hr).mp
        (congrArg Subtype.val h)
    · intro q
      obtain ⟨a,ha⟩ := q.val.represented
      have ht : a.time = t := (congrArg Colour.time ha).trans q.property
      let p : G.At t := ⟨a.tile,ht ▸ a.covers⟩
      have he : markAt p = a := Mark.ext ht.symm rfl
      exact ⟨Quotient.mk _ p,Subtype.ext ((congrArg colour he).trans ha)⟩)

theorem local_card (hr : G.Regular t) :
    Nat.card (Quotient (localSetoid hr)) = Nat.card (G.Fibre t) :=
  Nat.card_congr (localEquiv hr)

end LiuLiuMath.CRC.Geometry
