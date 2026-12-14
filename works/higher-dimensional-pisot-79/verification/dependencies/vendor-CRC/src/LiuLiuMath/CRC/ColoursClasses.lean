import LiuLiuMath.CRC.Colours
import LiuLiuMath.CRC.Comparison
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Local eventual coincidence and the generic observation space

A colour is a quotient of marked placed tiles. Two marks represent the
same colour when some common generation gives literally the same mark.
The forward map is injective on the whole quotient. Equal finite cardinality
of the generic fibres gives its inverse there, even for non-surjective B.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Filter
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A}

namespace Mark

def Coincide (a b : G.Mark) : Prop := ∃ n : ℕ, step^[n] a = step^[n] b

lemma Coincide.eventually {a b : G.Mark} (h : a.Coincide b) :
    ∀ᶠ n in atTop, step^[n] a = step^[n] b := by
  obtain ⟨k,hk⟩ := h
  filter_upwards [eventually_ge_atTop k] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm,Function.iterate_add_apply,Function.iterate_add_apply,hk]

lemma Coincide.time_eq {a b : G.Mark} (h : a.Coincide b) : a.time = b.time := by
  obtain ⟨n,hn⟩ := h
  exact mul_left_cancel₀ (pow_ne_zero n G.positive.ne')
    ((time_iterate n a).symm.trans ((congrArg Mark.time hn).trans (time_iterate n b)))

lemma Coincide.move {a b : G.Mark} (h : a.Coincide b) (v : L) :
    (v +ᵥ a).Coincide (v +ᵥ b) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [iterate_move,iterate_move,hn]⟩

lemma step_iff (a b : G.Mark) : a.step.Coincide b.step ↔ a.Coincide b := by
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n+1,hn⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by rw [← Function.iterate_succ_apply,← Function.iterate_succ_apply,
      Function.iterate_succ_apply',Function.iterate_succ_apply',hn]⟩

end Mark

def coincidence (G : Geometry L A) : Setoid G.Mark where
  r := Mark.Coincide
  iseqv := {
    refl := fun _ => ⟨0,rfl⟩
    symm := fun ⟨n,h⟩ => ⟨n,h.symm⟩
    trans := by
      intro a b d hab hbd
      obtain ⟨n,hn,hn'⟩ := (hab.eventually.and hbd.eventually).exists
      exact ⟨n,hn.trans hn'⟩ }

def Colour (G : Geometry L A) := Quotient G.coincidence

def colour (a : G.Mark) : G.Colour := Quotient.mk G.coincidence a

lemma colour_eq {a b : G.Mark} : colour a = colour b ↔ a.Coincide b :=
  ⟨Quotient.exact, @Quotient.sound _ G.coincidence a b⟩

namespace Colour

lemma represented (q : G.Colour) : ∃ a : G.Mark, colour a = q := Quotient.exists_rep q

def time : G.Colour → ℝ :=
  Quotient.lift Mark.time (fun _ _ h => Mark.Coincide.time_eq h)

def move (v : L) : G.Colour → G.Colour :=
  Quotient.map (fun a : G.Mark => v +ᵥ a) (fun _ _ h => Mark.Coincide.move h v)

instance : AddAction L G.Colour where
  vadd := move
  zero_vadd q := by
    obtain ⟨a,rfl⟩ := q.represented
    change colour ((0 : L) +ᵥ a) = colour a
    rw [zero_vadd]
  add_vadd v w q := by
    obtain ⟨a,rfl⟩ := q.represented
    change colour ((v+w) +ᵥ a) = colour (v +ᵥ w +ᵥ a)
    rw [add_vadd]

lemma move_colour (v : L) (a : G.Mark) : v +ᵥ colour a = colour (v +ᵥ a) := rfl

lemma time_move (v : L) (q : G.Colour) : (v +ᵥ q).time = G.len v + q.time := by
  obtain ⟨a,rfl⟩ := q.represented
  rfl

def up : G.Colour → G.Colour :=
  Quotient.map Mark.step (fun a b h => (Mark.step_iff a b).mpr h)

lemma up_colour (a : G.Mark) : (colour a).up = colour a.step := rfl

lemma up_injective : Function.Injective (up (G := G)) := by
  intro p q
  obtain ⟨a,rfl⟩ := p.represented
  obtain ⟨b,rfl⟩ := q.represented
  rw [up_colour,up_colour,colour_eq,colour_eq,Mark.step_iff]
  exact id

lemma up_move (v : L) (q : G.Colour) : (v +ᵥ q).up = G.B v +ᵥ q.up := by
  obtain ⟨a,rfl⟩ := q.represented
  rw [move_colour,up_colour,Mark.step_move,up_colour,move_colour]

lemma time_up (q : G.Colour) : q.up.time = G.ρ * q.time := by
  obtain ⟨a,rfl⟩ := q.represented
  rfl

end Colour

abbrev Fibre (G : Geometry L A) (t : ℝ) := {q : G.Colour // q.time = t}

/-- Generic times and the cardinality input from the separate dynamical step. -/
structure Generic (G : Geometry L A) (c : ℕ) where
  good : Set ℝ
  dense : Dense good
  shift : ∀ (v : L) {t}, t ∈ good → G.len v + t ∈ good
  dilate : ∀ t, G.ρ * t ∈ good ↔ t ∈ good
  pos : 0 < c
  count : ∀ t ∈ good, Nat.card (G.Fibre t) = c

namespace Generic
variable {c : ℕ} (H : G.Generic c)

def code {t : ℝ} (ht : t ∈ H.good) : G.Fibre t ≃ Fin c :=
  (Nat.equivFinOfCardPos (by rw [H.count t ht]; exact H.pos.ne')).trans
    (finCongr (H.count t ht))

def forward (t : ℝ) : G.Fibre t → G.Fibre (G.ρ * t) :=
  fun q => ⟨q.val.up,by rw [Colour.time_up,q.property]⟩

lemma forward_bijective {t : ℝ} (ht : t ∈ H.good) :
    Function.Bijective (forward (G := G) t) := by
  have hi : Function.Injective (forward (G := G) t) :=
    fun _ _ h => Subtype.ext (Colour.up_injective (congrArg Subtype.val h))
  let e := H.code ht
  let d := H.code ((H.dilate t).mpr ht)
  have inj : Function.Injective (d ∘ forward t ∘ e.symm) :=
    d.injective.comp (hi.comp e.symm.injective)
  refine ⟨hi,fun q => ?_⟩
  obtain ⟨i,hi'⟩ := Finite.surjective_of_injective inj (d q)
  exact ⟨e.symm i,d.injective hi'⟩

@[ext] structure Obs (H : G.Generic c) where
  val : G.Colour
  good : val.time ∈ H.good

namespace Obs
variable {H}

def time (q : H.Obs) := q.val.time

def move (v : L) (q : H.Obs) : H.Obs :=
  ⟨v +ᵥ q.val,by rw [Colour.time_move]; exact H.shift v q.good⟩

instance : AddAction L H.Obs where
  vadd := move
  zero_vadd q := Obs.ext (zero_vadd L q.val)
  add_vadd v w q := Obs.ext (add_vadd v w q.val)

lemma val_move (v : L) (q : H.Obs) : (v +ᵥ q).val = v +ᵥ q.val := rfl

lemma time_move (v : L) (q : H.Obs) : (v +ᵥ q).time = G.len v + q.time :=
  Colour.time_move v q.val

def up (q : H.Obs) : H.Obs :=
  ⟨q.val.up, by rw [Colour.time_up]; exact (H.dilate _).mpr q.good⟩

lemma up_bijective : Function.Bijective (up (H := H)) := by
  refine ⟨fun _ _ h => Obs.ext (Colour.up_injective (congrArg Obs.val h)),?_⟩
  intro q
  let t := q.time / G.ρ
  have he : G.ρ * t = q.time := mul_div_cancel₀ _ G.positive.ne'
  have ht : t ∈ H.good := (H.dilate t).mp (he.symm ▸ q.good : G.ρ * t ∈ H.good)
  obtain ⟨p,hp⟩ := (H.forward_bijective ht).2 ⟨q.val,he.symm⟩
  exact ⟨⟨p.val,by rw [p.property]; exact ht⟩,Obs.ext (congrArg Subtype.val hp)⟩

def inflation (H : G.Generic c) : H.Obs ≃ H.Obs := Equiv.ofBijective up up_bijective

def down (q : H.Obs) : H.Obs := (inflation H).symm q

lemma up_down (q : H.Obs) : q.down.up = q := (inflation H).apply_symm_apply q

lemma down_up (q : H.Obs) : q.up.down = q := (inflation H).symm_apply_apply q

lemma cov (v : L) (q : H.Obs) : (G.B v +ᵥ q).down = v +ᵥ q.down := by
  apply up_bijective.1
  rw [up_down]
  apply Obs.ext
  change G.B v +ᵥ q.val = (v +ᵥ q.down.val).up
  rw [Colour.up_move]
  exact congrArg (fun p => G.B v +ᵥ p) (congrArg Obs.val q.up_down).symm

lemma reduce (q : H.Obs) : G.ρ * q.down.time = q.time :=
  (Colour.time_up q.down.val).symm.trans (congrArg time q.up_down)

end Obs

lemma exists_point : Nonempty H.Obs := by
  obtain ⟨t,ht⟩ := H.dense.nonempty
  obtain ⟨p,hp⟩ := (H.code ht).symm ⟨0,H.pos⟩
  exact ⟨⟨p,by rw [hp]; exact ht⟩⟩

def axis : Axis L H.Obs :=
  let q := Classical.choice H.exists_point
  let a := q.val.represented.choose
  { len := G.len
    faithful := G.faithful
    time := Obs.time
    move := Obs.time_move
    unit := G.ℓ a.tile.2
    pos := G.pos _
    point := q }

end Generic
end LiuLiuMath.CRC.Geometry
