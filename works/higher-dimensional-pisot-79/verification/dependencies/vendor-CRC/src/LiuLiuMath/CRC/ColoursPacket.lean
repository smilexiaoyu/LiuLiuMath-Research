import LiuLiuMath.CRC.ColoursTiles

/-!
# Complete packets from separation of actual descendants

An array of marked tiles reads a patch at a single physical time.
The same array, refined entrywise, reads every expanded patch. A packet
of c rows exhausts the c generic classes precisely when different rows
never coalesce. No pairing of rows at different times is specified.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Filter
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c : ℕ}

lemma total_append (G : Geometry L A) (u w : List A) :
    total G.ℓ (u ++ w) = total G.ℓ u + total G.ℓ w := by
  induction u with
  | nil => simp [total]
  | cons a u ih => rw [List.cons_append,total,ih,total,add_assoc]

lemma total_flat (G : Geometry L A) (w : List A) :
    total G.ℓ (w.flatMap G.σ) = G.B (total G.ℓ w) := by
  induction w with
  | nil => simp [total]
  | cons i w ih => rw [List.flatMap_cons,G.total_append,G.lengths,ih,total,map_add]

lemma Hit.expand {x : L} {w : List A} {a : G.Mark}
    (h : G.Hit x w a.time a.tile) :
    G.Hit (G.B x) (w.flatMap G.σ) a.step.time a.step.tile := by
  obtain ⟨u,v,hw,hx,_⟩ := h
  obtain ⟨r,s,he,hr,hp⟩ := a.step_hit
  refine ⟨u.flatMap G.σ ++ r, s ++ v.flatMap G.σ, ?_, ?_, hp⟩
  · rw [hw,List.flatMap_append,List.flatMap_cons,he]
    simp only [List.append_assoc,List.cons_append]
  · rw [G.total_append,G.total_flat,← add_assoc,← map_add,hx,hr]

/-- A concrete reading of every row of P. -/
def Reads (G : Geometry L A) (P : Patch L A c) (t : ℝ) (a : Fin c → G.Mark) : Prop :=
  ∀ i, (a i).time = t ∧ G.Hit (P i).1 (P i).2 t (a i).tile

/-- Completeness is expressed entirely in terms of placed tiles and descendants. -/
def CompleteAt (G : Geometry L A) (P : Patch L A c) (t : ℝ) : Prop :=
  ∃ a : Fin c → G.Mark, G.Reads P t a ∧ Function.Injective (fun i => colour (a i))

variable {P : Patch L A c} {t : ℝ} {a : Fin c → G.Mark}

lemma Reads.move (h : G.Reads P t a) (v : L) :
    G.Reads (slide v P) (G.len v + t) (fun i => v +ᵥ a i) := by
  intro i
  exact ⟨by rw [Mark.time_move,(h i).1], (h i).2.move v⟩

lemma CompleteAt.move (h : G.CompleteAt P t) (v : L) :
    G.CompleteAt (slide v P) (G.len v + t) := by
  obtain ⟨a,ha,hi⟩ := h
  refine ⟨_,ha.move v,fun i j he => hi ?_⟩
  have hh := congrArg (fun q : G.Colour => (-v) +ᵥ q) he
  change (-v) +ᵥ v +ᵥ colour (a i) = (-v) +ᵥ v +ᵥ colour (a j) at hh
  rwa [neg_vadd_vadd,neg_vadd_vadd] at hh

namespace Generic
variable (H : G.Generic c)

lemma reads_expand (h : G.Reads P t a) :
    G.Reads (H.tiles.expand P) (G.ρ * t) (fun i => (a i).step) := by
  intro i
  have hh : G.Hit (P i).1 (P i).2 (a i).time (a i).tile := by
    rw [(h i).1]; exact (h i).2
  have he : (a i).step.time = G.ρ * t := congrArg (G.ρ * ·) (h i).1
  exact ⟨he,he ▸ hh.expand⟩

lemma reads_level (h : G.Reads P t a) (n : ℕ) :
    G.Reads (H.tiles.level n P) (H.tiles.height n t) (fun i => Mark.step^[n] (a i)) := by
  induction n with
  | zero => simpa only [Tiles.level,Tiles.height,Function.iterate_zero_apply,pow_zero,one_mul]
      using h
  | succ n ih =>
    have he : H.tiles.level (n+1) P = H.tiles.expand (H.tiles.level n P) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,Tiles.height,pow_succ',mul_assoc]
    simp only [Function.iterate_succ_apply']
    exact H.reads_expand ih

lemma complete_expand (h : G.CompleteAt P t) :
    G.CompleteAt (H.tiles.expand P) (G.ρ * t) := by
  obtain ⟨a,ha,hi⟩ := h
  exact ⟨_,H.reads_expand ha,fun _ _ he => hi (Colour.up_injective he)⟩

lemma complete_level (h : G.CompleteAt P t) (n : ℕ) :
    G.CompleteAt (H.tiles.level n P) (H.tiles.height n t) := by
  induction n with
  | zero => simpa only [Tiles.level,Tiles.height,Function.iterate_zero_apply,pow_zero,one_mul]
      using h
  | succ n ih =>
    have he : H.tiles.level (n+1) P = H.tiles.expand (H.tiles.level n P) :=
      Function.iterate_succ_apply' _ _ _
    rw [he,Tiles.height,pow_succ',mul_assoc]
    exact H.complete_expand ih

lemma crosses_iff (K : Fin c → L × A) :
    H.tiles.Crosses P t K ↔ ∀ i, G.Hit (P i).1 (P i).2 t (K i) := Iff.rfl

lemma reads_crosses (h : G.Reads P t a) :
    H.tiles.Crosses P t (fun i => (a i).tile) := fun i => (h i).2

lemma complete_of_crosses {K : Fin c → L × A} (hK : H.tiles.Crosses P t K)
    (hs : ∀ n : ℕ, ∃ J : Fin c → L × A, H.tiles.Crosses (H.tiles.level n P)
      (H.tiles.height n t) J ∧ Function.Injective J) : G.CompleteAt P t := by
  have hk := (H.crosses_iff K).mp hK
  let b (i : Fin c) : G.Mark := ⟨t,K i,(hk i).covers⟩
  have hb : G.Reads P t b := fun i => ⟨rfl,hk i⟩
  refine ⟨b,hb,?_⟩
  intro i j he
  obtain ⟨n,hn⟩ := colour_eq.mp he
  obtain ⟨J,hJ,inj⟩ := hs n
  have hj := (H.crosses_iff J).mp hJ
  have heq (k : Fin c) : J k = (Mark.step^[n] (b k)).tile :=
    (hj k).unique ((H.reads_level hb n k).2)
  apply inj
  rw [heq,heq,hn]

/-- Equivalence with separation of the ordinary labelled crossings in all
iterated substituted words, without any observation functions as input. -/
theorem complete_iff :
    G.CompleteAt P t ↔ ∀ n : ℕ, ∃ K : Fin c → L × A,
      H.tiles.Crosses (H.tiles.level n P) (H.tiles.height n t) K ∧ Function.Injective K := by
  constructor
  · rintro ⟨b,hb,hi⟩ n
    have hr := H.reads_level hb n
    refine ⟨_,H.reads_crosses hr,?_⟩
    intro i j he
    exact hi (colour_eq.mpr ⟨n,Mark.ext ((hr i).1.trans (hr j).1.symm) he⟩)
  · intro hs
    obtain ⟨K,hK,_⟩ := hs 0
    rw [Tiles.height,pow_zero,one_mul] at hK
    exact H.complete_of_crosses hK hs

/-- The permutation may vary with t. Every generic colour occurs once. -/
theorem complete_value (q : H.Obs) (h : G.CompleteAt P q.time) :
    H.tiles.value P q = 1 := by
  classical
  obtain ⟨b,hb,hi⟩ := h
  let f (i : Fin c) : G.Fibre q.time := ⟨colour (b i),(hb i).1⟩
  let e := H.code q.good
  have hf : Function.Injective (e ∘ f) := e.injective.comp
    (fun _ _ he => hi (congrArg Subtype.val he))
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hf (e ⟨q.val,rfl⟩)
  have hj' : colour (b j) = q.val := congrArg Subtype.val (e.injective hj)
  unfold Tiles.value
  rw [Finset.sum_eq_single j]
  · rw [H.row_hit q (hb j).2,Obs.indicator,ite_eq_left]
    exact (Obs.represents_iff (b j) (hb j).1).mpr hj'
  · intro i _ hij
    rw [H.row_hit q (hb i).2,Obs.indicator,ite_eq_right]
    exact fun hq => hij (hi (((Obs.represents_iff (b i) (hb i).1).mp hq).trans hj'.symm))
  · simp

/-- Only generic times in the half-open comparison interval are needed. -/
theorem fullTo {r z : ℝ} (hr : r ≤ z)
    (h : ∀ t ∈ H.good, r ≤ t → t < z → G.CompleteAt P t) :
    H.tiles.FullTo P r z :=
  ⟨hr,fun q hl hu => H.complete_value q (h q.time q.good hl hu)⟩

theorem fullTo_of_crosses {r z : ℝ} (hr : r ≤ z)
    (h : ∀ t ∈ H.good, r ≤ t → t < z → ∀ n : ℕ, ∃ K : Fin c → L × A,
      H.tiles.Crosses (H.tiles.level n P) (H.tiles.height n t) K ∧ Function.Injective K) :
    H.tiles.FullTo P r z :=
  H.fullTo hr (fun t ht hl hu => H.complete_iff.mpr (h t ht hl hu))

end Generic
end LiuLiuMath.CRC.Geometry
