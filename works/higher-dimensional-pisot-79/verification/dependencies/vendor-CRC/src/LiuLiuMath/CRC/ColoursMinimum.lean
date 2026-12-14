import LiuLiuMath.CRC.ColoursLocal
import Mathlib.Data.Fin.Tuple.Basic

/-!
# The minimum finite fibre size is the residual size

A single small fibre bounds the fibres above a dense set of times by
translation and pullback through injective inflation. For a fixed finite
tuple the failure of separation persists to the right. Countability then
excludes larger tuples on a residual set.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Filter Set
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c m : ℕ} {t : ℝ}

/-- A separated list, using only iterated words, with no cardinality assumptions. -/
def Separated (G : Geometry L A) (K : Fin m → L × A) (t : ℝ) : Prop :=
  (∀ i, G.Covers t (K i)) ∧
  ∀ i j n k, G.Crossing (K i) n t k → G.Crossing (K j) n t k → i = j

lemma separated_iff :
    Nonempty (Fin m ↪ G.Fibre t) ↔ ∃ K : Fin m → L × A, G.Separated K t := by
  constructor
  · rintro ⟨e⟩
    choose a ha using fun i => (e i).val.represented
    have ht (i : Fin m) : (a i).time = t :=
      (congrArg Colour.time (ha i)).trans (e i).property
    refine ⟨fun i => (a i).tile,fun i => ht i ▸ (a i).covers,?_⟩
    intro i j n k hi hj
    have he : colour (a i) = colour (a j) := by
      apply (colour_eq_iff_crossing ((ht i).trans (ht j).symm)).mpr
      rw [ht i]
      exact ⟨n,k,hi,hj⟩
    exact e.injective (Subtype.ext ((ha i).symm.trans (he.trans (ha j))))
  · rintro ⟨K,hK,hs⟩
    let a (i : Fin m) : G.Mark := ⟨t,K i,hK i⟩
    refine ⟨⟨fun i => ⟨colour (a i),rfl⟩,?_⟩⟩
    intro i j h
    have he : colour (a i) = colour (a j) := congrArg Subtype.val h
    obtain ⟨n,k,hi,hj⟩ := (colour_eq_iff_crossing (a := a i) (b := a j) rfl).mp he
    exact hs i j n k hi hj

lemma separated_of_right {K : Fin m → L × A}
    (h : ∀ z > t, ∃ y, t < y ∧ y < z ∧ G.Separated K y) : G.Separated K t := by
  constructor
  · intro i
    constructor
    · by_contra! hlt
      obtain ⟨_,_,hy,hs⟩ := h _ hlt
      exact hy.not_ge (hs.1 i).1
    · obtain ⟨_,hy,_,hs⟩ := h (t+1) (lt_add_one _)
      exact hy.trans (hs.1 i).2
  · intro i j n k hi hj
    have hr : t < G.len (k.1 + G.ℓ k.2) / G.ρ ^ n :=
      (lt_div_iff₀ (pow_pos G.positive n)).mpr (by rw [mul_comm]; exact (Hit.covers hi).2)
    obtain ⟨_,hl,hu,hs⟩ := h _ hr
    exact hs.2 i j n k (hi.later hl.le hu) (hj.later hl.le hu)

lemma fibre_embed {x y : ℝ} (n : ℕ) (v : L) (he : G.ρ ^ n * y = G.len v + x) :
    Nonempty (G.Fibre y ↪ G.Fibre x) := by
  have timeN (q : G.Colour) : (Colour.up^[n] q).time = G.ρ ^ n * q.time := by
    clear he
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',Colour.time_up,ih,pow_succ',mul_assoc]
  let f (q : G.Fibre y) : G.Fibre x :=
    ⟨(-v) +ᵥ Colour.up^[n] q.val,by
      rw [Colour.time_move,timeN,q.property,he,map_neg,neg_add_cancel_left]⟩
  refine ⟨⟨f,?_⟩⟩
  intro a b hab
  have hh : (-v) +ᵥ Colour.up^[n] a.val = (-v) +ᵥ Colour.up^[n] b.val :=
    congrArg Subtype.val hab
  apply Subtype.ext
  apply (Colour.up_injective.iterate n)
  simpa only [vadd_neg_vadd] using congrArg (fun q : G.Colour => v +ᵥ q) hh

lemma embed_dense (hρ : 1 < G.ρ) (u : L) (hu : 0 < G.len u)
    (t a b : ℝ) (hab : a < b) :
    ∃ y ∈ Ioo a b, Nonempty (G.Fibre y ↪ G.Fibre t) := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (G.len u / (b-a)) hρ
  have hw := (div_lt_iff₀ (sub_pos.mpr hab)).mp hn
  rw [mul_sub] at hw
  obtain ⟨k,⟨hl,hr⟩,_⟩ := existsUnique_add_zsmul_mem_Ico hu t (G.ρ ^ n * b - G.len u)
  let y := (G.len (k • u) + t) / G.ρ ^ n
  have hp := pow_pos G.positive n
  obtain ⟨f⟩ := fibre_embed (G := G) (x := t) (y := y) n (k • u)
    (mul_div_cancel₀ _ hp.ne')
  refine ⟨y,⟨(lt_div_iff₀ hp).mpr ?_,(div_lt_iff₀ hp).mpr ?_⟩,⟨f⟩⟩
  · rw [map_zsmul,mul_comm]; linarith
  · rw [map_zsmul,mul_comm b]; linarith

lemma separated_nowhere_of_missing (hρ : 1 < G.ρ) (u : L) (hu : 0 < G.len u)
    (missing : ¬ Nonempty (Fin m ↪ G.Fibre t)) (K : Fin m → L × A) :
    IsNowhereDense {y | G.Separated K y} := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨z,hz⟩
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hz)
  obtain ⟨x,⟨hax,hxb⟩,⟨e⟩⟩ := embed_dense hρ u hu t a b (ha.trans hb)
  have hx : G.Separated K x := by
    apply separated_of_right
    intro d hd
    obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hd hxb)
    have hcl := hs (show w ∈ Ioo a b from ⟨hax.trans hw, hw'.trans_le (min_le_right ..)⟩)
    obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl (Ioo x d) isOpen_Ioo
      ⟨hw,hw'.trans_le (min_le_left ..)⟩
    exact ⟨y,hy.1,hy.2,hy'⟩
  obtain ⟨f⟩ := separated_iff.mpr ⟨K,hx⟩
  exact missing ⟨f.trans e⟩

lemma separated_nowhere (hρ : 1 < G.ρ) (u : L) (hu : 0 < G.len u)
    (small : Nonempty (G.Fibre t ↪ Fin c)) (K : Fin (c+1) → L × A) :
    IsNowhereDense {y | G.Separated K y} := by
  apply separated_nowhere_of_missing (t := t) hρ u hu _ K
  obtain ⟨e⟩ := small
  rintro ⟨f⟩
  have hle := Fintype.card_le_of_embedding (f.trans e)
  rw [Fintype.card_fin,Fintype.card_fin] at hle
  exact Nat.not_succ_le_self c hle

/-- A lower bound on a nonmeagre set holds at every time. -/
theorem lower_everywhere [Finite A] (hρ : 1 < G.ρ) (u : L) (hu : 0 < G.len u)
    (large : ¬ IsMeagre {y | Nonempty (Fin c ↪ G.Fibre y)}) (t : ℝ) :
    Nonempty (Fin c ↪ G.Fibre t) := by
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  by_contra h
  apply large
  apply (isMeagre_iUnion (fun K => (separated_nowhere_of_missing hρ u hu h K).isMeagre)).mono
  exact fun _ hy => mem_iUnion.mpr (separated_iff.mp hy)

theorem residual_of_minimum [Finite A] (hρ : 1 < G.ρ) (u : L) (hu : 0 < G.len u)
    (small : Nonempty (G.Fibre t ↪ Fin c))
    (lower : ∀ᶠ y in residual ℝ, Nonempty (Fin c ↪ G.Fibre y)) :
    ∀ᶠ y in residual ℝ, Nat.card (G.Fibre y) = c := by
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  have hm : IsMeagre {y | Nonempty (Fin (c+1) ↪ G.Fibre y)} := by
    apply (isMeagre_iUnion (fun K => (separated_nowhere hρ u hu small K).isMeagre)).mono
    exact fun _ hy => mem_iUnion.mpr (separated_iff.mp hy)
  have upper : ∀ᶠ y in residual ℝ, ¬ Nonempty (Fin (c+1) ↪ G.Fibre y) := hm
  filter_upwards [lower,upper] with y hy hmax
  obtain ⟨f⟩ := hy
  have sur : Function.Surjective f := by
    intro x
    by_contra hn
    exact hmax ⟨⟨Fin.cons x f,Fin.cons_injective_iff.mpr ⟨hn,f.injective⟩⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨f.injective,sur⟩)).symm.trans (Nat.card_fin c)

theorem degree_of_minimum [Finite A] (hc : 0 < c)
    (small : Nonempty (G.Fibre t ↪ Fin c))
    (lower : ∀ᶠ y in residual ℝ, Nonempty (Fin c ↪ G.Fibre y))
    (hρ : 1 < G.ρ) (prim : Primitive G.σ) (proper : ProperEnds G.σ)
    [Module.Finite ℚ (symbolic G.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic G.σ).Coinvariants ≤ (minpoly ℤ G.ρ).natDegree) :
    ∃ k : ℕ, c ∣ absNorm G.ρ ^ k := by
  obtain ⟨_,⟨e⟩⟩ := (dense_of_mem_residual
    (s := {y | Nonempty (Fin c ↪ G.Fibre y)}) lower).nonempty
  obtain ⟨a,_⟩ := (e ⟨0,hc⟩).val.represented
  exact G.degree_of_residual hc (residual_of_minimum hρ _ (G.pos a.tile.2) small lower)
    hρ prim proper dim

/-- Even an exact count on a nonmeagre set, with no assumed invariance
or density, determines the residual count. -/
theorem residual_of_nonmeagre_count [Finite A] (hc : 0 < c) (hρ : 1 < G.ρ)
    (large : ¬ IsMeagre {y | Nat.card (G.Fibre y) = c}) :
    ∀ᶠ y in residual ℝ, Nat.card (G.Fibre y) = c := by
  have code (y : ℝ) (hy : Nat.card (G.Fibre y) = c) : Nonempty (G.Fibre y ≃ Fin c) :=
    ⟨(Nat.equivFinOfCardPos (by rw [hy]; exact hc.ne')).trans (finCongr hy)⟩
  obtain ⟨y,hy⟩ := nonempty_of_not_isMeagre large
  obtain ⟨e⟩ := code y hy
  obtain ⟨a,_⟩ := (e.symm ⟨0,hc⟩).val.represented
  have lower : ¬ IsMeagre {z | Nonempty (Fin c ↪ G.Fibre z)} := by
    intro h
    apply large (h.mono ?_)
    intro z hz
    obtain ⟨f⟩ := code z hz
    exact ⟨f.symm.toEmbedding⟩
  exact residual_of_minimum hρ _ (G.pos a.tile.2) ⟨e.toEmbedding⟩
    (Eventually.of_forall (lower_everywhere hρ _ (G.pos a.tile.2) lower))

end LiuLiuMath.CRC.Geometry
