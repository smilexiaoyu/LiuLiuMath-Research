import LiuLiuMath.CRC.Comparison

/-!
# Uniform control of all descendants of a finite patch

The internal size contracts under inflation. Local finiteness is only
required in the simultaneous physical and internal window. In particular,
there is no discreteness assumption on physical lengths alone.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
open Filter Topology Set List
variable {L T A Y : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}
  {S : Tiles L T A}

structure Internal (S : Tiles L T A) where
  size : L → ℝ
  r : ℝ
  nonneg : 0 ≤ r
  lt : r < 1
  add : ∀ x y, size (x+y) ≤ size x + size y
  sub : ∀ x y, size (x-y) ≤ size x + size y
  contract : ∀ x, size (S.B x) ≤ r * size x
  finite : ∀ R, {v | |S.D.len v| < 1 ∧ size v ≤ R}.Finite

namespace Internal
variable (J : Internal S)

lemma bound_prefix {ι : Type*} [Finite ι] (x : ι → L) (w : ι → List A) :
    ∃ R : ℝ, ∀ i u, u <+: w i → J.size (x i + total S.ℓ u) ≤ R := by
  let F (i : ι) (u : List A) := J.size (x i + total S.ℓ u)
  have h : (⋃ i, F i '' {v | v ∈ (w i).inits}).Finite :=
    Set.finite_iUnion fun i => ((w i).inits.finite_toSet).image _
  obtain ⟨R,hR⟩ := h.bddAbove
  exact ⟨R,fun i u hu => hR (Set.mem_iUnion.mpr ⟨i,u,(List.mem_inits ..).mpr hu,rfl⟩)⟩

lemma bound_step (U R : ℝ) (hU : ∀ i u, u <+: S.σ i → J.size (total S.ℓ u) ≤ U)
    (hzero : 0 ≤ U) (x : L) (w : List A)
    (h : ∀ v, v <+: w → J.size (x + total S.ℓ v) ≤ R) :
    ∀ u, u <+: w.flatMap S.σ →
      J.size (S.B x + total S.ℓ u) ≤ J.r * R + U := by
  induction w generalizing x with
  | nil =>
    intro u hu
    have e : u = [] := List.prefix_nil.mp hu
    have hx : J.size x ≤ R := by simpa [total] using h [] (List.prefix_refl [])
    rw [e,total,add_zero]
    exact (J.contract x).trans ((mul_le_mul_of_nonneg_left hx J.nonneg).trans
      (le_add_of_nonneg_right hzero))
  | cons i w ih =>
    intro u hu
    rw [List.flatMap_cons] at hu
    rcases List.prefix_or_prefix_of_prefix hu (List.prefix_append (S.σ i) _) with hp | hp
    · have hx : J.size x ≤ R := by simpa [total] using h [] List.nil_prefix
      exact (J.add _ _).trans (add_le_add ((J.contract x).trans
        (mul_le_mul_of_nonneg_left hx J.nonneg)) (hU i u hp))
    · obtain ⟨v,rfl⟩ := hp
      have hv := (List.prefix_append_right_inj (S.σ i)).mp hu
      have hh (y : List A) (hy : y <+: w) :
          J.size (x + S.ℓ i + total S.ℓ y) ≤ R := by
        rw [add_assoc]
        exact h (i::y) (List.cons_prefix_cons.mpr ⟨rfl,hy⟩)
      have ht (p : List A) : total S.ℓ (p ++ v) = total S.ℓ p + total S.ℓ v := by
        induction p with
        | nil => simp [total]
        | cons a p hh => rw [List.cons_append,total,hh,total,add_assoc]
      rw [ht,S.lengths,← add_assoc,← map_add]
      exact ih _ hh v hv

variable [Finite A]

theorem uniform (P : Patch L A c) :
    ∃ R : ℝ, ∀ n i u, u <+: (S.level n P i).2 →
      J.size ((S.level n P i).1 + total S.ℓ u) ≤ R := by
  obtain ⟨D,hD⟩ := J.bound_prefix (fun _ => 0) S.σ
  obtain ⟨C,hC⟩ := J.bound_prefix (fun i => (P i).1) (fun i => (P i).2)
  let U := max 0 D
  let R := max C (U / (1-J.r))
  have hu (i : A) (u : List A) (h : u <+: S.σ i) : J.size (total S.ℓ u) ≤ U := by
    have ht := hD i u h
    rw [zero_add] at ht
    exact ht.trans (le_max_right ..)
  have hb : J.r * R + U ≤ R := by
    have h : U ≤ R * (1-J.r) := (div_le_iff₀ (sub_pos.mpr J.lt)).mp (le_max_right ..)
    linarith
  refine ⟨R,?_⟩
  intro n
  induction n with
  | zero => exact fun i u h => (hC i u h).trans (le_max_left ..)
  | succ n ih =>
    intro i u h
    have he : S.level (n+1) P = S.expand (S.level n P) := Function.iterate_succ_apply' _ _ _
    rw [he] at h ⊢
    exact (J.bound_step U R hu (le_max_left ..) _ _ (ih i) u h).trans hb

include J in
theorem finite_range_of_limit (P Q : Patch L A c)
    (m : ℕ → ℕ) (w : ℕ → ℝ) (K : ℕ → Slots c → L × A)
    (hK : ∀ᶠ n in atTop,
      S.Crosses (S.level (m n) P) (w n) (fun i => K n (false,i)) ∧
      S.Crosses (S.level (m n) Q) (w n) (fun i => K n (true,i)))
    (i j : Slots c)
    (h : Tendsto (fun n => S.D.len (K n i).1 - S.D.len (K n j).1) atTop (𝓝 0)) :
    Set.Finite (Set.range (fun n => S.D.len (K n i).1 - S.D.len (K n j).1)) := by
  obtain ⟨B,hB⟩ := J.uniform P
  obtain ⟨C,hC⟩ := J.uniform Q
  have hu : ∀ᶠ n in atTop, ∀ l, J.size (K n l).1 ≤ max B C := by
    filter_upwards [hK] with n hn
    rintro ⟨b,l⟩
    cases b with
    | false =>
      obtain ⟨u,v,he,hx,_⟩ := hn.1 l
      rw [← hx]
      exact (hB _ l u (List.prefix_iff_exists_eq_append.mpr ⟨_,he⟩)).trans (le_max_left ..)
    | true =>
      obtain ⟨u,v,he,hx,_⟩ := hn.2 l
      rw [← hx]
      exact (hC _ l u (List.prefix_iff_exists_eq_append.mpr ⟨_,he⟩)).trans (le_max_right ..)
  let f (n : ℕ) := S.D.len (K n i).1 - S.D.len (K n j).1
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (Metric.tendsto_nhds.mp h 1 one_pos))
  refine (((Set.finite_lt_nat N).image f).union
    ((J.finite (max B C + max B C)).image S.D.len)).subset ?_
  rintro _ ⟨n,rfl⟩
  by_cases hlt : n < N
  · exact Or.inl ⟨n,hlt,rfl⟩
  obtain ⟨hn,hd⟩ := hN n (le_of_not_gt hlt)
  refine Or.inr ⟨(K n i).1 - (K n j).1,⟨?_,(J.sub _ _).trans (add_le_add (hn i) (hn j))⟩,
    map_sub ..⟩
  rw [map_sub]
  simpa only [Real.dist_eq,sub_zero] using hd

include J in
/-- A common local limit need only give convergent physical offsets. The
finite set needed by the exact matching theorem is constructed here. -/
theorem read_of_limits (P Q : Patch L A c) (r s : ℝ) (m : ℕ → ℕ) (z : Slots c → Y)
    (w : ℕ → ℝ) (K : ℕ → Slots c → L × A)
    (hK : ∀ᶠ n in atTop,
      S.FullTo (S.level (m n) P) (S.height (m n) r) (w n) ∧
      S.FullTo (S.level (m n) Q) (S.height (m n) s) (w n) ∧
      S.Crosses (S.level (m n) P) (w n) (fun i => K n (false,i)) ∧
      S.Crosses (S.level (m n) Q) (w n) (fun i => K n (true,i)) ∧
      ∀ b, Function.Injective (fun i => K n (b,i)))
    (h : ∀ i j, z i = z j →
      (∀ᶠ n in atTop, (K n i).2 = (K n j).2) ∧
      Tendsto (fun n => S.D.len (K n i).1 - S.D.len (K n j).1) atTop (𝓝 0)) :
    S.LocalRead P r Q s m z := by
  refine ⟨w,K,hK,?_⟩
  intro i j hij
  obtain ⟨hlab,hlim⟩ := h i j hij
  exact ⟨hlab, J.finite_range_of_limit P Q m w K
    (hK.mono fun _ hn => ⟨hn.2.2.1,hn.2.2.2.1⟩) i j hlim,hlim⟩

end Internal
end LiuLiuMath.CRC.Tiles
