import LiuLiuMath.CRC.PhysicalAPI

/-! # Two-sided concatenation of a non-erasing word morphism -/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VMorph
open Suspension Filter Topology

variable {A B : Type} {σ : B → List B} {τ : A → List A}
  (f : B → List A)

/-- The left end of the image of letter `j`, with letter zero anchored at zero. -/
def cut (x : ℤ → B) (j : ℤ) : ℤ :=
  Int.inductionOn' (motive := fun _ => ℤ) j 0 0
    (fun k _ z => z + (f (x k)).length)
    (fun k _ z => z - (f (x (k - 1))).length)

lemma cut_zero (x : ℤ → B) : cut f x 0 = 0 := by
  unfold cut
  rw [Int.inductionOn'_self]

lemma cut_step (x : ℤ → B) (j : ℤ) :
    cut f x (j+1) = cut f x j + (f (x j)).length := by
  rcases le_or_gt 0 j with h | h
  · unfold cut
    rw [Int.inductionOn'_add_one h]
  · have hp : cut f x (j+1-1) = cut f x (j+1) - (f (x (j+1-1))).length := by
      unfold cut
      rw [Int.inductionOn'_sub_one (show j+1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at hp
    omega

lemma cut_prev (x : ℤ → B) (j : ℤ) :
    cut f x (j-1) = cut f x j - (f (x (j-1))).length := by
  have h := cut_step f x (j-1)
  rw [sub_add_cancel] at h
  omega

lemma cut_shift (x : ℤ → B) (j : ℤ) :
    cut f (fun i => x (i+1)) j + (f (x 0)).length = cut f x (j+1) := by
  induction j using Int.induction_on with
  | zero => rw [cut_step, cut_zero, cut_zero, zero_add]
  | succ n ih =>
    rw [cut_step, cut_step f x (n+1)]
    omega
  | pred n ih =>
    rw [cut_prev, sub_add_cancel]
    rw [cut_step] at ih
    omega

variable {f} (hne : ∀ a, 0 < (f a).length)

include hne in
lemma cut_mono (x : ℤ → B) : StrictMono (cut f x) := by
  apply strictMono_int_of_lt_succ
  intro j
  rw [cut_step]
  have := hne (x j)
  omega

include hne in
lemma locate (x : ℤ → B) (m : ℤ) :
    ∃ (j : ℤ) (i : ℕ), i < (f (x j)).length ∧ m = cut f x j + i := by
  have hm : ∃ j, cut f x j ≤ m ∧ m < cut f x (j+1) := by
    have mono := cut_mono hne x
    induction m using Int.induction_on with
    | zero => exact ⟨0, (cut_zero f x).le, (cut_zero f x) ▸ mono (by omega : (0 : ℤ) < 0+1)⟩
    | succ n ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      by_cases h : (n : ℤ)+1 < cut f x (j+1)
      · exact ⟨j, by omega, h⟩
      · have := mono (show j+1 < j+1+1 by omega)
        exact ⟨j+1, by omega, by omega⟩
    | pred n ih =>
      obtain ⟨j,hj,hj'⟩ := ih
      by_cases h : cut f x j ≤ -(n : ℤ)-1
      · exact ⟨j, h, by omega⟩
      · have := mono (show j-1 < j by omega)
        exact ⟨j-1, by omega, by rw [sub_add_cancel]; omega⟩
  obtain ⟨j,hj,hj'⟩ := hm
  rw [cut_step] at hj'
  exact ⟨j, (m - cut f x j).toNat, by omega, by omega⟩

include hne in
lemma concatenate (x : ℤ → B) :
    ∃ y : ℤ → A, ∀ j, Spells y (cut f x j) (f (x j)) := by
  choose b d hd he using locate hne x
  refine ⟨fun m => (f (x (b m)))[d m]'(hd m), ?_⟩
  intro j i hi
  let m := cut f x j + i
  have h₁ := hd m
  have h₂ := he m
  have h₃ := cut_step f x j
  have h₄ := cut_step f x (b m)
  have mono := (cut_mono hne x).monotone
  have hb : b m = j := by
    rcases lt_trichotomy (b m) j with h | h | h
    · have := mono (show b m + 1 ≤ j by omega)
      omega
    · exact h
    · have := mono (show j + 1 ≤ b m by omega)
      omega
  have hd' : d m = i := by rw [hb] at h₂; omega
  change (f (x (b m)))[d m] = _
  simp only [hb, hd']

lemma spells_join {y : ℤ → A} {k : ℤ} {w v : List A} (h : Spells y k w)
    (h' : Spells y (k + w.length) v) : Spells y k (w ++ v) := by
  intro i hi
  by_cases hw : i < w.length
  · rw [List.getElem_append_left hw]
    exact h i hw
  · rw [List.getElem_append_right (by omega)]
    rw [List.length_append] at hi
    have hv := h' (i - w.length) (by omega)
    rwa [show k + (w.length : ℤ) + ↑(i - w.length) = k + i by omega] at hv

lemma spells_flatMap {x : ℤ → B} {y : ℤ → A}
    (hy : ∀ j, Spells y (cut f x j) (f (x j))) {j : ℤ} {w : List B}
    (hw : Spells x j w) : Spells y (cut f x j) (w.flatMap f) := by
  induction w generalizing j with
  | nil => intro i hi; simp at hi
  | cons a w ih =>
    have ha := hw 0 (by simp)
    simp only [Nat.cast_zero, add_zero, List.getElem_cons_zero] at ha
    rw [List.flatMap_cons, ← ha]
    refine spells_join (hy j) ?_
    rw [← cut_step]
    apply ih
    intro i hi
    have ht := hw (i+1) (by simpa)
    rw [List.getElem_cons_succ, Nat.cast_succ, show j + ((i : ℤ) + 1) = j+1+i by omega] at ht
    exact ht

lemma legal_part {y : ℤ → A} {j : ℤ} {w v : List A} (hw : Legal τ w)
    (hy : Spells y j w) (i : ℕ) (hv : Spells y (j+i) v) (hl : i + v.length ≤ w.length) :
    Legal τ v := by
  have he : (w.drop i).take v.length = v := by
    apply List.ext_getElem
    · exact List.length_take_of_le (by rw [List.length_drop]; omega)
    intro n _ hn
    rw [List.getElem_take, List.getElem_drop, ← hy, Nat.cast_add, ← add_assoc, hv n hn]
  apply Legal.inside (l := w.take i) (r := (w.drop i).drop v.length)
  have h := List.take_append_drop v.length (w.drop i)
  rw [he] at h
  rw [List.append_assoc, h, List.take_append_drop]
  exact hw

include hne in
lemma subshift_image (leg : ∀ w, Legal σ w → Legal τ (w.flatMap f)) (x : Subshift σ) :
    ∃ y : Subshift τ, ∀ j, Spells y.val (cut f x.val j) (f (x.val j)) := by
  obtain ⟨y,hy⟩ := concatenate hne x.val
  refine ⟨⟨y, ?_⟩, hy⟩
  intro m v hv
  obtain ⟨j,i,_,rfl⟩ := locate hne x.val m
  let w := List.ofFn fun n : Fin (i + v.length) => x.val (j + n.val)
  have hw : Spells x.val j w := by
    intro n hn
    simp [w]
  refine legal_part (leg w (x.property j w hw)) (spells_flatMap hy hw) i hv ?_
  have lower (l : List B) : l.length ≤ (l.flatMap f).length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons, List.flatMap_cons, List.length_append]
      have := hne a
      omega
  exact (show i + v.length = w.length from List.length_ofFn.symm).le.trans (lower w)

variable [TopologicalSpace B] [DiscreteTopology B]

lemma same_symbol (x : Subshift σ) (j : ℤ) :
    ∀ᶠ y in 𝓝 x, y.val j = x.val j := by
  have h : IsOpen {y : Subshift σ | y.val j = x.val j} :=
    (isOpen_discrete ({x.val j} : Set B)).preimage (coord j)
  exact h.mem_nhds (show x.val j = x.val j from rfl)

lemma same_cut (f : B → List A) (x : Subshift σ) (j : ℤ) :
    ∀ᶠ y in 𝓝 x, cut f y.val j = cut f x.val j := by
  induction j using Int.induction_on with
  | zero => simp [cut_zero]
  | succ n ih =>
    filter_upwards [ih, same_symbol x n] with y hy he
    rw [cut_step, cut_step, hy, he]
  | pred n ih =>
    filter_upwards [ih, same_symbol x (-↑n-1)] with y hy he
    rw [cut_prev, cut_prev, hy, he]

/-- Anchored concatenation is continuous. Moving one source letter shifts
the output by precisely the number of letters in its image. -/
theorem symbolic_morphism [TopologicalSpace A] (f : B → List A)
    (hne : ∀ a, 0 < (f a).length)
    (leg : ∀ w, Legal σ w → Legal τ (w.flatMap f)) :
    ∃ g : Subshift σ → Subshift τ, Continuous g ∧
      (∀ x, (symbolic τ).Reads (g x) (f (x.val 0))) ∧
      ∀ x, g ((symbolic σ).shift x) = (symbolic τ).shift^[(f (x.val 0)).length] (g x) := by
  choose g hg using subshift_image hne leg
  refine ⟨g, ?_, ?_, ?_⟩
  · apply continuous_induced_rng.mpr
    refine continuous_pi fun m => IsLocallyConstant.continuous ?_
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    obtain ⟨j,i,hi,he⟩ := locate hne x.val m
    filter_upwards [same_cut f x j, same_symbol x j] with y hc hs
    have hy := hg y j
    rw [hc, hs] at hy
    change (g y).val m = (g x).val m
    rw [he, hy i hi, hg x j i hi]
  · intro x
    apply reads_of_spells
    simpa only [cut_zero] using hg x 0
  · intro x
    apply Subtype.ext
    funext m
    obtain ⟨j,i,hi,he⟩ := locate hne ((symbolic σ).shift x).val m
    have hc : cut f ((symbolic σ).shift x).val j + (f (x.val 0)).length =
        cut f x.val (j+1) := cut_shift f x.val j
    rw [iterate_val, he, hg _ j i hi, add_right_comm, hc]
    exact (hg x (j+1) i hi).symm

end LiuLiuMath.CRC.RealSubstitution.VMorph
