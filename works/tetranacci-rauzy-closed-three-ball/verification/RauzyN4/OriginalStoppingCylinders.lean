import RauzyN4.ColouredAddressSemantics
import RauzyN4.InteriorCylinders
import RauzyN4.OriginalAffineCylinderInteriors
import Mathlib.Data.Set.Finite.List

/-! Complete stopping cylinders of the original no-1111 language.

A finite list of first-return blocks is flattened to the diagonal pair word
whose blocks are 0, 10, 110, and 1110. The cylinder definition requires the
ENTIRE prefixed infinite address to be admissible. For these complete words,
and only using their proved reset property, its actual set of coded points
equals the positive-phase affine image of the whole original tile.

At threshold n, the last block is the first block endpoint reaching n. The
total length is between n and n+3, and deleting the last block gives a length
strictly below n. These finite stopping layers cover all admissible infinite
addresses and the entire original tile. No interior-portal assertion is made. -/
noncomputable section
open Set
open scoped Classical
namespace RauzyN4.OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev Blocks := List Coloured.Colour

/-- A diagonal word for 1^m 0. The stopping words use only m < 4. -/
def returnWord : ℕ → PairWord
  | 0 => [(false, false)]
  | m+1 => (true, true) :: returnWord m

/-- Flatten a finite sequence of complete first-return blocks. -/
def word : Blocks → PairWord
  | [] => []
  | i :: blocks => returnWord i.val ++ word blocks

@[simp] theorem returnWord_length (m : ℕ) : (returnWord m).length = m+1 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [returnWord, ih]

@[simp] theorem word_nil : word [] = [] := rfl

theorem word_length_cons (i : Coloured.Colour) (blocks : Blocks) :
    (word (i :: blocks)).length = (i.val+1) + (word blocks).length := by
  simp only [word, List.length_append, returnWord_length]

theorem word_append (a b : Blocks) : word (a ++ b) = word a ++ word b := by
  induction a with
  | nil => rfl
  | cons i a ih => simp only [List.cons_append, word, ih, List.append_assoc]

theorem blocks_length_le_word_length (blocks : Blocks) : blocks.length ≤ (word blocks).length := by
  induction blocks with
  | nil => simp [word]
  | cons i blocks ih =>
    rw [List.length_cons, word_length_cons]
    omega

theorem returnWord_diagonal (m : ℕ) : DiagonalWord (returnWord m) := by
  induction m with
  | zero =>
    intro a ha
    have he : a = (false, false) := by simpa [returnWord] using ha
    subst a
    rfl
  | succ m ih =>
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · rfl
    · exact ih a ha

theorem word_diagonal (blocks : Blocks) : DiagonalWord (word blocks) := by
  induction blocks with
  | nil => simp [DiagonalWord, word]
  | cons i blocks ih =>
    intro a ha
    rcases List.mem_append.mp ha with h | h
    · exact returnWord_diagonal i.val a h
    · exact ih a h

theorem prefixRight_append (a b : PairWord) (d : Digits) :
    prefixRight (a ++ b) d = prefixRight a (prefixRight b d) := by
  induction a with
  | nil => rfl
  | cons q a ih => simp only [List.cons_append, prefixRight, ih]

theorem drop_prefixRight (w : PairWord) (d : Digits) :
    drop w.length (prefixRight w d) = d := by
  induction w with
  | nil =>
    funext k
    simp [drop, prefixRight]
  | cons a w ih =>
    funext k
    change cons a.2 (prefixRight w d) ((w.length+1)+k) = d k
    rw [show (w.length+1)+k = (w.length+k)+1 by omega, cons_succ]
    exact congrFun ih k

theorem prefixRight_at_length (w : PairWord) (d : Digits) (k : ℕ) :
    prefixRight w d (w.length+k) = d k :=
  congrFun (drop_prefixRight w d) k

@[simp] theorem prefixRight_returnWord (m : ℕ) (d : Digits) :
    prefixRight (returnWord m) d = Coloured.returnDigits m d := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [returnWord, prefixRight, Coloured.returnDigits, ih]

theorem word_prefix_admissible (blocks : Blocks) {d : Digits} (hd : Admissible d) :
    Admissible (prefixRight (word blocks) d) := by
  induction blocks with
  | nil => exact hd
  | cons i blocks ih =>
    rw [word, prefixRight_append, prefixRight_returnWord]
    exact Coloured.prefix_admissible i ih

/-- Completeness of the word removes exactly the tail-language restriction;
the full concatenation is still explicitly checked in the cylinder below. -/
theorem word_admissible_iff (blocks : Blocks) (d : Digits) :
    Admissible (prefixRight (word blocks) d) ↔ Admissible d := by
  constructor
  · intro hd
    have htail := admissible_drop hd (word blocks).length
    simpa only [drop_prefixRight] using htail
  · exact word_prefix_admissible blocks

theorem returnDigits_initial_ones (m : ℕ) (d : Digits) (k : ℕ) (hk : k < m) :
    Coloured.returnDigits m d k = true := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero => rfl
    | succ k =>
      exact ih k (by omega)

theorem returnDigits_final_zero (m : ℕ) (d : Digits) :
    Coloured.returnDigits m d m = false := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

/-- Reuse the complete all-address first-return decomposition. -/
theorem first_return_decomposition (d : Digits) (hd : Admissible d) :
    ∃ (i : Coloured.Colour) (tail : Digits),
      Admissible tail ∧ d = Coloured.returnDigits i.val tail := by
  rcases address_cases hd with ⟨e, he, hde⟩ | ⟨e, he, hde⟩ |
    ⟨e, he, hde⟩ | ⟨e, he, hde⟩
  · exact ⟨0, e, he, hde⟩
  · exact ⟨1, e, he, hde⟩
  · exact ⟨2, e, he, hde⟩
  · exact ⟨3, e, he, hde⟩

/-- The first zero occurs after at most three initial ones, and the tail
is the actual dropped tail of the given infinite address. -/
theorem first_zero_factor (d : Digits) (hd : Admissible d) :
    ∃ i : Coloured.Colour,
      (∀ k < i.val, d k = true) ∧ d i.val = false ∧
      Admissible (drop (i.val+1) d) ∧
      d = Coloured.returnDigits i.val (drop (i.val+1) d) := by
  obtain ⟨i, tail, _, he⟩ := first_return_decomposition d hd
  have hones : ∀ k < i.val, d k = true := by
    intro k hk
    rw [he]
    exact returnDigits_initial_ones i.val tail k hk
  have hzero : d i.val = false := by
    rw [he]
    exact returnDigits_final_zero i.val tail
  exact ⟨i, hones, hzero, admissible_drop hd _,
    Coloured.returnDigits_decomposition i.val d hones hzero⟩

/-- The actual cylinder: the entire infinite prefixed address is legal. -/
def cylinder (blocks : Blocks) : Set R4 :=
  {x | ∃ tail : Digits, Admissible (prefixRight (word blocks) tail) ∧
    originalCode (prefixRight (word blocks) tail) = x}

theorem cylinder_eq_affineWord_image (blocks : Blocks) :
    cylinder blocks = affineWord (word blocks) '' originalTile := by
  ext x
  constructor
  · rintro ⟨tail, hlegal, he⟩
    have htail : Admissible tail := (word_admissible_iff blocks tail).mp hlegal
    exact ⟨originalCode tail, ⟨tail, htail, rfl⟩,
      (affineWord_code (word blocks) tail).trans he⟩
  · rintro ⟨_, ⟨tail, htail, rfl⟩, rfl⟩
    exact ⟨tail, word_prefix_admissible blocks htail,
      (affineWord_code (word blocks) tail).symm⟩

/-- The positive phase is precisely H to the full stopping-word length. -/
theorem cylinder_eq_positive_affine_image (blocks : Blocks) :
    cylinder blocks =
      (fun x : R4 => proj (wordShift (word blocks)) + (H^[(word blocks).length]) x) ''
        originalTile := by
  have he : affineWord (word blocks) =
      (fun x : R4 => proj (wordShift (word blocks)) + (H^[(word blocks).length]) x) :=
    funext (affineWord_formula (word blocks))
  rw [cylinder_eq_affineWord_image, he]

theorem cylinder_subset_tile (blocks : Blocks) : cylinder blocks ⊆ originalTile := by
  rintro x ⟨tail, hlegal, he⟩
  exact ⟨prefixRight (word blocks) tail, hlegal, he⟩

theorem cylinder_compact (blocks : Blocks) : IsCompact (cylinder blocks) := by
  rw [cylinder_eq_affineWord_image]
  exact originalTile_isCompact.image (continuous_affineWord (word blocks))

theorem word_dropLast_decomposition (blocks : Blocks) (hb : blocks ≠ []) :
    word blocks = word blocks.dropLast ++ returnWord (blocks.getLast hb).val := by
  have he := congrArg word (List.dropLast_append_getLast hb)
  simpa only [word_append, word, List.append_nil] using he.symm

theorem word_length_le_dropLast_add_four (blocks : Blocks) (hb : blocks ≠ []) :
    (word blocks).length ≤ (word blocks.dropLast).length + 4 := by
  rw [word_dropLast_decomposition blocks hb, List.length_append, returnWord_length]
  have hi := (blocks.getLast hb).isLt
  omega

theorem word_terminal_zero (blocks : Blocks) (hb : blocks ≠ []) (tail : Digits) :
    prefixRight (word blocks) tail ((word blocks).length-1) = false := by
  have he := word_dropLast_decomposition blocks hb
  have hlen := congrArg List.length he
  simp only [List.length_append, returnWord_length] at hlen
  have hz : prefixRight (word blocks) tail
      ((word blocks.dropLast).length + (blocks.getLast hb).val) = false := by
    rw [he, prefixRight_append, prefixRight_at_length, prefixRight_returnWord]
    exact returnDigits_final_zero _ _
  have hi : (word blocks).length-1 =
      (word blocks.dropLast).length + (blocks.getLast hb).val := by omega
  rw [hi]
  exact hz

/-- The last complete block is the first complete block reaching n.
At n=0 the empty word is used. All earlier block endpoints precede the last
one and hence lie before the endpoint of dropLast. -/
structure StopsAt (n : ℕ) (blocks : Blocks) : Prop where
  length_lower : n ≤ (word blocks).length
  empty_iff : blocks = [] ↔ n = 0
  previous_lt : blocks ≠ [] → (word blocks.dropLast).length < n

theorem StopsAt.length_upper {n : ℕ} {blocks : Blocks} (h : StopsAt n blocks) :
    (word blocks).length ≤ n+3 := by
  by_cases hb : blocks = []
  · simp [hb, word]
  · have hprev := h.previous_lt hb
    have hlast := word_length_le_dropLast_add_four blocks hb
    omega

/-- Full infinite-address coverage with the actual legal dropped tail and
the first complete stopping endpoint at or after the requested threshold. -/
theorem exists_stopping_factor (n : ℕ) (d : Digits) (hd : Admissible d) :
    ∃ (blocks : Blocks) (tail : Digits), Admissible tail ∧
      d = prefixRight (word blocks) tail ∧ StopsAt n blocks := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      refine ⟨[], d, hd, rfl, ?_⟩
      exact ⟨by simp [word], by simp, by simp⟩
    obtain ⟨i, hones, hzero, htail, hde⟩ := first_zero_factor d hd
    let e : Digits := drop (i.val+1) d
    have he : Admissible e := htail
    by_cases hshort : n ≤ i.val+1
    · refine ⟨[i], e, he, ?_, ?_⟩
      · simpa only [word, List.append_nil, prefixRight_returnWord] using hde
      · refine ⟨?_, ?_, ?_⟩
        · simpa only [word, List.length_append, returnWord_length, List.length_nil,
            Nat.add_zero] using hshort
        · simp [hn]
        · intro _
          change 0 < n
          omega
    · have hk : i.val+1 < n := by omega
      have hsmaller : n-(i.val+1) < n := by omega
      obtain ⟨blocks, tail, ht, het, hs⟩ := ih (n-(i.val+1)) hsmaller e he
      have hb : blocks ≠ [] := by
        intro hnil
        have hz := hs.empty_iff.mp hnil
        omega
      have hprev := hs.previous_lt hb
      refine ⟨i :: blocks, tail, ht, ?_, ?_⟩
      · change d = prefixRight (returnWord i.val ++ word blocks) tail
        rw [prefixRight_append, prefixRight_returnWord, ← het]
        exact hde
      · refine ⟨?_, ?_, ?_⟩
        · rw [word_length_cons]
          have hlower := hs.length_lower
          omega
        · simp [hn]
        · intro _
          rw [List.dropLast_cons_of_ne_nil hb, word_length_cons]
          omega

theorem exists_stopping_factor_bounds (n : ℕ) (d : Digits) (hd : Admissible d) :
    ∃ (blocks : Blocks) (tail : Digits), Admissible tail ∧
      d = prefixRight (word blocks) tail ∧
      n ≤ (word blocks).length ∧ (word blocks).length ≤ n+3 ∧
      (n = 0 ↔ blocks = []) ∧
      (blocks ≠ [] → (word blocks.dropLast).length < n) := by
  obtain ⟨blocks, tail, ht, he, hs⟩ := exists_stopping_factor n d hd
  exact ⟨blocks, tail, ht, he, hs.length_lower, hs.length_upper,
    hs.empty_iff.symm, hs.previous_lt⟩

theorem stoppingWords_finite (n : ℕ) : {blocks : Blocks | StopsAt n blocks}.Finite := by
  apply (List.finite_length_le Coloured.Colour (n+3)).subset
  intro blocks hs
  exact (blocks_length_le_word_length blocks).trans hs.length_upper

def stoppingWords (n : ℕ) : Finset Blocks := (stoppingWords_finite n).toFinset

@[simp] theorem mem_stoppingWords (n : ℕ) (blocks : Blocks) :
    blocks ∈ stoppingWords n ↔ StopsAt n blocks := by
  simp [stoppingWords]

/-- The finite complete stopping layer covers the entire original tile,
retaining every legal infinite address, including all boundary aliases. -/
theorem stopping_layer_cover (n : ℕ) :
    originalTile = ⋃ blocks ∈ stoppingWords n, cylinder blocks := by
  ext x
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨blocks, tail, _, he, hs⟩ := exists_stopping_factor n d hd
    apply mem_iUnion₂.mpr
    refine ⟨blocks, (mem_stoppingWords n blocks).mpr hs, tail, ?_, ?_⟩
    · rw [← he]
      exact hd
    · exact congrArg originalCode he.symm
  · intro hx
    obtain ⟨blocks, _, hcell⟩ := mem_iUnion₂.mp hx
    exact cylinder_subset_tile blocks hcell

/-- The same complete cell in the actual stable-plane topology. -/
def planeCell (blocks : Blocks) : Set stablePlane :=
  Subtype.val ⁻¹' cylinder blocks

theorem planeCell_eq_planeCylinder (blocks : Blocks) :
    planeCell blocks = planeCylinder (word blocks) := by
  unfold planeCell
  rw [cylinder_eq_affineWord_image]
  rfl

theorem planeCell_eq_homeomorph_image (blocks : Blocks) :
    planeCell blocks = AffineCylinderInteriors.wordHomeomorph (word blocks) ''
      planeTranslate 0 := by
  rw [planeCell_eq_planeCylinder, AffineCylinderInteriors.wordHomeomorph_image_tile]

theorem planeCell_regular_closed (blocks : Blocks) :
    closure (interior (planeCell blocks)) = planeCell blocks := by
  rw [planeCell_eq_planeCylinder]
  exact AffineCylinderInteriors.planeCylinder_regular_closed _

theorem planeCell_interior_isPathConnected (blocks : Blocks) :
    IsPathConnected (interior (planeCell blocks)) := by
  rw [planeCell_eq_planeCylinder]
  exact AffineCylinderInteriors.planeCylinder_interior_isPathConnected _

theorem planeCell_interior_subset_original (blocks : Blocks) :
    interior (planeCell blocks) ⊆ interior (planeTranslate 0) := by
  rw [planeCell_eq_planeCylinder]
  exact AffineCylinderInteriors.planeCylinder_interior_subset_original_interior _

theorem stopping_layer_plane_cover (n : ℕ) :
    planeTranslate 0 = ⋃ blocks ∈ stoppingWords n, planeCell blocks := by
  ext x
  change ((x : R4) ∈ translatedTile 0) ↔ _
  rw [translatedTile_zero, stopping_layer_cover n]
  simp only [mem_iUnion, planeCell, mem_preimage]

end RauzyN4.OriginalStopping
