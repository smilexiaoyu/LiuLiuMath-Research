import RauzyN4.R148CarryCoordinates

/-! Geometry of all actual finite-context candidates.

An unfinished prefix is interpreted using the admissibility of the ENTIRE
infinite concatenation.  It is only included in the full affine image of the
tile; equality with that image is used solely for complete stopping words.

The diameter lemmas enclose every complete extension of a prefix that meets
the selected prefix.  The carry lemmas identify entire complete cells in a
normalization fiber, without choosing one representative address.  All these
statements quantify over arbitrary words.  No finite context graph, boundary
automaton, or universal portal certificate is asserted in this file. -/
noncomputable section
open Set
namespace RauzyN4.OriginalContextCandidateGeometry
open OriginalStopping
set_option autoImplicit false
set_option maxHeartbeats 6000000

/-- A carry history has two tapes.  A stopped address uses its right tape,
made diagonal, rather than the original pair history. -/
def rightWord (w : PairWord) : PairWord :=
  w.map (fun a => (a.2, a.2))

@[simp] theorem rightWord_length (w : PairWord) :
    (rightWord w).length = w.length := by
  simp [rightWord]

@[simp] theorem prefixRight_rightWord (w : PairWord) (d : Digits) :
    prefixRight (rightWord w) d = prefixRight w d := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change cons a.2 (prefixRight (rightWord w) d) = cons a.2 (prefixRight w d)
    rw [ih]

@[simp] theorem affineWord_rightWord (w : PairWord) :
    affineWord (rightWord w) = affineWord w := by
  funext x
  induction w with
  | nil => rfl
  | cons a w ih =>
    change digitMap a.2 (affineWord (rightWord w) x) = digitMap a.2 (affineWord w x)
    rw [ih]

/-- The real coded set of an unfinished right prefix.  The left coordinates
of the pair word are irrelevant to this definition. -/
def prefixCylinder (w : PairWord) : Set R4 :=
  {x | ∃ tail : Digits, Admissible (prefixRight w tail) ∧
    originalCode (prefixRight w tail) = x}

/-- The same actual prefix set in the unchanged stable plane. -/
def planePrefixCylinder (w : PairWord) : Set stablePlane :=
  Subtype.val ⁻¹' prefixCylinder w

@[simp] theorem prefixCylinder_rightWord (w : PairWord) :
    prefixCylinder (rightWord w) = prefixCylinder w := by
  ext x
  simp only [prefixCylinder, mem_setOf_eq, prefixRight_rightWord]

@[simp] theorem planePrefixCylinder_rightWord (w : PairWord) :
    planePrefixCylinder (rightWord w) = planePrefixCylinder w := by
  simp only [planePrefixCylinder, prefixCylinder_rightWord]

theorem prefixCylinder_subset_tile (w : PairWord) :
    prefixCylinder w ⊆ originalTile := by
  rintro x ⟨tail, htail, rfl⟩
  exact ⟨prefixRight w tail, htail, rfl⟩

/-- Dropping the whole legal prefix gives a legal tail.  This proves an
inclusion, and does not discard the restriction at the prefix/tail seam. -/
theorem prefixCylinder_subset_affineWord_image (w : PairWord) :
    prefixCylinder w ⊆ affineWord w '' originalTile := by
  rintro x ⟨tail, hwhole, rfl⟩
  have htail : Admissible tail := by
    simpa only [drop_prefixRight] using admissible_drop hwhole w.length
  exact ⟨originalCode tail, ⟨tail, htail, rfl⟩, affineWord_code w tail⟩

theorem prefixCylinder_append_subset (w completion : PairWord) :
    prefixCylinder (w ++ completion) ⊆ prefixCylinder w := by
  rintro x ⟨tail, hwhole, hcode⟩
  refine ⟨prefixRight completion tail, ?_, ?_⟩
  · simpa only [prefixRight_append] using hwhole
  · simpa only [prefixRight_append] using hcode

theorem prefixCylinder_word (blocks : Blocks) :
    prefixCylinder (word blocks) = cylinder blocks := rfl

/-- Every whole complete cell extending a prefix lies in its actual legal
prefix set, including every admissible infinite tail of the complete cell. -/
theorem cylinder_subset_prefixCylinder
    (blocks : Blocks) (w completion : PairWord)
    (hword : word blocks = w ++ completion) :
    cylinder blocks ⊆ prefixCylinder w := by
  rw [← prefixCylinder_word, hword]
  exact prefixCylinder_append_subset w completion

theorem planeCell_subset_planePrefixCylinder
    (blocks : Blocks) (w completion : PairWord)
    (hword : word blocks = w ++ completion) :
    planeCell blocks ⊆ planePrefixCylinder w := by
  intro x hx
  exact cylinder_subset_prefixCylinder blocks w completion hword hx

theorem planeCell_subset_planePrefixCylinder_rightWord
    (blocks : Blocks) (w completion : PairWord)
    (hword : word blocks = rightWord w ++ completion) :
    planeCell blocks ⊆ planePrefixCylinder w := by
  simpa only [planePrefixCylinder_rightWord] using
    planeCell_subset_planePrefixCylinder blocks (rightWord w) completion hword

theorem prefixCylinder_diameter
    (n : ℕ) (w : PairWord) (hw : 16*n ≤ w.length)
    {x y : R4} (hx : x ∈ prefixCylinder w) (hy : y ∈ prefixCylinder w) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  obtain ⟨a, ha, rfl⟩ := prefixCylinder_subset_affineWord_image w hx
  obtain ⟨b, hb, rfl⟩ := prefixCylinder_subset_affineWord_image w hy
  exact affineWord_length_ge_diameter n w hw ha hb

theorem planePrefixCylinder_diameter
    (n : ℕ) (w : PairWord) (hw : 16*n ≤ w.length)
    {x y : stablePlane}
    (hx : x ∈ planePrefixCylinder w) (hy : y ∈ planePrefixCylinder w) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  change dist (x : R4) (y : R4) ≤ (1/9 : ℝ)^n*18
  exact prefixCylinder_diameter n w hw hx hy

/-- The whole second prefix is enclosed.  Its selected complete extension
need not itself intersect the first prefix or a selected first cell. -/
theorem planePrefixCylinder_overlap_subset_closedBall
    (n : ℕ) (a b : PairWord)
    (ha : 16*n ≤ a.length) (hb : 16*n ≤ b.length)
    {x : stablePlane} (hx : x ∈ planePrefixCylinder a)
    (hoverlap : (planePrefixCylinder a ∩ planePrefixCylinder b).Nonempty) :
    planePrefixCylinder b ⊆ Metric.closedBall x (2*((1/9 : ℝ)^n*18)) := by
  obtain ⟨z, hza, hzb⟩ := hoverlap
  intro y hy
  apply Metric.mem_closedBall'.mpr
  calc
    dist x y ≤ dist x z + dist z y := dist_triangle _ _ _
    _ ≤ ((1/9 : ℝ)^n*18) + ((1/9 : ℝ)^n*18) :=
      add_le_add
        (planePrefixCylinder_diameter n a ha hx hza)
        (planePrefixCylinder_diameter n b hb hzb hy)
    _ = 2*((1/9 : ℝ)^n*18) := by ring

/-- The radius-two enclosure for every actual complete candidate.  The
admissibility of all its infinite addresses comes from `cylinder`, not from
an identification of an unfinished prefix with a full tile. -/
theorem candidate_completion_subset_closedBall
    (n : ℕ) (a b completion : PairWord) (blocks : Blocks)
    (ha : 16*n ≤ a.length) (hb : 16*n ≤ b.length)
    (hword : word blocks = rightWord b ++ completion)
    {x : stablePlane} (hx : x ∈ planePrefixCylinder a)
    (hoverlap : (planePrefixCylinder a ∩ planePrefixCylinder b).Nonempty) :
    planeCell blocks ⊆ Metric.closedBall x (2*((1/9 : ℝ)^n*18)) :=
  (planeCell_subset_planePrefixCylinder_rightWord blocks b completion hword).trans
    (planePrefixCylinder_overlap_subset_closedBall n a b ha hb hx hoverlap)

theorem candidate_completion_subset_ball
    (n : ℕ) (a b completion : PairWord) (blocks : Blocks)
    (ha : 16*n ≤ a.length) (hb : 16*n ≤ b.length)
    (hword : word blocks = rightWord b ++ completion)
    {x : stablePlane} (hx : x ∈ planePrefixCylinder a)
    (hoverlap : (planePrefixCylinder a ∩ planePrefixCylinder b).Nonempty)
    (ε : ℝ) (hε : 2*((1/9 : ℝ)^n*18) < ε) :
    planeCell blocks ⊆ Metric.ball x ε := by
  intro y hy
  have hdist := candidate_completion_subset_closedBall
    n a b completion blocks ha hb hword hx hoverlap hy
  exact Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hdist).trans_lt hε)

/-- The diagonal word formed from the first tape. -/
def leftWord (w : PairWord) : PairWord :=
  w.map (fun a => (a.1, a.1))

/-- A finite algebraic identity, valid for every initial carry and every
pair word.  The sign is fixed by `carryNext_projection`: left minus right.
There is no assumed infinite equality continuation in this lemma. -/
theorem wordCarry_affine_balance (q : Z4) (w : PairWord) :
    (H^[w.length]) (proj (wordCarry q w)) =
      proj q + affineWord (leftWord w) 0 - affineWord w 0 := by
  induction w generalizing q with
  | nil => simp [wordCarry, leftWord, affineWord]
  | cons a w ih =>
    rw [List.length_cons, wordCarry, Function.iterate_succ_apply', ih]
    have hsub (u t : R4) : H (u-t) = H u-H t := by
      simp [H, M_sub, P_sub]
    rw [hsub, H_add]
    have hstep : H (proj (carryNext q a.1 a.2)) =
        proj q + ((if a.1 then (1 : ℝ) else 0) -
          (if a.2 then 1 else 0)) • v :=
      carryNext_projection q a.1 a.2
    rw [hstep, sub_smul]
    simp only [leftWord, List.map_cons, affineWord, digitMap]
    abel

/-- All words in one same-cut, same-left-tape, same-carry fiber define the
same right affine map.  Equality of the left tapes also fixes the cut length.
No representative or uniqueness of a right symbolic word is needed. -/
theorem affineWord_eq_of_left_eq_carry_eq
    (initial : Z4) (p q : PairWord)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : wordCarry initial p = wordCarry initial q) :
    affineWord p = affineWord q := by
  have hlength : p.length = q.length := by
    simpa only [List.length_map] using congrArg List.length hleft
  have hl : leftWord p = leftWord q := by
    have h := congrArg (fun t : List Bool => t.map (fun b => (b, b))) hleft
    simpa only [List.map_map, Function.comp_def, leftWord] using h
  have hbalance :
      proj initial + affineWord (leftWord p) 0 - affineWord p 0 =
        proj initial + affineWord (leftWord q) 0 - affineWord q 0 := by
    rw [← wordCarry_affine_balance, ← wordCarry_affine_balance, hlength, hcarry]
  rw [hl] at hbalance
  have hzero : affineWord p 0 = affineWord q 0 := by
    ext i
    have hi := congrFun hbalance i
    simp only [Pi.add_apply, Pi.sub_apply] at hi
    linarith
  funext x
  have hp := affineWord_difference p x 0
  have hq := affineWord_difference q x 0
  rw [hlength] at hp
  have hd := hp.trans hq.symm
  ext i
  have hi := congrFun hd i
  have hz := congrFun hzero i
  simp only [Pi.sub_apply] at hi
  linarith

/-- The same assertion for the frozen coordinates, using the proved exact
adapter.  In particular no additional scalar phase or power of H is inserted. -/
theorem affineWord_eq_of_left_eq_archiveCarry_eq
    (initial : Z4) (p q : PairWord)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : R148CarryCoordinates.wordStep initial p =
      R148CarryCoordinates.wordStep initial q) :
    affineWord p = affineWord q := by
  apply affineWord_eq_of_left_eq_carry_eq
    (R148CarryCoordinates.toNative initial) p q hleft
  have h := congrArg R148CarryCoordinates.toNative hcarry
  simpa only [R148CarryCoordinates.wordStep_toNative] using h

theorem affineWord_append_eq_of_affineWord_eq
    (p q completion : PairWord) (h : affineWord p = affineWord q) :
    affineWord (p ++ completion) = affineWord (q ++ completion) := by
  funext x
  rw [affineWord_append, affineWord_append, h]

theorem planeCell_eq_of_affineWord_eq_completion
    (p q completion : PairWord) (blocks₁ blocks₂ : Blocks)
    (h : affineWord p = affineWord q)
    (h₁ : word blocks₁ = rightWord p ++ completion)
    (h₂ : word blocks₂ = rightWord q ++ completion) :
    planeCell blocks₁ = planeCell blocks₂ := by
  have hw : affineWord (word blocks₁) = affineWord (word blocks₂) := by
    rw [h₁, h₂]
    apply affineWord_append_eq_of_affineWord_eq (rightWord p) (rightWord q) completion
    simpa only [affineWord_rightWord] using h
  simp only [planeCell, cylinder_eq_affineWord_image, hw]

/-- A whole-cell equality for every pair of actual candidates in a native
carry fiber, not only the addresses chosen to represent that fiber. -/
theorem planeCell_eq_of_sameCarry_completion
    (initial : Z4) (p q completion : PairWord) (blocks₁ blocks₂ : Blocks)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : wordCarry initial p = wordCarry initial q)
    (h₁ : word blocks₁ = rightWord p ++ completion)
    (h₂ : word blocks₂ = rightWord q ++ completion) :
    planeCell blocks₁ = planeCell blocks₂ :=
  planeCell_eq_of_affineWord_eq_completion p q completion blocks₁ blocks₂
    (affineWord_eq_of_left_eq_carry_eq initial p q hleft hcarry) h₁ h₂

/-- The corresponding all-fiber cell equality in the frozen carry basis. -/
theorem planeCell_eq_of_sameArchiveCarry_completion
    (initial : Z4) (p q completion : PairWord) (blocks₁ blocks₂ : Blocks)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : R148CarryCoordinates.wordStep initial p =
      R148CarryCoordinates.wordStep initial q)
    (h₁ : word blocks₁ = rightWord p ++ completion)
    (h₂ : word blocks₂ = rightWord q ++ completion) :
    planeCell blocks₁ = planeCell blocks₂ :=
  planeCell_eq_of_affineWord_eq_completion p q completion blocks₁ blocks₂
    (affineWord_eq_of_left_eq_archiveCarry_eq initial p q hleft hcarry) h₁ h₂

/-- Identical complete cells have an actual portal in the original interior.
The witness is obtained from the genuine, nonempty relative cell interior. -/
theorem planeCell_eq_has_interior_portal
    (blocks₁ blocks₂ : Blocks) (h : planeCell blocks₁ = planeCell blocks₂) :
    ∃ z : stablePlane,
      z ∈ (planeCell blocks₁ ∩ planeCell blocks₂) ∩ interior (planeTranslate 0) := by
  have hnonempty : (interior (planeCell blocks₁)).Nonempty := by
    rw [planeCell_eq_planeCylinder]
    exact AffineCylinderInteriors.planeCylinder_interior_nonempty _
  obtain ⟨z, hz⟩ := hnonempty
  have hz₁ : z ∈ planeCell blocks₁ := interior_subset hz
  have hz₂ : z ∈ planeCell blocks₂ := h ▸ hz₁
  exact ⟨z, ⟨hz₁, hz₂⟩, planeCell_interior_subset_original blocks₁ hz⟩

/-- Literal candidates discarded by state normalization can be retained and
attached through this genuine portal to any chosen member of their fiber. -/
theorem sameArchiveCarry_completion_has_interior_portal
    (initial : Z4) (p q completion : PairWord) (blocks₁ blocks₂ : Blocks)
    (hleft : p.map Prod.fst = q.map Prod.fst)
    (hcarry : R148CarryCoordinates.wordStep initial p =
      R148CarryCoordinates.wordStep initial q)
    (h₁ : word blocks₁ = rightWord p ++ completion)
    (h₂ : word blocks₂ = rightWord q ++ completion) :
    ∃ z : stablePlane,
      z ∈ (planeCell blocks₁ ∩ planeCell blocks₂) ∩ interior (planeTranslate 0) :=
  planeCell_eq_has_interior_portal blocks₁ blocks₂
    (planeCell_eq_of_sameArchiveCarry_completion
      initial p q completion blocks₁ blocks₂ hleft hcarry h₁ h₂)

end RauzyN4.OriginalContextCandidateGeometry
