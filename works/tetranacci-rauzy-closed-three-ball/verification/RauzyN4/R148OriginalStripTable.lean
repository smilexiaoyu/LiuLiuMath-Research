import RauzyN4.R148OriginalCornerRanks

/-! A checked integer PF sign test for all 592 original carry placements.
Three explicit integer translates suffice for every original 441-state family. -/

noncomputable section

namespace RauzyN4.R148OriginalStripTable

open Coloured R148SteppedSurfaceProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 16000000

private theorem andTrueIff {a b : Bool} : ((a && b)=true) ↔ (a=true ∧ b=true) := by
  cases a <;> cases b <;> decide

private theorem andTrueParts {a b : Bool} (h : (a && b)=true) : a=true ∧ b=true := by
  cases a <;> cases b <;> simp_all

def loWeight : Fin 4 → ℤ := ![10000,9275,7879,5187]
def hiWeight : Fin 4 → ℤ := ![10000,9276,7880,5188]

theorem weight_bounds (i : Fin 4) :
    (loWeight i : ℝ) ≤ 10000 * R148SteppedSurfaceProjection.weight i ∧ 10000 * R148SteppedSurfaceProjection.weight i ≤ (hiWeight i : ℝ) := by
  have h2l : (518790063675 / 10^12 : ℝ)^2 ≤ b^2 := by gcongr <;> first | exact b_lower | norm_num
  have h2u : b^2 ≤ (518790063676 / 10^12 : ℝ)^2 := by gcongr <;> first | exact b_upper | exact b_pos.le | positivity
  have h3l : (518790063675 / 10^12 : ℝ)^3 ≤ b^3 := by gcongr <;> first | exact b_lower | norm_num
  have h3u : b^3 ≤ (518790063676 / 10^12 : ℝ)^3 := by gcongr <;> first | exact b_upper | exact b_pos.le | positivity
  norm_num at h2l h2u h3l h3u
  fin_cases i <;> constructor <;>
    norm_num [loWeight, hiWeight, R148SteppedSurfaceProjection.weight, Matrix.cons_val_two, Matrix.cons_val_three] <;>
    linarith only [b_lower,b_upper,h2l,h2u,h3l,h3u]

def lowTerm (i : Fin 4) (a : ℤ) : ℤ := if a < 0 then hiWeight i * a else loWeight i * a
def highTerm (i : Fin 4) (a : ℤ) : ℤ := if a < 0 then loWeight i * a else hiWeight i * a

theorem term_bounds (i : Fin 4) (a : ℤ) :
    (lowTerm i a : ℝ) ≤ (10000 * R148SteppedSurfaceProjection.weight i) * (a : ℝ) ∧
    (10000 * R148SteppedSurfaceProjection.weight i) * (a : ℝ) ≤ (highTerm i a : ℝ) := by
  obtain ⟨lo,hi⟩ := weight_bounds i
  by_cases h : a < 0
  · have hn : (a : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [lowTerm, highTerm, if_pos h, Int.cast_mul]
    exact ⟨mul_le_mul_of_nonpos_right hi hn, mul_le_mul_of_nonpos_right lo hn⟩
  · have hn : 0 ≤ (a : ℝ) := by exact_mod_cast (le_of_not_gt h)
    simp only [lowTerm, highTerm, if_neg h, Int.cast_mul]
    exact ⟨mul_le_mul_of_nonneg_right lo hn, mul_le_mul_of_nonneg_right hi hn⟩

def lowHeight (q : Z4) : ℤ := ∑ i, lowTerm i (q i)
def highHeight (q : Z4) : ℤ := ∑ i, highTerm i (q i)

theorem height_bounds (q : Z4) :
    (lowHeight q : ℝ) ≤ 10000 * height q ∧ 10000 * height q ≤ (highHeight q : ℝ) := by
  have e : 10000 * height q = ∑ i : Fin 4, (10000 * R148SteppedSurfaceProjection.weight i) * (q i : ℝ) := by
    rw [height_eq_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  simp only [e, lowHeight, highHeight, Int.cast_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (term_bounds i (q i)).1,
    Finset.sum_le_sum fun i _ => (term_bounds i (q i)).2⟩

def positiveTest (q : Z4) : Bool := decide (0 < lowHeight q)
def nonnegativeTest (q : Z4) : Bool := if q = 0 then true else positiveTest q
def Classified (q : Z4) : Prop := 0 < lowHeight q ∨ q = 0 ∨ highHeight q < 0
instance (q : Z4) : Decidable (Classified q) := by unfold Classified; infer_instance

theorem positiveTest_sound {q : Z4} (h : positiveTest q = true) : 0 < height q := by
  have hi : 0 < lowHeight q := by simpa [positiveTest] using h
  have hr : (0 : ℝ) < (lowHeight q : ℝ) := by exact_mod_cast hi
  linarith [(height_bounds q).1]

theorem nonnegativeTest_sound {q : Z4} (h : nonnegativeTest q = true) : 0 ≤ height q := by
  by_cases hq : q = 0
  · subst q
    rw [height_zero]
  · exact (positiveTest_sound (by simpa [nonnegativeTest,hq] using h)).le

theorem positiveTest_iff {q : Z4} (hc : Classified q) : positiveTest q = true ↔ 0 < height q := by
  refine ⟨positiveTest_sound, ?_⟩
  intro h
  rcases hc with lo | hz | hi
  · simpa [positiveTest] using lo
  · subst q
    rw [height_zero] at h
    linarith
  · have hr : (highHeight q : ℝ) < 0 := by exact_mod_cast hi
    linarith [(height_bounds q).2]

def unitVec (i : Fin 4) : Z4 := fun k => if k = i then 1 else 0

theorem height_unitVec (i : Fin 4) : height (unitVec i) = R148SteppedSurfaceProjection.weight i := by
  have u0 : unitVec 0=(![1,0,0,0]:Z4) := by decide
  have u1 : unitVec 1=(![0,1,0,0]:Z4) := by decide
  have u2 : unitVec 2=(![0,0,1,0]:Z4) := by decide
  have u3 : unitVec 3=(![0,0,0,1]:Z4) := by decide
  fin_cases i
  · change height (unitVec (0:Fin 4))=R148SteppedSurfaceProjection.weight (0:Fin 4)
    rw [u0]
    norm_num [height, expansion, latticeVec, R148SteppedSurfaceProjection.weight,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · change height (unitVec (1:Fin 4))=R148SteppedSurfaceProjection.weight (1:Fin 4)
    rw [u1]
    norm_num [height, expansion, latticeVec, R148SteppedSurfaceProjection.weight,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · change height (unitVec (2:Fin 4))=R148SteppedSurfaceProjection.weight (2:Fin 4)
    rw [u2]
    norm_num [height, expansion, latticeVec, R148SteppedSurfaceProjection.weight,
      Matrix.cons_val_two, Matrix.cons_val_three]
  · change height (unitVec (3:Fin 4))=R148SteppedSurfaceProjection.weight (3:Fin 4)
    rw [u3]
    norm_num [height, expansion, latticeVec, R148SteppedSurfaceProjection.weight,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem height_addition (q r : Z4) : height (q + r) = height q + height r := by
  have eq : latticeVec (q+r) = latticeVec q + latticeVec r := by funext k; simp [latticeVec]
  change expansion (latticeVec (q+r)) = expansion (latticeVec q) + expansion (latticeVec r)
  rw [eq, expansion_add]

theorem height_subtraction (q r : Z4) : height (q - r) = height q - height r := by
  have eq : latticeVec (q-r) = latticeVec q - latticeVec r := by funext k; simp [latticeVec]
  change expansion (latticeVec (q-r)) = expansion (latticeVec q) - expansion (latticeVec r)
  rw [eq, expansion_sub]

def validTest (q : Z4) (j : Fin 4) : Bool := nonnegativeTest q && positiveTest (unitVec j - q)

theorem validTest_sound {q : Z4} {j : Fin 4} (h : validTest q j = true) : ValidFacet q j := by
  obtain ⟨hl,hu⟩ := andTrueParts h
  have hh := positiveTest_sound hu
  rw [height_subtraction, height_unitVec] at hh
  exact ⟨nonnegativeTest_sound hl, by linarith⟩

def pairTest (s : Kernel.StateId) : Bool :=
  positiveTest (Kernel.carryVector s.2.1 + unitVec s.1) &&
  positiveTest (unitVec s.2.2 - Kernel.carryVector s.2.1)

def PairHasCommonHeight (s : Kernel.StateId) : Prop :=
  ∃ h : ℝ, (0 ≤ h ∧ h < R148SteppedSurfaceProjection.weight s.1) ∧
    (0 ≤ h + height (Kernel.carryVector s.2.1) ∧ h + height (Kernel.carryVector s.2.1) < R148SteppedSurfaceProjection.weight s.2.2)

theorem pair_sign_gaps : ∀ s : Kernel.StateId,
    Classified (Kernel.carryVector s.2.1 + unitVec s.1) ∧
      Classified (unitVec s.2.2 - Kernel.carryVector s.2.1) := by decide

theorem pairTest_iff (s : Kernel.StateId) : pairTest s = true ↔ PairHasCommonHeight s := by
  rw [pairTest, andTrueIff, positiveTest_iff (pair_sign_gaps s).1,
    positiveTest_iff (pair_sign_gaps s).2, height_addition, height_subtraction, height_unitVec, height_unitVec]
  constructor
  · rintro ⟨hl,hu⟩
    by_cases hn : 0 ≤ height (Kernel.carryVector s.2.1)
    · exact ⟨0, ⟨by norm_num, weight_pos _⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨-height (Kernel.carryVector s.2.1), ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith [weight_pos s.2.2]⟩⟩
  · rintro ⟨h, ⟨h1,h2⟩, ⟨h3,h4⟩⟩
    constructor <;> linarith

theorem pair_compatible_count :
    ((Finset.univ : Finset Kernel.StateId).filter fun s => pairTest s = true).card = 464 := by decide

theorem pair_compatible_live_count :
    ((Finset.univ : Finset Kernel.StateId).filter fun s =>
      pairTest s = true ∧ Kernel.rank s = 0).card = 112 := by decide

theorem pair_incompatible_live_count :
    ((Finset.univ : Finset Kernel.StateId).filter fun s =>
      pairTest s = false ∧ Kernel.rank s = 0).card = 50 := by decide

def familyAnchors : List Z4 := [0, ![0,-1,1,1], ![-1,1,1,-1]]

theorem all_families_anchor_checked : ∀ s : Common.Data.StateId,
    familyAnchors.any (fun t => (Common.Data.config s).all fun p => validTest (t + p.2) p.1) = true := by
  decide

theorem original_family_has_valid_translate (s : Common.Data.StateId) :
    ∃ t : Z4, ∀ p ∈ Common.Data.config s, ValidFacet (t + p.2) p.1 := by
  obtain ⟨t, _, h⟩ := List.any_eq_true.mp (all_families_anchor_checked s)
  exact ⟨t, fun p hp => validTest_sound (List.all_eq_true.mp h p hp)⟩

end RauzyN4.R148OriginalStripTable
