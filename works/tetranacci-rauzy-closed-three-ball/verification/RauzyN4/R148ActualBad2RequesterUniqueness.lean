import RauzyN4.R148ActualBad2HelperRealization

/-!
UNCOMPILED WORKSPACE CANDIDATE.  This file is intentionally kept outside the
GA/GJ source trees.  It consumes the actual `ActualBad2Helper` fields from
GO and proves the two narrow ownership facts which do not need a caller
geometry hypothesis:

* one complete helper `b` has at most one complete requester;
* a helper is not itself another 2472 L1 root.

The first proof uses the actual integral normalized offset, equality of whole
cells, and genuine stopping-layer interior disjointness.  It does not use a
free-group presentation or a symbolic-address uniqueness claim.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualBad2RequesterUniqueness

open OriginalStopping AffineCylinderInteriors
open R148ActualMacroPredecessorNormalization
open R148ActualBad2HelperRealization
open R148Bad2HelperQuotientSemantics

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private theorem integerM_neg_local (q : Z4) :
    integerM (-q) = -integerM q := by
  ext i
  fin_cases i <;> simp [integerM, mass] <;> ring

private theorem integerM_injective_local : Function.Injective integerM := by
  intro x y hxy
  have h := congrArg inverseIntegerM hxy
  simpa only [inverseIntegerM_integerM] using h

private theorem inverseIntegerM_neg_local (q : Z4) :
    inverseIntegerM (-q) = -inverseIntegerM q := by
  apply integerM_injective_local
  simp only [integerM_inverseIntegerM, integerM_neg_local]

private theorem inverseIntegerM_iterate_neg_local (n : ℕ) (q : Z4) :
    (inverseIntegerM^[n]) (-q) = -(inverseIntegerM^[n]) q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Function.iterate_succ_apply', ih, inverseIntegerM_neg_local]

/-- Reverse the actual integral frame when the two words have the same length.

The helper stores the frame from requester to helper.  The common-base
normal form used by the incoming uniqueness proof needs the reverse frame.
This is proved from the definition of `normalizedOffset`, including the
negation through the inverse companion iterate; no reverse-frame hypothesis
is introduced.
-/
private theorem reverse_normalizedOffset_same_length
    (u v : OriginalStopping.Blocks)
    (hlen : (word u).length = (word v).length)
    (hoff : normalizedOffset (word u) (word v) = -helperNativeH) :
    normalizedOffset (word v) (word u) = helperNativeH := by
  unfold normalizedOffset at hoff ⊢
  rw [hlen.symm]
  calc
    (inverseIntegerM^[(word u).length])
          (wordShift (word u) - wordShift (word v)) =
        (inverseIntegerM^[(word u).length])
          (-(wordShift (word v) - wordShift (word u))) := by
            congr 1
            abel
    _ = -(inverseIntegerM^[(word u).length])
          (wordShift (word v) - wordShift (word u)) :=
      inverseIntegerM_iterate_neg_local _ _
    _ = helperNativeH := by
      rw [hoff]
      simp

private theorem incoming_wholeCell_eq
    (p r b : OriginalStopping.Blocks)
    (hb : ActualBad2Helper p b)
    (hr : ActualBad2Helper r b) :
    planeCell p = planeCell r := by
  have hpb := reverse_normalizedOffset_same_length p b
    hb.sameLength.symm hb.nativeParentFrame
  have hrb := reverse_normalizedOffset_same_length r b
    hr.sameLength.symm hr.nativeParentFrame
  have hgapP : (word p).length - (word b).length = 0 := by
    simpa only [hb.sameLength] using Nat.sub_self (word p).length
  have hgapR : (word r).length - (word b).length = 0 := by
    simpa only [hr.sameLength] using Nat.sub_self (word r).length
  rw [planeCell_eq_normalized_image b p (le_of_eq hb.sameLength),
    planeCell_eq_normalized_image b r (le_of_eq hr.sameLength)]
  simp only [normalizedCell, hgapP, hgapR, hpb, hrb]

/-- A complete helper has at most one actual complete requester.

Both requester and helper are at the same actual stopping layer by the
`ActualBad2Helper` fields.  The two requester cells have the same actual
whole-cell normal form when viewed from the common helper base, and distinct
complete stopping words have disjoint interiors.  The proof therefore uses
the real cell geometry rather than a free-group or address presentation.
-/
theorem actual_bad2_incoming_requester_unique
    (p r b : OriginalStopping.Blocks)
    (hb : ActualBad2Helper p b)
    (hr : ActualBad2Helper r b) :
    p = r := by
  by_contra hne
  let q : ℕ := (word b).length
  have hpq : StopsAt q p := by
    simpa only [q, hb.sameLength] using hb.sameStoppingLayer.1
  have hrq : StopsAt q r := by
    simpa only [q, hr.sameLength] using hr.sameStoppingLayer.1
  have hdis := R148ActualStoppingLayerHit.stopping_layer_interiors_disjoint
    q p r
    ((mem_stoppingWords q p).mpr hpq)
    ((mem_stoppingWords q r).mpr hrq) hne
  have hnonempty : (interior (planeCell p)).Nonempty := by
    rw [planeCell_eq_planeCylinder]
    exact planeCylinder_interior_nonempty _
  obtain ⟨x, hxp⟩ := hnonempty
  have hxr : x ∈ interior (planeCell r) := by
    rw [← incoming_wholeCell_eq p r b hb hr]
    exact hxp
  exact Set.disjoint_left.mp hdis hxp hxr

/-- The helper's actual L1 state is 2460, so it cannot be a 2472 root again. -/
theorem actual_bad2_helper_not_bad2_root
    (p b : OriginalStopping.Blocks)
    (hb : ActualBad2Helper p b) :
    ¬ bad2L1Fold ((word b).map Prod.fst) = (2472 : Fin 3270) := by
  intro h2472
  have hneq : (2472 : Fin 3270) ≠ (2460 : Fin 3270) := by
    decide
  exact hneq (h2472.symm.trans hb.rightL1)

end RauzyN4.R148ActualBad2RequesterUniqueness
