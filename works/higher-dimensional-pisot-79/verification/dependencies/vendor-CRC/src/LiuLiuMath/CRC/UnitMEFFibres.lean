import LiuLiuMath.CRC.UnitMEFRelation
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Separation.CompletelyRegular

/-!
# Fibres of the intrinsic equicontinuous relation

The inverse to projection of a class onto its base is the inclusion at the
specified phase. In particular the bijection does not make a choice of points
in any other class. Extended natural cardinalities retain infinite fibres.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.UnitMEF
open Set Topology

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] {Z : ℤ → X → X}

/-- Projection to the base, with inverse inclusion at the original phase. -/
def fibreEquiv (hZ : IsAction Z) (p : Susp Z) :
    Fibre (translate Z) p ≃ Fibre Z (normal Z p).1 where
  toFun q := ⟨(normal Z q.val).1, ((mef_iff hZ p q.val).mp q.property).2⟩
  invFun y := ⟨slice Z (normal Z p).2 y.val, by
    rw [mef_iff hZ, normal_slice]
    exact ⟨rfl, y.property⟩⟩
  left_inv q := by
    apply Subtype.ext
    change slice Z (normal Z p).2 (normal Z q.val).1 = q.val
    rw [((mef_iff hZ p q.val).mp q.property).1, slice_normal]
  right_inv y := by
    apply Subtype.ext
    change (normal Z (slice Z (normal Z p).2 y.val)).1 = y.val
    rw [normal_slice]

@[simp] theorem fibreEquiv_apply (hZ : IsAction Z) (p : Susp Z) (q : Fibre (translate Z) p) :
    (fibreEquiv hZ p q).val = (normal Z q.val).1 := rfl

@[simp] theorem fibreEquiv_symm_apply (hZ : IsAction Z) (p : Susp Z)
    (y : Fibre Z (normal Z p).1) :
    ((fibreEquiv hZ p).symm y).val = slice Z (normal Z p).2 y.val := rfl

theorem fibre_card (hZ : IsAction Z) (p : Susp Z) :
    Nat.card (Fibre (translate Z) p) = Nat.card (Fibre Z (normal Z p).1) :=
  Nat.card_congr (fibreEquiv hZ p)

theorem fibre_encard (hZ : IsAction Z) (p : Susp Z) :
    ENat.card (Fibre (translate Z) p) = ENat.card (Fibre Z (normal Z p).1) :=
  ENat.card_congr (fibreEquiv hZ p)

/-- The same extended natural fibre sizes occur, including infinity. -/
theorem fibre_sizes (hZ : IsAction Z) :
    range (fun p => ENat.card (Fibre (translate Z) p)) =
      range (fun x => ENat.card (Fibre Z x)) := by
  ext k
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨(normal Z p).1, (fibre_encard hZ p).symm⟩
  · rintro ⟨x,rfl⟩
    refine ⟨slice Z mid x, ?_⟩
    change ENat.card (Fibre (translate Z) (slice Z mid x)) = ENat.card (Fibre Z x)
    rw [fibre_encard hZ, normal_slice]

/-- Preservation of any prescribed minimum fibre size. -/
theorem minimum_fibre_iff (hZ : IsAction Z) (k : ℕ∞) :
    IsLeast (range (fun p => ENat.card (Fibre (translate Z) p))) k ↔
      IsLeast (range (fun x => ENat.card (Fibre Z x))) k := by
  rw [fibre_sizes hZ]

/-- Hausdorffness of this suspension for a general compact Hausdorff base. -/
theorem suspension_t2 [T2Space X] (hZ : IsAction Z) : T2Space (Susp Z) := by
  constructor
  intro p q hpq
  obtain ⟨⟨x,s⟩,rfl⟩ := (halfOpen_bijective Z).surjective p
  obtain ⟨⟨y,t⟩,rfl⟩ := (halfOpen_bijective Z).surjective q
  change slice Z s x ≠ slice Z t y at hpq
  by_cases h : s = t
  · subst t
    have hxy : x ≠ y := fun e => hpq (e ▸ rfl)
    obtain ⟨f, hf, hne⟩ := separatesPoints_continuous_of_t35Space hxy
    let g : C(X, ℝ) := ⟨f,hf⟩
    have hc : Continuous (translate Z (mid.val - s.val)) :=
      (flow hZ).continuous_toFun _
    apply separated_by_continuous ((extend Z g).continuous.comp hc)
    change extend Z g (translate Z (mid.val - s.val) (slice Z s x)) ≠
      extend Z g (translate Z (mid.val - s.val) (slice Z s y))
    rw [test_at_mid hZ, test_at_mid hZ]
    exact hne
  · have hc : Continuous (translate Z (-s.val)) := (flow hZ).continuous_toFun _
    apply separated_by_continuous ((extend Z 1).continuous.comp hc)
    intro he
    exact h ((phase_test Z s t y).mp (he.symm.trans ((phase_test Z s s x).mpr rfl))).symm

/-- On each class the coordinate bijection is a homeomorphism. -/
def fibreHomeomorph [T2Space X] (hZ : IsAction Z) (p : Susp Z) :
    Fibre (translate Z) p ≃ₜ Fibre Z (normal Z p).1 := by
  letI : T2Space (Susp Z) := suspension_t2 hZ
  have hc : IsClosed {x | MEF Z (normal Z p).1 x} :=
    (mef_isClosed Z).preimage
      (show Continuous (fun x : X => ((normal Z p).1, x)) from continuous_const.prodMk continuous_id)
  letI : CompactSpace (Fibre Z (normal Z p).1) := isCompact_iff_compactSpace.mp hc.isCompact
  have hi : Continuous (fibreEquiv hZ p).symm :=
    ((continuous_slice Z (normal Z p).2).comp continuous_subtype_val).subtype_mk _
  exact (Continuous.homeoOfEquivCompactToT2 hi).symm

end LiuLiuMath.CRC.UnitMEF
