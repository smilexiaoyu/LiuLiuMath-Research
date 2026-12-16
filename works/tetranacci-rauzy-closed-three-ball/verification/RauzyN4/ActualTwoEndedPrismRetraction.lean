import RauzyN4.ActualInitialPrismRetraction

/-! The actual carrier together with both short end collars of its restoring
prism strongly deformation retracts onto that same carrier. A continuous clamp
on the entire axial interval makes the two collar contractions agree at both
actual end disks, while the original carrier stays fixed pointwise. -/

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TwoEndedPrismRetraction

open ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false

/-- Continuous clamp: left third goes to zero, right third to one. -/
def endTime (t : unitInterval) : unitInterval :=
  ⟨max 0 (min 1 (3 * (t : ℝ) - 1)),
    le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem continuous_endTime : Continuous endTime := by
  exact (continuous_const.max
    (continuous_const.min
      ((continuous_const.mul continuous_subtype_val).sub continuous_const))).subtype_mk _

@[simp] theorem endTime_zero : endTime 0 = 0 := by
  apply Subtype.ext
  norm_num [endTime]

@[simp] theorem endTime_one : endTime 1 = 1 := by
  apply Subtype.ext
  norm_num [endTime]

theorem endTime_eq_zero_of_lt (t : unitInterval) (ht : (t : ℝ) < 1 / 3) :
    endTime t = 0 := by
  apply Subtype.ext
  change max 0 (min 1 (3 * (t : ℝ) - 1)) = 0
  exact max_eq_left ((min_le_right _ _).trans (by linarith))

theorem endTime_eq_one_of_gt (t : unitInterval) (ht : 2 / 3 < (t : ℝ)) :
    endTime t = 1 := by
  apply Subtype.ext
  change max 0 (min 1 (3 * (t : ℝ) - 1)) = 1
  rw [min_eq_left (by linarith : (1 : ℝ) ≤ 3 * (t : ℝ) - 1)]
  norm_num

def twoEndedSlide (s : unitInterval) (p : HandlePrism) : HandlePrism :=
  (⟨(1 - (s : ℝ)) * (p.1 : ℝ) + (s : ℝ) * (endTime p.1 : ℝ), by
      have h := (convex_Icc (0 : ℝ) 1) p.1.property (endTime p.1).property
        (sub_nonneg.mpr s.property.2) s.property.1 (sub_add_cancel 1 (s : ℝ))
      simpa only [smul_eq_mul] using h⟩, p.2)

theorem continuous_twoEndedSlide :
    Continuous (fun z : unitInterval × HandlePrism => twoEndedSlide z.1 z.2) := by
  have hs : Continuous (fun z : unitInterval × HandlePrism => (z.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have ht : Continuous (fun z : unitInterval × HandlePrism => (z.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have he : Continuous (fun z : unitInterval × HandlePrism => (endTime z.2.1 : ℝ)) :=
    continuous_subtype_val.comp
      (continuous_endTime.comp (continuous_fst.comp continuous_snd))
  exact ((((continuous_const.sub hs).mul ht).add (hs.mul he)).subtype_mk _).prodMk
    (continuous_snd.comp continuous_snd)

@[simp] theorem twoEndedSlide_zero (p : HandlePrism) : twoEndedSlide 0 p = p := by
  apply Prod.ext
  · apply Subtype.ext
    simp [twoEndedSlide]
  · rfl

@[simp] theorem twoEndedSlide_one (p : HandlePrism) :
    twoEndedSlide 1 p = (endTime p.1, p.2) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [twoEndedSlide]
  · rfl

@[simp] theorem twoEndedSlide_bottom (s : unitInterval) (d : CoreBall) :
    twoEndedSlide s (0, d) = (0, d) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [twoEndedSlide]
  · rfl

@[simp] theorem twoEndedSlide_top (s : unitInterval) (d : CoreBall) :
    twoEndedSlide s (1, d) = (1, d) := by
  apply Prod.ext
  · apply Subtype.ext
    simp [twoEndedSlide]
  · rfl

theorem twoEndedSlide_mem_outer (s : unitInterval) (p : HandlePrism)
    (hp : (p.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.1 : ℝ)) :
    ((twoEndedSlide s p).1 : ℝ) < 1 / 3 ∨
      2 / 3 < ((twoEndedSlide s p).1 : ℝ) := by
  rcases hp with hp | hp
  · left
    have he : (endTime p.1 : ℝ) = 0 := congrArg Subtype.val (endTime_eq_zero_of_lt p.1 hp)
    change (1 - (s : ℝ)) * (p.1 : ℝ) + (s : ℝ) * (endTime p.1 : ℝ) < 1 / 3
    rw [he]
    nlinarith [mul_nonneg s.property.1 p.1.property.1]
  · right
    have he : (endTime p.1 : ℝ) = 1 := congrArg Subtype.val (endTime_eq_one_of_gt p.1 hp)
    change 2 / 3 < (1 - (s : ℝ)) * (p.1 : ℝ) + (s : ℝ) * (endTime p.1 : ℝ)
    rw [he]
    nlinarith [mul_nonneg s.property.1 (sub_nonneg.mpr p.1.property.2)]

variable {Y : Type*} [TopologicalSpace Y] {C B : Set Y}

def twoEndedPrismPart (e : HandlePrism ≃ₜ B) : Set Y :=
  (fun p : HandlePrism => (e p : Y)) ''
    {p | (p.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.1 : ℝ)}

def twoEndedPrismExtension (C : Set Y) (e : HandlePrism ≃ₜ B) : Set Y :=
  C ∪ twoEndedPrismPart e

theorem twoEndedPrismPart_subset (e : HandlePrism ≃ₜ B) : twoEndedPrismPart e ⊆ B := by
  rintro x ⟨p, hp, rfl⟩
  exact (e p).property

theorem mem_twoEndedPrismPart_iff (e : HandlePrism ≃ₜ B) (p : HandlePrism) :
    (e p : Y) ∈ twoEndedPrismPart e ↔
      (p.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.1 : ℝ) := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := e.injective (Subtype.ext heq)
    change (q.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (q.1 : ℝ) at hq
    simpa only [hp] using hq
  · intro hp
    exact ⟨p, hp, rfl⟩

theorem mem_twoEndedPrismExtension_iff (e : HandlePrism ≃ₜ B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1)
    (p : HandlePrism) :
    (e p : Y) ∈ twoEndedPrismExtension C e ↔
      (p.1 : ℝ) < 1 / 3 ∨ 2 / 3 < (p.1 : ℝ) := by
  constructor
  · rintro (hp | hp)
    · rcases (hends p).mp hp with ht | ht
      · left
        rw [ht]
        norm_num
      · right
        rw [ht]
        norm_num
    · exact (mem_twoEndedPrismPart_iff e p).mp hp
  · intro hp
    exact Or.inr ((mem_twoEndedPrismPart_iff e p).mpr hp)

noncomputable def twoEndedPrismStrongDeformationRetract
    (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    Homotopy.StrongDeformationRetract
      ({x : twoEndedPrismExtension C e | (x : Y) ∈ C} :
        Set (twoEndedPrismExtension C e)) := by
  let S := twoEndedPrismExtension C e
  let G : C(unitInterval × B, B) :=
    ⟨fun z => e (twoEndedSlide z.1 (e.symm z.2)),
      e.continuous.comp (continuous_twoEndedSlide.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  have hG₀ (x : B) : G (0, x) = x := by
    change e (twoEndedSlide 0 (e.symm x)) = x
    rw [twoEndedSlide_zero, e.apply_symm_apply]
  have hGfix (s : unitInterval) (x : B) (hx : (x : Y) ∈ C) : G (s, x) = x := by
    have hzero := (hends (e.symm x)).mp (by simpa using hx)
    change e (twoEndedSlide s (e.symm x)) = x
    rcases hzero with hzero | hone
    · have hp : e.symm x = (0, (e.symm x).2) := Prod.ext hzero rfl
      rw [hp, twoEndedSlide_bottom]
      exact (congrArg e hp.symm).trans (e.apply_symm_apply x)
    · have hp : e.symm x = (1, (e.symm x).2) := Prod.ext hone rfl
      rw [hp, twoEndedSlide_top]
      exact (congrArg e hp.symm).trans (e.apply_symm_apply x)
  have hGmem (s : unitInterval) (x : B) (hx : (x : Y) ∈ S) :
      (G (s, x) : Y) ∈ S := by
    have ht : ((e.symm x).1 : ℝ) < 1 / 3 ∨ 2 / 3 < ((e.symm x).1 : ℝ) :=
      (mem_twoEndedPrismExtension_iff e hends (e.symm x)).mp (by simpa using hx)
    change (e (twoEndedSlide s (e.symm x)) : Y) ∈ twoEndedPrismExtension C e
    exact (mem_twoEndedPrismExtension_iff e hends _).mpr (twoEndedSlide_mem_outer s _ ht)
  have hG₁ (x : B) (hx : (x : Y) ∈ S) : (G (1, x) : Y) ∈ C := by
    have ht : ((e.symm x).1 : ℝ) < 1 / 3 ∨ 2 / 3 < ((e.symm x).1 : ℝ) :=
      (mem_twoEndedPrismExtension_iff e hends (e.symm x)).mp (by simpa using hx)
    change (e (twoEndedSlide 1 (e.symm x)) : Y) ∈ C
    apply (hends _).mpr
    rw [twoEndedSlide_one]
    rcases ht with ht | ht
    · exact Or.inl (endTime_eq_zero_of_lt _ ht)
    · exact Or.inr (endTime_eq_one_of_gt _ ht)
  let A : Bool → Set (unitInterval × S)
    | false => {z | (z.2 : Y) ∈ C}
    | true => {z | (z.2 : Y) ∈ B}
  let φ : ∀ i : Bool, C(A i, S) := fun i => by
    cases i with
    | false => exact ⟨fun z => z.val.2, continuous_snd.comp continuous_subtype_val⟩
    | true =>
      exact ⟨fun z => ⟨(G (z.val.1, ⟨z.val.2, z.property⟩) : Y),
          hGmem z.val.1 ⟨z.val.2, z.property⟩ z.val.2.property⟩,
        Continuous.subtype_mk (continuous_subtype_val.comp
          (G.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_subtype_val.comp
              (continuous_snd.comp continuous_subtype_val)).subtype_mk _)))) _⟩
  have hφ : ∀ (i j : Bool) (z : unitInterval × S)
      (hi : z ∈ A i) (hj : z ∈ A j), φ i ⟨z, hi⟩ = φ j ⟨z, hj⟩ := by
    intro i j z hi hj
    cases i <;> cases j
    · rfl
    · apply Subtype.ext
      exact (congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hj⟩ hi)).symm
    · apply Subtype.ext
      exact congrArg (fun z : B => (z : Y)) (hGfix z.1 ⟨z.2, hi⟩ hj)
    · rfl
  have hcover : ⋃ i : Bool, A i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro z
    rcases z.2.property with hz | hz
    · exact mem_iUnion.mpr ⟨false, hz⟩
    · exact mem_iUnion.mpr ⟨true, twoEndedPrismPart_subset e hz⟩
  have hclosed : ∀ i : Bool, IsClosed (A i) := by
    intro i
    cases i
    · exact hC.preimage (continuous_subtype_val.comp continuous_snd)
    · exact hB.preimage (continuous_subtype_val.comp continuous_snd)
  let F : C(unitInterval × S, S) :=
    ContinuousMap.liftClosedCover A φ hφ hcover hclosed (locallyFinite_of_finite _)
  have hFC (s : unitInterval) (x : S) (hx : (x : Y) ∈ C) : F (s, x) = x := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := false) ⟨(s, x), hx⟩
  have hFB (s : unitInterval) (x : S) (hx : (x : Y) ∈ B) :
      F (s, x) = ⟨(G (s, ⟨x, hx⟩) : Y), hGmem s ⟨x, hx⟩ x.property⟩ := by
    exact ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
      (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
      (i := true) ⟨(s, x), hx⟩
  have hF₀ (x : S) : F (0, x) = x := by
    rcases x.property with hx | hx
    · exact hFC 0 x hx
    · rw [hFB 0 x (twoEndedPrismPart_subset e hx)]
      apply Subtype.ext
      exact congrArg (fun z : B => (z : Y)) (hG₀ ⟨x, twoEndedPrismPart_subset e hx⟩)
  have hF₁ (x : S) : (F (1, x) : Y) ∈ C := by
    rcases x.property with hx | hx
    · rw [hFC 1 x hx]
      exact hx
    · rw [hFB 1 x (twoEndedPrismPart_subset e hx)]
      exact hG₁ ⟨x, twoEndedPrismPart_subset e hx⟩ x.property
  exact {
    retraction := ⟨fun x => ⟨F (1, x), hF₁ x⟩,
      (F.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
    homotopy := {
      toHomotopy := {
        toContinuousMap := F
        map_zero_left := hF₀
        map_one_left := fun _ => rfl }
      prop' := fun s x hx => hFC s x hx }
  }

def twoEndedPrismBaseSubtypeHomeomorph (e : HandlePrism ≃ₜ B) :
    {x : twoEndedPrismExtension C e // (x : Y) ∈ C} ≃ₜ C where
  toFun x := ⟨x.val.val, x.property⟩
  invFun x := ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

noncomputable def twoEndedPrismHomotopyEquiv
    (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    C ≃ₕ twoEndedPrismExtension C e :=
  ((twoEndedPrismStrongDeformationRetract e hC hB hends).toHomotopyEquiv.trans
    (twoEndedPrismBaseSubtypeHomeomorph (C := C) e).toHomotopyEquiv).symm

@[simp] theorem twoEndedPrismHomotopyEquiv_apply
    (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) (x : C) :
    (twoEndedPrismHomotopyEquiv e hC hB hends x : Y) = (x : Y) := rfl

theorem twoEndedPrismHomotopyEquiv_toFun
    (e : HandlePrism ≃ₜ B) (hC : IsClosed C) (hB : IsClosed B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1) :
    (twoEndedPrismHomotopyEquiv e hC hB hends).toFun =
      (ContinuousMap.inclusion (subset_union_left : C ⊆ twoEndedPrismExtension C e)) := rfl

end RauzyN4.TwoEndedPrismRetraction
