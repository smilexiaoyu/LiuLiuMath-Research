import RauzyN4.BingClosedCoverPoleHomotopy

noncomputable section
open Set Metric Topology Classical
open scoped ContinuousMap

namespace RauzyN4.BingCapCrush
open BingOriginalSphereRetraction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

variable (h : C(S2,ℝ)) (r : ℝ) (N S : S2)
  (R : C(↥{q : S2 | q ≠ S ∧ q ≠ N}, ↥{q : S2 | h q = r}))

/-- The given retraction of the twice punctured sphere, as a total function. -/
def total (y : S2) : S2 := if hy : y ≠ S ∧ y ≠ N then (R ⟨y,hy⟩).val else y

/-- Keep the closed cap above the level and retract the rest onto the level. -/
def up (y : S2) : S2 := if r ≤ h y then y else total h r N S R y

/-- Keep the closed cap below the level and retract the rest onto the level. -/
def down (y : S2) : S2 := if h y ≤ r then y else total h r N S R y

variable {h r N S R}

theorem total_continuousOn : ContinuousOn (total h r N S R) {q : S2 | q ≠ S ∧ q ≠ N} := by
  rw [continuousOn_iff_continuous_domRestrict]
  have he : ({q : S2 | q ≠ S ∧ q ≠ N}).domRestrict (total h r N S R) = fun y => (R y).val := by
    funext y
    change (if hy : y.val ≠ S ∧ y.val ≠ N then (R ⟨y.val,hy⟩).val else y.val) = (R y).val
    rw [dif_pos (show y.val ≠ S ∧ y.val ≠ N from y.property)]
  rw [he]
  exact continuous_subtype_val.comp R.continuous

theorem total_level (y : S2) (hS : y ≠ S) (hN : y ≠ N) : h (total h r N S R y) = r := by
  change h (if hy : y ≠ S ∧ y ≠ N then (R ⟨y,hy⟩).val else y) = r
  rw [dif_pos ⟨hS,hN⟩]
  exact (R ⟨y,hS,hN⟩).property

theorem total_eq (y : S2) (hy : y ≠ S ∧ y ≠ N) : total h r N S R y = (R ⟨y,hy⟩).val := by
  change (if hy : y ≠ S ∧ y ≠ N then (R ⟨y,hy⟩).val else y) = _
  rw [dif_pos hy]

theorem total_fixed (hS : h S < r) (hN : r < h N)
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val)
    (y : S2) (hy : h y = r) : total h r N S R y = y := by
  have hyS : y ≠ S := fun e => hS.ne ((congrArg h e).symm.trans hy)
  have hyN : y ≠ N := fun e => hN.ne' ((congrArg h e).symm.trans hy)
  rw [total_eq y ⟨hyS,hyN⟩]
  exact hfix ⟨y,hyS,hyN⟩ hy

theorem up_of_le (y : S2) (hy : r ≤ h y) : up h r N S R y = y := if_pos hy

theorem up_of_lt (y : S2) (hy : h y < r) : up h r N S R y = total h r N S R y :=
  if_neg (not_le.mpr hy)

theorem down_of_le (y : S2) (hy : h y ≤ r) : down h r N S R y = y := if_pos hy

theorem down_of_lt (y : S2) (hy : r < h y) : down h r N S R y = total h r N S R y :=
  if_neg (not_le.mpr hy)

theorem up_height (hN : r < h N) (y : S2) (hyS : y ≠ S) : r ≤ h (up h r N S R y) := by
  by_cases hy : r ≤ h y
  · rw [up_of_le y hy]; exact hy
  · have hlt := not_le.mp hy
    rw [up_of_lt y hlt,total_level y hyS (fun e => by rw [e] at hlt; linarith)]

theorem down_height (hS : h S < r) (y : S2) (hyN : y ≠ N) : h (down h r N S R y) ≤ r := by
  by_cases hy : h y ≤ r
  · rw [down_of_le y hy]; exact hy
  · have hlt := not_le.mp hy
    rw [down_of_lt y hlt,total_level y (fun e => by rw [e] at hlt; linarith) hyN]

/-- A point moved by either crush is moved to its image under the given retraction. -/
theorem up_moved (y : S2) (hm : up h r N S R y ≠ y) :
    h y < r ∧ ∃ hy : y ≠ S ∧ y ≠ N, up h r N S R y = (R ⟨y,hy⟩).val := by
  have hlt : h y < r := by
    by_contra hn
    exact hm (up_of_le y (not_lt.mp hn))
  refine ⟨hlt,?_⟩
  by_cases hy : y ≠ S ∧ y ≠ N
  · exact ⟨hy,(up_of_lt y hlt).trans (total_eq y hy)⟩
  · exfalso
    apply hm
    rw [up_of_lt y hlt]
    change (if hy : y ≠ S ∧ y ≠ N then (R ⟨y,hy⟩).val else y) = y
    rw [dif_neg hy]

theorem down_moved (y : S2) (hm : down h r N S R y ≠ y) :
    r < h y ∧ ∃ hy : y ≠ S ∧ y ≠ N, down h r N S R y = (R ⟨y,hy⟩).val := by
  have hlt : r < h y := by
    by_contra hn
    exact hm (down_of_le y (not_lt.mp hn))
  refine ⟨hlt,?_⟩
  by_cases hy : y ≠ S ∧ y ≠ N
  · exact ⟨hy,(down_of_lt y hlt).trans (total_eq y hy)⟩
  · exfalso
    apply hm
    rw [down_of_lt y hlt]
    change (if hy : y ≠ S ∧ y ≠ N then (R ⟨y,hy⟩).val else y) = y
    rw [dif_neg hy]

theorem up_continuousOn (hS : h S < r) (hN : r < h N)
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val) :
    ContinuousOn (up h r N S R) {y : S2 | y ≠ S} := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun y : ↥{y : S2 | y ≠ S} =>
    if r ≤ h y.val then y.val else total h r N S R y.val)
  refine continuous_if_le (f := fun _ : ↥{y : S2 | y ≠ S} => r)
    (g := fun y : ↥{y : S2 | y ≠ S} => h y.val) (f' := fun y => y.val)
    (g' := fun y => total h r N S R y.val) continuous_const
    (h.continuous.comp continuous_subtype_val) continuous_subtype_val.continuousOn ?_ ?_
  · refine total_continuousOn.comp continuous_subtype_val.continuousOn ?_
    intro y hy
    exact ⟨y.property,fun e => by
      have hy' : h y.val ≤ r := hy
      rw [e] at hy'
      linarith⟩
  · intro y hy
    exact (total_fixed hS hN hfix y.val hy.symm).symm

theorem down_continuousOn (hS : h S < r) (hN : r < h N)
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val) :
    ContinuousOn (down h r N S R) {y : S2 | y ≠ N} := by
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun y : ↥{y : S2 | y ≠ N} =>
    if h y.val ≤ r then y.val else total h r N S R y.val)
  refine continuous_if_le (f := fun y : ↥{y : S2 | y ≠ N} => h y.val)
    (g := fun _ : ↥{y : S2 | y ≠ N} => r) (f' := fun y => y.val)
    (g' := fun y => total h r N S R y.val)
    (h.continuous.comp continuous_subtype_val) continuous_const
    continuous_subtype_val.continuousOn ?_ ?_
  · refine total_continuousOn.comp continuous_subtype_val.continuousOn ?_
    intro y hy
    exact ⟨fun e => by
      have hy' : r ≤ h y.val := hy
      rw [e] at hy'
      linarith,y.property⟩
  · intro y hy
    exact (total_fixed hS hN hfix y.val hy).symm

/-- Crush the two closed pieces of a cover into the two closed caps. The old map may cross
the level arbitrarily often inside either piece; only the pole of the opposite cap is
excluded there. The result is homotopic to the old map by a homotopy that is stationary
wherever nothing is changed. -/
theorem exists_two_cap_crush {X : Type*} [TopologicalSpace X] (f : C(X,S2)) (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (cover : A ∪ B = univ)
    (hS : h S < r) (hN : r < h N)
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val)
    (fA : ∀ x ∈ A, f x ≠ S) (fB : ∀ x ∈ B, f x ≠ N) (seam : ∀ x ∈ A ∩ B, h (f x) = r) :
    ∃ g : C(X,S2), (∀ x ∈ A, g x = up h r N S R (f x)) ∧
      (∀ x ∈ B, g x = down h r N S R (f x)) ∧
      ∃ H : f.Homotopy g, ∀ x : X, g x = f x → ∀ t : unitInterval, H (t,x) = f x := by
  let φ : X → S2 := fun x => if x ∈ A then up h r N S R (f x) else down h r N S R (f x)
  have onB (x : X) (hx : x ∈ B) : φ x = down h r N S R (f x) := by
    by_cases hxA : x ∈ A
    · have hl := seam x ⟨hxA,hx⟩
      change (if x ∈ A then up h r N S R (f x) else down h r N S R (f x)) = _
      rw [if_pos hxA,up_of_le _ hl.ge,down_of_le _ hl.le]
    · exact if_neg hxA
  have cA : ContinuousOn φ A :=
    ((up_continuousOn hS hN hfix).comp f.continuous.continuousOn (fun x hx => fA x hx)).congr
      (fun x hx => if_pos hx)
  have cB : ContinuousOn φ B :=
    ((down_continuousOn hS hN hfix).comp f.continuous.continuousOn (fun x hx => fB x hx)).congr
      (fun x hx => onB x hx)
  have hc : Continuous φ := by
    rw [← continuousOn_univ]
    exact cover ▸ cA.union_of_isClosed cB hA hB
  let g : C(X,S2) := ⟨φ,hc⟩
  have gA (x : X) (hx : x ∈ A) : g x = up h r N S R (f x) := if_pos hx
  have gB (x : X) (hx : x ∈ B) : g x = down h r N S R (f x) := onB x hx
  refine ⟨g,gA,gB,?_⟩
  apply BingClosedCoverPoleHomotopy.homotopy_of_closed_cover f g A B hA hB cover S N fA ?_ fB ?_ ?_
  · intro x hx e
    have hh := up_height (R := R) hN (f x) (fA x hx)
    rw [← gA x hx,e] at hh
    linarith
  · intro x hx e
    have hh := down_height (R := R) hS (f x) (fB x hx)
    rw [← gB x hx,e] at hh
    linarith
  · intro x hx
    rw [gA x hx.1]
    exact up_of_le _ (seam x hx).ge

/-- Send one closed set into the level by the given retraction and fix every source point
of the complementary closed set. The crushed set may be arbitrarily wide and may lie on
either side; its old image only has to miss both poles and to be on the level along the
common part of the two closed sets. -/
theorem exists_pocket_crush {X : Type*} [TopologicalSpace X] (f : C(X,S2)) (A B : Set X)
    (hA : IsClosed A) (hB : IsClosed B) (cover : A ∪ B = univ)
    (hS : h S < r) (hN : r < h N)
    (hfix : ∀ q : ↥{q : S2 | q ≠ S ∧ q ≠ N}, h q.val = r → (R q).val = q.val)
    (fA : ∀ x ∈ A, f x ≠ S ∧ f x ≠ N) (seam : ∀ x ∈ A ∩ B, h (f x) = r) :
    ∃ g : C(X,S2), (∀ x ∈ A, g x = total h r N S R (f x)) ∧ (∀ x ∈ A, h (g x) = r) ∧
      (∀ x ∈ B, g x = f x) ∧
      ∃ H : f.Homotopy g, ∀ x : X, g x = f x → ∀ t : unitInterval, H (t,x) = f x := by
  let φ : X → S2 := fun x => if x ∈ A then total h r N S R (f x) else f x
  have onB (x : X) (hx : x ∈ B) : φ x = f x := by
    by_cases hxA : x ∈ A
    · change (if x ∈ A then total h r N S R (f x) else f x) = _
      rw [if_pos hxA,total_fixed hS hN hfix _ (seam x ⟨hxA,hx⟩)]
    · exact if_neg hxA
  have cA : ContinuousOn φ A :=
    (total_continuousOn.comp f.continuous.continuousOn (fun x hx => fA x hx)).congr
      (fun x hx => if_pos hx)
  have cB : ContinuousOn φ B := f.continuous.continuousOn.congr (fun x hx => onB x hx)
  have hc : Continuous φ := by
    rw [← continuousOn_univ]
    exact cover ▸ cA.union_of_isClosed cB hA hB
  let g : C(X,S2) := ⟨φ,hc⟩
  have gA (x : X) (hx : x ∈ A) : g x = total h r N S R (f x) := if_pos hx
  have level (x : X) (hx : x ∈ A) : h (g x) = r := by
    rw [gA x hx]
    exact total_level _ (fA x hx).1 (fA x hx).2
  refine ⟨g,gA,level,onB,?_⟩
  apply BingClosedCoverPoleHomotopy.homotopy_of_closed_support f g A B hA hB cover S
    (fun x hx => (fA x hx).1) ?_ onB
  intro x hx e
  have hh := level x hx
  rw [e] at hh
  linarith

end RauzyN4.BingCapCrush
