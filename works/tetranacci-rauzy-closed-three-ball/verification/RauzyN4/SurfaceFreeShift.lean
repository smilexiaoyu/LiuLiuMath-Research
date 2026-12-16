import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.Tactic

/-! A genuine automorphism of a free group, built from explicit generator
images and an explicit inverse. No injectivity or independence is assumed. -/
noncomputable section
namespace RauzyN4.SurfaceFreeShift
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

abbrev Basis (A : Type*) := Option (ℤ × A)
abbrev F (A : Type*) := FreeGroup (Basis A)

def letter {A : Type*} (k : ℤ) (a : A) : F A := FreeGroup.of (some (k,a))
def meridian {A : Type*} : F A := FreeGroup.of none

def layer {A : Type*} (k : ℤ) : FreeGroup A →* F A :=
  FreeGroup.map (fun a => some (k,a))

def forward {A : Type*} (twisted : Bool) (w : FreeGroup A) : F A →* F A :=
  FreeGroup.lift (fun s => match s with
    | none => (layer 0 w)⁻¹ * (if twisted then meridian⁻¹ else meridian)
    | some (k,a) => letter (k+1) a)

def backward {A : Type*} (twisted : Bool) (w : FreeGroup A) : F A →* F A :=
  FreeGroup.lift (fun s => match s with
    | none => if twisted then meridian⁻¹ * (layer (-1) w)⁻¹ else layer (-1) w * meridian
    | some (k,a) => letter (k-1) a)

@[simp] theorem forward_letter {A : Type*} (twisted : Bool) (w : FreeGroup A)
    (k : ℤ) (a : A) : forward twisted w (letter k a) = letter (k+1) a :=
  FreeGroup.lift_apply_of

@[simp] theorem backward_letter {A : Type*} (twisted : Bool) (w : FreeGroup A)
    (k : ℤ) (a : A) : backward twisted w (letter k a) = letter (k-1) a :=
  FreeGroup.lift_apply_of

@[simp] theorem forward_meridian {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    forward twisted w meridian = (layer 0 w)⁻¹ *
      (if twisted then meridian⁻¹ else meridian) := FreeGroup.lift_apply_of

@[simp] theorem backward_meridian {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    backward twisted w meridian =
      if twisted then meridian⁻¹ * (layer (-1) w)⁻¹ else layer (-1) w * meridian :=
  FreeGroup.lift_apply_of

@[simp] theorem forward_layer {A : Type*} (twisted : Bool) (w u : FreeGroup A) (k : ℤ) :
    forward twisted w (layer k u) = layer (k+1) u := by
  have he : (forward twisted w).comp (layer k) = layer (k+1) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  exact DFunLike.congr_fun he u

@[simp] theorem backward_layer {A : Type*} (twisted : Bool) (w u : FreeGroup A) (k : ℤ) :
    backward twisted w (layer k u) = layer (k-1) u := by
  have he : (backward twisted w).comp (layer k) = layer (k-1) := by
    apply FreeGroup.ext_hom
    intro a
    rfl
  exact DFunLike.congr_fun he u

theorem backward_forward {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    (backward twisted w).comp (forward twisted w) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  cases a with
  | none =>
    change backward twisted w (forward twisted w meridian) = meridian
    cases twisted <;> simp [forward_meridian,backward_meridian]
  | some p =>
    rcases p with ⟨k,a⟩
    change backward twisted w (forward twisted w (letter k a)) = letter k a
    simp

theorem forward_backward {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    (forward twisted w).comp (backward twisted w) = MonoidHom.id _ := by
  apply FreeGroup.ext_hom
  intro a
  cases a with
  | none =>
    change forward twisted w (backward twisted w meridian) = meridian
    cases twisted <;> simp [forward_meridian,backward_meridian]
  | some p =>
    rcases p with ⟨k,a⟩
    change forward twisted w (backward twisted w (letter k a)) = letter k a
    simp

def shift {A : Type*} (twisted : Bool) (w : FreeGroup A) : MulAut (F A) where
  toFun := forward twisted w
  invFun := backward twisted w
  left_inv u := DFunLike.congr_fun (backward_forward twisted w) u
  right_inv u := DFunLike.congr_fun (forward_backward twisted w) u
  map_mul' := (forward twisted w).map_mul

def action {A : Type*} (twisted : Bool) (w : FreeGroup A) :
    Multiplicative ℤ →* MulAut (F A) where
  toFun n := shift twisted w ^ Multiplicative.toAdd n
  map_one' := zpow_zero _
  map_mul' n m := zpow_add _ _ _

abbrev Model {A : Type*} (twisted : Bool) (w : FreeGroup A) :=
  F A ⋊[action twisted w] Multiplicative ℤ

end RauzyN4.SurfaceFreeShift
