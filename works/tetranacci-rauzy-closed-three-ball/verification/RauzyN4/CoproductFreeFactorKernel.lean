import RauzyN4.CoproductCocycleKernelFree

/-! The kernel of (* i, H i) * FreeGroup J → G is free when the maps
H i → G are injective. The free factor may map arbitrarily, including
trivial generators or generators with finite-order images. Thus this
applies to the ACTUAL graph-of-spaces source without cyclic normalization.
It does not assert that this kernel is trivial or that filling cavities
preserves the source fundamental group. -/
noncomputable section
open Monoid Set
namespace RauzyN4.CoproductFreeFactorKernel
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

universe u v w
variable {G : Type v} {J : Type u} [Group G]
abbrev Code (G J : Type*) := FreeGroup (G × Option J)

def shift (g : G) : Code G J →* Code G J :=
  FreeGroup.map (fun x : G × Option J => (g * x.1, x.2))

@[simp] theorem shift_of (g u : G) (j : Option J) :
    shift g (FreeGroup.of (u, j)) = FreeGroup.of (g * u, j) :=
  FreeGroup.map.of

theorem shift_mul (g h : G) (x : Code G J) :
    shift (g * h) x = shift g (shift h x) := by
  have he : shift (J := J) (g * h) = (shift g).comp (shift h) := by
    apply FreeGroup.ext_hom
    rintro ⟨u, j⟩
    simp only [MonoidHom.comp_apply, shift_of, mul_assoc]
  exact DFunLike.congr_fun he x

theorem shift_one (x : Code G J) : shift (1 : G) x = x := by
  have he : shift (J := J) (1 : G) = MonoidHom.id (Code G J) := by
    apply FreeGroup.ext_hom
    rintro ⟨u, j⟩
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, shift_of, one_mul]
  exact DFunLike.congr_fun he x

def shiftAut (g : G) : MulAut (Code G J) where
  toFun := shift g
  invFun := shift g⁻¹
  left_inv x := by rw [← shift_mul, inv_mul_cancel, shift_one]
  right_inv x := by rw [← shift_mul, mul_inv_cancel, shift_one]
  map_mul' := (shift g).map_mul

def action : G →* MulAut (Code G J) where
  toFun := shiftAut
  map_one' := by ext x; exact shift_one x
  map_mul' g h := by ext x; exact shift_mul g h x

/-- Forget the target-group coordinate but retain every actual graph letter. -/
def erase : Code G J →* FreeGroup J :=
  FreeGroup.lift (fun x => match x.2 with | none => 1 | some j => FreeGroup.of j)

@[simp] theorem erase_of (g : G) (j : Option J) :
    erase (FreeGroup.of (g, j)) =
      (match j with | none => 1 | some k => FreeGroup.of k) :=
  FreeGroup.lift_apply_of

theorem erase_shift (g : G) (x : Code G J) : erase (shift g x) = erase x := by
  have he : (erase (G := G) (J := J)).comp (shift g) = erase := by
    apply FreeGroup.ext_hom
    rintro ⟨u, j⟩
    simp only [MonoidHom.comp_apply, shift_of, erase_of]
  exact DFunLike.congr_fun he x

def eraseSemidirect : (Code G J ⋊[action] G) →* FreeGroup J where
  toFun x := erase x.left
  map_one' := map_one erase
  map_mul' x y := by
    change erase (x.left * shift x.right y.left) = erase x.left * erase y.left
    rw [map_mul, erase_shift]

def freeCocycle (t : J → G) : FreeGroup J →* (Code G J ⋊[action] G) :=
  FreeGroup.lift (fun j => ⟨FreeGroup.of ((1 : G), some j), t j⟩)

theorem erase_freeCocycle (t : J → G) (w : FreeGroup J) :
    erase (freeCocycle t w).left = w := by
  have he : eraseSemidirect.comp (freeCocycle t) = MonoidHom.id (FreeGroup J) := by
    apply FreeGroup.ext_hom
    intro j
    simp [freeCocycle, eraseSemidirect, erase]
  exact DFunLike.congr_fun he w

theorem freeCocycle_left_ne_one (t : J → G) (w : FreeGroup J) (hw : w ≠ 1) :
    (freeCocycle t w).left ≠ 1 := by
  intro h
  apply hw
  rw [← erase_freeCocycle t w, h, map_one]

theorem right_freeCocycle (t : J → G) :
    SemidirectProduct.rightHom.comp (freeCocycle t) = FreeGroup.lift t := by
  apply FreeGroup.ext_hom
  intro j
  simp [freeCocycle]

def pieceCocycle {H : Type*} [Group H] (f : H →* G) :
    H →* (Code G J ⋊[action] G) where
  toFun h := ⟨(FreeGroup.of ((1 : G), (none : Option J)))⁻¹ *
    FreeGroup.of (f h, (none : Option J)), f h⟩
  map_one' := by ext <;> simp
  map_mul' h k := by
    apply SemidirectProduct.ext
    · change (FreeGroup.of ((1 : G), (none : Option J)))⁻¹ *
        FreeGroup.of (f (h * k), (none : Option J)) =
        ((FreeGroup.of ((1 : G), (none : Option J)))⁻¹ *
          FreeGroup.of (f h, (none : Option J))) *
        shift (f h) ((FreeGroup.of ((1 : G), (none : Option J)))⁻¹ *
          FreeGroup.of (f k, (none : Option J)))
      simp only [map_mul, map_inv, shift_of, mul_one]
      group
    · exact f.map_mul h k

theorem pieceCocycle_left_ne_one {H : Type*} [Group H] (f : H →* G)
    (hf : Function.Injective f) (h : H) (hh : h ≠ 1) :
    (pieceCocycle (J := J) f h).left ≠ 1 := by
  intro he
  have hx : FreeGroup.of (f h, (none : Option J)) =
      FreeGroup.of ((1 : G), (none : Option J)) := (inv_mul_eq_one.mp he).symm
  have hy : f h = 1 := congrArg Prod.fst (FreeGroup.of_injective hx)
  exact hh (hf (hy.trans (map_one f).symm))

variable {I : Type w} (H : I → Type u) [∀ i, Group (H i)]

def Factors (J : Type u) : Option I → Type u
  | none => FreeGroup J
  | some i => H i

instance factorGroup (k : Option I) : Group (Factors H J k) := by
  cases k <;> dsimp [Factors] <;> infer_instance

variable {H}
variable (f : ∀ i, H i →* G) (t : J → G)

def factorMap : ∀ k : Option I, Factors H J k →* G
  | none => FreeGroup.lift t
  | some i => f i

def evaluation : CoprodI (Factors H J) →* G := CoprodI.lift (factorMap f t)

@[simp] theorem evaluation_of_piece (i : I) (h : H i) :
    evaluation f t (CoprodI.of (i := some i) h) = f i h :=
  CoprodI.lift_of _ _

@[simp] theorem evaluation_of_free (w : FreeGroup J) :
    evaluation f t (CoprodI.of (i := none) w) = FreeGroup.lift t w :=
  CoprodI.lift_of _ _

def localCocycle : ∀ k : Option I, Factors H J k →* (Code G J ⋊[action] G)
  | none => freeCocycle t
  | some i => pieceCocycle (f i)

theorem actual_evaluation :
    CoproductCocycleKernelFree.evaluation (fun _ : Option I => action)
      (localCocycle f t) = evaluation f t := by
  apply CoprodI.ext_hom
  intro k
  cases k with
  | none => exact right_freeCocycle t
  | some i => ext h; rfl

theorem local_left_ne_one (hf : ∀ i, Function.Injective (f i))
    (k : Option I) (h : Factors H J k) (hh : h ≠ 1) :
    (localCocycle f t k h).left ≠ 1 := by
  cases k with
  | none => exact freeCocycle_left_ne_one t h hh
  | some i => exact pieceCocycle_left_ne_one (f i) (hf i) h hh

/-- Faithful geometric pieces and an arbitrary actual graph evaluation.
No nontriviality, infinite-order, or independence condition is imposed on t. -/
theorem kernel_isFree (hf : ∀ i, Function.Injective (f i)) :
    IsFreeGroup (evaluation f t).ker := by
  rw [← actual_evaluation f t]
  exact CoproductCocycleKernelFree.kernel_isFree
    (fun _ : Option I => action) (localCocycle f t) (local_left_ne_one f t hf)

end RauzyN4.CoproductFreeFactorKernel
