import RauzyN4.FreeCocycleNormalForm

/-! A free-kernel criterion for an actual free-product source. Each factor
has its own cocycle with nontrivial left coordinate on nonidentity words.
The evaluation itself need NOT be injective on every factor. This permits
an arbitrary evaluation on a genuinely free graph factor. -/
noncomputable section
open Monoid Set
namespace RauzyN4.CoproductCocycleKernelFree
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {I G : Type*} [Group G]
variable {F : I → Type*} [∀ i, Group (F i)]
variable (a : ∀ i, G →* MulAut (F i))

def shift (g : G) : CoprodI F →* CoprodI F :=
  CoprodI.lift (fun i => (CoprodI.of (i := i)).comp (a i g).toMonoidHom)

@[simp] theorem shift_of (g : G) (i : I) (x : F i) :
    shift a g (CoprodI.of x) = CoprodI.of (a i g x) :=
  CoprodI.lift_of _ _

theorem shift_mul (g h : G) (x : CoprodI F) :
    shift a (g * h) x = shift a g (shift a h x) := by
  have he : shift a (g * h) = (shift a g).comp (shift a h) := by
    apply CoprodI.ext_hom
    intro i
    ext y
    simp only [MonoidHom.comp_apply, shift_of]
    exact congrArg (CoprodI.of (i := i)) (DFunLike.congr_fun ((a i).map_mul g h) y)
  exact DFunLike.congr_fun he x

theorem shift_one (x : CoprodI F) : shift a (1 : G) x = x := by
  have he : shift a (1 : G) = MonoidHom.id (CoprodI F) := by
    apply CoprodI.ext_hom
    intro i
    ext y
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, shift_of]
    exact congrArg (CoprodI.of (i := i)) (DFunLike.congr_fun (a i).map_one y)
  exact DFunLike.congr_fun he x

def shiftAut (g : G) : MulAut (CoprodI F) where
  toFun := shift a g
  invFun := shift a g⁻¹
  left_inv x := by rw [← shift_mul, inv_mul_cancel, shift_one]
  right_inv x := by rw [← shift_mul, mul_inv_cancel, shift_one]
  map_mul' := (shift a g).map_mul

def action : G →* MulAut (CoprodI F) where
  toFun := shiftAut a
  map_one' := by ext x; exact shift_one a x
  map_mul' g h := by ext x; exact shift_mul a g h x

def extend (i : I) : (F i ⋊[a i] G) →* (CoprodI F ⋊[action a] G) where
  toFun x := ⟨CoprodI.of x.left, x.right⟩
  map_one' := by ext <;> simp
  map_mul' x y := by
    apply SemidirectProduct.ext
    · change CoprodI.of (x.left * a i x.right y.left) =
        CoprodI.of x.left * shift a x.right (CoprodI.of y.left)
      rw [map_mul, shift_of]
    · rfl

variable {H : I → Type*} [∀ i, Group (H i)]
variable (r : ∀ i, H i →* (F i ⋊[a i] G))

def evaluation : CoprodI H →* G :=
  CoprodI.lift (fun i => SemidirectProduct.rightHom.comp (r i))

def representation : CoprodI H →* (CoprodI F ⋊[action a] G) :=
  CoprodI.lift (fun i => (extend a i).comp (r i))

@[simp] theorem representation_of (i : I) (h : H i) :
    representation a r (CoprodI.of h) = extend a i (r i h) :=
  CoprodI.lift_of _ _

theorem right_is_evaluation (x : CoprodI H) :
    (representation a r x).right = evaluation a r x := by
  have he : SemidirectProduct.rightHom.comp (representation a r) = evaluation a r := by
    ext i h
    rfl
  exact DFunLike.congr_fun he x

theorem exists_shift_word (g : G) {i j : I} (w : CoprodI.NeWord F i j) :
    ∃ v : CoprodI.NeWord F i j, v.prod = shift a g w.prod := by
  induction w with
  | @singleton i x hx =>
    refine ⟨.singleton (a i g x)
      (fun he => hx ((a i g).injective (he.trans (map_one (a i g)).symm))), ?_⟩
    simp only [CoprodI.NeWord.prod_singleton, shift_of]
  | append u h v ihu ihv =>
    obtain ⟨u', hu⟩ := ihu
    obtain ⟨v', hv⟩ := ihv
    exact ⟨.append u' h v', by simp only [CoprodI.NeWord.append_prod, map_mul, hu, hv]⟩

variable (hr : ∀ i (h : H i), h ≠ 1 → (r i h).left ≠ 1)
include hr

theorem left_is_nonempty_word {i j : I} (w : CoprodI.NeWord H i j) :
    ∃ v : CoprodI.NeWord F i j, v.prod = (representation a r w.prod).left := by
  induction w with
  | @singleton i h hn =>
    refine ⟨.singleton (r i h).left (hr i h hn), ?_⟩
    simp only [CoprodI.NeWord.prod_singleton, representation_of]
    rfl
  | append u h v ihu ihv =>
    obtain ⟨u', hu⟩ := ihu
    obtain ⟨v', hv⟩ := ihv
    obtain ⟨w', hw⟩ := exists_shift_word a (representation a r u.prod).right v'
    refine ⟨.append u' h w', ?_⟩
    rw [CoprodI.NeWord.append_prod, CoprodI.NeWord.append_prod,
      map_mul, SemidirectProduct.mul_left, hw, hu, hv]
    rfl

theorem representation_injective : Function.Injective (representation a r) := by
  classical
  apply (injective_iff_map_eq_one _).mpr
  intro x hx
  by_contra hne
  let w : CoprodI.Word H := CoprodI.Word.equiv x
  have he : w.prod = x := (CoprodI.Word.equiv (M := H)).symm_apply_apply x
  have hw : w ≠ CoprodI.Word.empty :=
    fun h => hne (he.symm.trans (congrArg CoprodI.Word.prod h))
  obtain ⟨i, j, v, hv⟩ := CoprodI.NeWord.of_word w hw
  have hvx : v.prod = x := (congrArg CoprodI.Word.prod hv).trans he
  obtain ⟨v', hv'⟩ := left_is_nonempty_word a r hr v
  rw [hvx] at hv'
  exact FreeCocycleNormalForm.nonempty_prod_ne_one F v'
    (hv'.trans (congrArg SemidirectProduct.left hx))

omit hr
def kernelCode : (evaluation a r).ker →* CoprodI F where
  toFun x := (representation a r x.val).left
  map_one' := by change (representation a r 1).left = 1; rw [map_one]; rfl
  map_mul' x y := by
    have hx : (representation a r x.val).right = 1 :=
      (right_is_evaluation a r x.val).trans x.property
    change (representation a r (x.val * y.val)).left =
      (representation a r x.val).left * (representation a r y.val).left
    rw [map_mul, SemidirectProduct.mul_left, hx]
    change _ * shift a (1 : G) _ = _
    rw [shift_one]

include hr
theorem kernelCode_injective : Function.Injective (kernelCode a r) := by
  intro x y hxy
  apply Subtype.ext
  apply representation_injective a r hr
  apply SemidirectProduct.ext
  · exact hxy
  · rw [right_is_evaluation, right_is_evaluation, x.property, y.property]

theorem kernel_isFree [∀ i, IsFreeGroup (F i)] : IsFreeGroup (evaluation a r).ker := by
  let e : (evaluation a r).ker ≃* (kernelCode a r).range :=
    MulEquiv.ofBijective (kernelCode a r).rangeRestrict
      ⟨fun x y h => kernelCode_injective a r hr (congrArg Subtype.val h), by
        rintro ⟨y, ⟨x, rfl⟩⟩
        exact ⟨x, rfl⟩⟩
  letI : IsFreeGroup (CoprodI F) := inferInstance
  letI : IsFreeGroup (kernelCode a r).range := inferInstance
  exact IsFreeGroup.ofMulEquiv e.symm

end RauzyN4.CoproductCocycleKernelFree
