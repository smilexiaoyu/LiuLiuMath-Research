import RauzyN4.CoproductFreeFactorKernel

/-! Transport freedom of an actual relation kernel through an injective
detector, or across an actual bijective source map. The weak square only
needs to preserve zero relations, so the explicit connector conjugations
in GlobalHNNReplay cause no change of kernel. -/
noncomputable section
namespace RauzyN4.FreeKernelTransport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {A B G K : Type*} [Group A] [Group B] [Group G] [Group K]

def kernelMap (j : A →* B) (p : A →* G) (q : B →* K)
    (hz : ∀ x, p x = 1 → q (j x) = 1) : p.ker →* q.ker where
  toFun x := ⟨j x.val, hz x.val x.property⟩
  map_one' := Subtype.ext (map_one j)
  map_mul' x y := Subtype.ext (map_mul j x.val y.val)

theorem of_injective_detector (j : A →* B) (p : A →* G) (q : B →* K)
    (hj : Function.Injective j) (hz : ∀ x, p x = 1 → q (j x) = 1)
    [IsFreeGroup q.ker] : IsFreeGroup p.ker := by
  let k := kernelMap j p q hz
  have hk : Function.Injective k := by
    intro x y h
    exact Subtype.ext (hj (congrArg Subtype.val h))
  let e : p.ker ≃* k.range := MulEquiv.ofBijective k.rangeRestrict
    ⟨fun x y h => hk (congrArg Subtype.val h), by
      rintro ⟨y, ⟨x, rfl⟩⟩
      exact ⟨x, rfl⟩⟩
  letI : IsFreeGroup k.range := inferInstance
  exact IsFreeGroup.ofMulEquiv e.symm

theorem of_injective_square (j : A →* B) (p : A →* G) (q : B →* G)
    (hj : Function.Injective j) (he : q.comp j = p)
    [IsFreeGroup q.ker] : IsFreeGroup p.ker :=
  of_injective_detector j p q hj (fun x hx =>
    (DFunLike.congr_fun he x).trans hx)

/-- A literal deformation source is bijective on pi1. The inverse of that
actual map, rather than an unrelated abstract group isomorphism, transports
the relation kernel of the same ambient inclusion. -/
theorem of_bijective_precompose (j : A →* B) (q : B →* G)
    (hj : Function.Bijective j) [IsFreeGroup (q.comp j).ker] :
    IsFreeGroup q.ker := by
  let e : A ≃* B := MulEquiv.ofBijective j hj
  apply of_injective_detector e.symm.toMonoidHom q (q.comp j) e.symm.injective
  intro x hx
  change q (e (e.symm x)) = 1
  rw [e.apply_symm_apply]
  exact hx

end RauzyN4.FreeKernelTransport
