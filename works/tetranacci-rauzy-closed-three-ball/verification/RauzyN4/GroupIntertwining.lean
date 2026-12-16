import RauzyN4.SurfaceFreeShift

/-! Integer equivariance without local recursive definitions. -/
noncomputable section
namespace RauzyN4.GroupIntertwining
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

variable {N G : Type*} [Group N] [Group G]

def intertwiningSubgroup (f : N →* G) : Subgroup (MulAut N × MulAut G) where
  carrier := {p | ∀ x, f (p.1 x) = p.2 (f x)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro p q hp hq x
    change f (p.1 (q.1 x)) = p.2 (q.2 (f x))
    rw [hp,hq]
  inv_mem' := by
    intro p hp x
    apply p.2.injective
    change p.2 (f (p.1.symm x)) = p.2 (p.2.symm (f x))
    rw [← hp,p.1.apply_symm_apply,p.2.apply_symm_apply]

theorem intertwining_zpow (f : N →* G) (a : MulAut N) (b : MulAut G)
    (h : ∀ x, f (a x) = b (f x)) (n : ℤ) (x : N) :
    f ((a ^ n) x) = (b ^ n) (f x) := by
  have hp : (a,b) ∈ intertwiningSubgroup f := h
  have hn := (intertwiningSubgroup f).zpow_mem hp n
  exact hn x

theorem conjugation_zpow (f : N →* G) (a : MulAut N) (t : G)
    (h : ∀ x, f (a x) = t * f x * t⁻¹) (n : ℤ) (x : N) :
    f ((a ^ n) x) = t ^ n * f x * (t ^ n)⁻¹ := by
  have hn := intertwining_zpow f a (MulAut.conj t) h n x
  rw [← map_zpow] at hn
  exact hn

def cyclicHom (t : G) : Multiplicative ℤ →* G where
  toFun n := t ^ Multiplicative.toAdd n
  map_one' := zpow_zero _
  map_mul' n m := zpow_add _ _ _

end RauzyN4.GroupIntertwining
