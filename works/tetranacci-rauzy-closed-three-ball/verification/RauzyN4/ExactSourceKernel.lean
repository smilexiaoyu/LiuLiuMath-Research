import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Exact relation transport across a surjective identification of a
source. These statements DO NOT prove that either kernel vanishes. -/
namespace RauzyN4.ExactSourceKernel
set_option autoImplicit false
set_option Elab.async false
universe u v w
variable {G:Type u}{H:Type v}{K:Type w}[Group G][Group H][Group K]

theorem image_kernel_eq (j:G→*H)(f:H→*K)(hj:Function.Surjective j):
    (f.comp j).ker.map j=f.ker:=by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact hx
  · intro hy
    obtain ⟨x,rfl⟩:=hj y
    exact ⟨x,hy,rfl⟩

theorem kernel_reflection (j:G→*H)(f:H→*K):
    f.ker.comap j=(f.comp j).ker:=rfl

theorem injective_iff (j:G→*H)(f:H→*K)(hj:Function.Bijective j):
    Function.Injective f ↔ Function.Injective (f.comp j):=by
  constructor
  · exact fun h=>h.comp hj.1
  · intro h x y hxy
    obtain ⟨a,rfl⟩:=hj.2 x
    obtain ⟨b,rfl⟩:=hj.2 y
    exact congrArg j (h hxy)

/-- Nested realizations of the same source have the actual inclusion map
bijective. Abstract isomorphism of the groups alone would not suffice. -/
theorem middle_bijective (a:G→*H)(b:H→*K)(ha:Function.Bijective a)
    (hba:Function.Bijective (b.comp a)):Function.Bijective b:=by
  constructor
  · intro x y hxy
    obtain ⟨u,rfl⟩:=ha.2 x
    obtain ⟨v,rfl⟩:=ha.2 y
    exact congrArg a (hba.1 hxy)
  · intro y
    obtain ⟨u,hu⟩:=hba.2 y
    exact ⟨a u,hu⟩

end RauzyN4.ExactSourceKernel
