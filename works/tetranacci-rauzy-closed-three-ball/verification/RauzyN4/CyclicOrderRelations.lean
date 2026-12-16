import RauzyN4.CyclicNormalizedPresentation
import RauzyN4.CoproductQuotientKernel
import Mathlib.GroupTheory.OrderOfElement

/-! Exact normalization: only actual cyclic-order relations are removed.
The compact terminal factors are unchanged, and no mixed relation is
assumed. One explicit order relator per supplementary loop suffices. -/
noncomputable section
open Monoid Set
namespace RauzyN4.CyclicOrderRelations
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {I G:Type}[Group G](A:I→Type)[∀i,Group (A i)]
variable {m:ℕ}(ell:Fin m→G)

def cyclicRelations:Set (OrdinarySourcePresentation.Source A m):=
  {w | ∃j:Fin m, ∃z:Multiplicative ℤ,
    OrdinarySourcePresentation.cyclicMap (ell j) z=1 ∧
      OrdinarySourcePresentation.cyclicOf A m j z=w}

theorem factorNormalization_surjective(j:I⊕Fin m):
    Function.Surjective (CyclicNormalizedPresentation.factorNormalization A ell j) := by
  cases j with
  | inl i=>exact Function.surjective_id
  | inr j=>exact MonoidHom.rangeRestrict_surjective _

theorem normalization_kernel_cyclic_relations :
    (CyclicNormalizedPresentation.normalize A ell).ker=Subgroup.normalClosure (cyclicRelations A ell) := by
  have he:=CoproductQuotientKernel.kernel_exact_normalClosure
    (CyclicNormalizedPresentation.factorNormalization A ell) (factorNormalization_surjective A ell)
  change (CyclicNormalizedPresentation.normalize A ell).ker=
    Subgroup.normalClosure (CoproductQuotientKernel.internalRelations
      (CyclicNormalizedPresentation.factorNormalization A ell)) at he
  rw [he]
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro w ⟨j,x,hx,rfl⟩
    cases j with
    | inl i=>
      have hx':x=1:=hx
      rw [hx',map_one]
      exact Subgroup.one_mem _
    | inr j=>
      have hz:OrdinarySourcePresentation.cyclicMap (ell j) x=1:=
        congrArg Subtype.val hx
      exact Subgroup.subset_normalClosure ⟨j,x,hz,rfl⟩
  · apply Subgroup.normalClosure_le_normal
    rintro w ⟨j,z,hz,rfl⟩
    apply Subgroup.subset_normalClosure
    refine ⟨Sum.inr j,z,?_,rfl⟩
    exact Subtype.ext hz

def orderRelator(j:Fin m):OrdinarySourcePresentation.Source A m:=
  OrdinarySourcePresentation.loopGenerator A m j ^ orderOf (ell j)

theorem normalization_kernel_finite_order_relators :
    (CyclicNormalizedPresentation.normalize A ell).ker=Subgroup.normalClosure (range (orderRelator A ell)) := by
  rw [normalization_kernel_cyclic_relations]
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    rintro w ⟨j,z,hz,rfl⟩
    have hd:(orderOf (ell j):ℤ)∣Multiplicative.toAdd z:=
      orderOf_dvd_iff_zpow_eq_one.mpr hz
    obtain ⟨k,hk⟩:=hd
    have hmem:orderRelator A ell j∈Subgroup.normalClosure (range (orderRelator A ell)):=
      Subgroup.subset_normalClosure ⟨j,rfl⟩
    have he:OrdinarySourcePresentation.cyclicOf A m j z=(orderRelator A ell j)^k:=by
      have hz':z=(Multiplicative.ofAdd (1:ℤ))^(Multiplicative.toAdd z):=by
        change Multiplicative.toAdd z = (Multiplicative.toAdd z) • (1:ℤ)
        simp
      rw [hz',map_zpow,hk]
      change (OrdinarySourcePresentation.loopGenerator A m j)^((orderOf (ell j):ℤ)*k)=_
      rw [zpow_mul,zpow_natCast]
      rfl
    rw [he]
    exact Subgroup.zpow_mem _ hmem k
  · apply Subgroup.normalClosure_le_normal
    rintro w ⟨j,rfl⟩
    apply Subgroup.subset_normalClosure
    refine ⟨j,(Multiplicative.ofAdd (1:ℤ))^(orderOf (ell j)),?_,?_⟩
    · rw [map_pow]
      change (ell j ^ (1:ℤ)) ^ orderOf (ell j)=1
      rw [zpow_one,pow_orderOf_eq_one]
    · rw [map_pow]
      rfl

theorem normalization_relators_finite : (range (orderRelator A ell)).Finite := Set.finite_range _

end RauzyN4.CyclicOrderRelations
