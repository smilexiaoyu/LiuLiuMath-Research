import RauzyN4.CanonicalRimUniversal
import Mathlib.GroupTheory.PresentedGroup

/-! Exact remaining one-dimensional certificate. A free basis of the ACTUAL
rim and equality of the actual normal closures are necessary and sufficient
for a presentation isomorphism preserving the original geometric map.
This file constructs no rim basis and assumes no canonical group principle. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.CanonicalRimPresentation
open CanonicalRim
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem normalClosure_conjugate {G : Type*} [Group G] (g m : G) :
    Subgroup.normalClosure ({g*m*g⁻¹} : Set G) = Subgroup.normalClosure {m} := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact (inferInstance : (Subgroup.normalClosure ({m}:Set G)).Normal).conj_mem
      m (Subgroup.subset_normalClosure (Set.mem_singleton m)) g
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have h := (inferInstance : (Subgroup.normalClosure ({g*m*g⁻¹}:Set G)).Normal).conj_mem
      (g*m*g⁻¹) (Subgroup.subset_normalClosure (Set.mem_singleton _)) g⁻¹
    have heq : g⁻¹ * (g*m*g⁻¹) * (g⁻¹)⁻¹ = m := by
      simp only [inv_inv,mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one]
    rw [heq] at h
    exact h

theorem normalClosure_inverse {G : Type*} [Group G] (m : G) :
    Subgroup.normalClosure ({m⁻¹} : Set G) = Subgroup.normalClosure {m} := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    exact Subgroup.inv_mem _ (Subgroup.subset_normalClosure (Set.mem_singleton m))
  · apply Subgroup.normalClosure_le_normal
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    subst x
    have h := Subgroup.inv_mem (Subgroup.normalClosure ({m⁻¹}:Set G))
      (Subgroup.subset_normalClosure (Set.mem_singleton m⁻¹))
    rw [inv_inv] at h
    exact h

variable (R : Disk → Disk → Prop) (hR : BoundaryOnly R)
variable {A : Type} (basis : FreeGroup A ≃* FundamentalGroup ↥(rim R hR) (rimBase R hR))
variable (word : FreeGroup A)

/-- This condition is NOT asserted: the rim basis and its attaching word remain
actual geometric inputs. Requiring literal equality of the two words is unnecessary. -/
def RelatorCompatible : Prop :=
  (Subgroup.normalClosure ({word}:Set (FreeGroup A))).map basis.toMonoidHom =
    Subgroup.normalClosure {rimMeridian R hR}

/-- Complete commuting diagram at every free-group element, not just an
abstract isomorphism to an unrelated group with the correct genus. -/
theorem faithful_presentation_iff :
    (∃ E : PresentedGroup ({word}:Set (FreeGroup A)) ≃*
      FundamentalGroup (Space R) (center R),
      ∀ w, E (PresentedGroup.mk ({word}:Set (FreeGroup A)) w) =
        originalAttachment R hR (basis w)) ↔ RelatorCompatible R hR basis word := by
  constructor
  · rintro ⟨E,hE⟩
    apply Subgroup.ext
    intro y
    obtain ⟨w,rfl⟩ := basis.surjective y
    rw [Subgroup.mem_map_equiv (f := basis),MulEquiv.symm_apply_apply]
    constructor
    · intro hw
      have hq : PresentedGroup.mk ({word}:Set (FreeGroup A)) w = 1 :=
        (QuotientGroup.eq_one_iff w).mpr hw
      have hj : originalAttachment R hR (basis w) = 1 :=
        (hE w).symm.trans ((congrArg E hq).trans E.map_one)
      rw [← originalAttachment_kernel]
      exact hj
    · intro hy
      have hj : originalAttachment R hR (basis w) = 1 := by
        change basis w ∈ (originalAttachment R hR).ker
        rwa [originalAttachment_kernel]
      have hq : E (PresentedGroup.mk ({word}:Set (FreeGroup A)) w) = E 1 :=
        (hE w).trans (hj.trans E.map_one.symm)
      exact (QuotientGroup.eq_one_iff w).mp (E.injective hq)
  · intro hc
    obtain ⟨Q,hQ⟩ := original_quotient_equivalence R hR
    let L := QuotientGroup.congr (Subgroup.normalClosure ({word}:Set (FreeGroup A)))
      (Subgroup.normalClosure {rimMeridian R hR}) basis hc
    refine ⟨L.trans Q,?_⟩
    intro w
    change Q (QuotientGroup.mk (basis w)) = originalAttachment R hR (basis w)
    exact hQ (basis w)

/-- The terminal certificate needs normal-closure agreement, so reversing the
attaching loop or changing its stem does not require a new presentation proof. -/
theorem compatible_of_conjugate_or_inverse
    (g : FundamentalGroup ↥(rim R hR) (rimBase R hR))
    (h : basis word = g * rimMeridian R hR * g⁻¹ ∨
      basis word = g * (rimMeridian R hR)⁻¹ * g⁻¹) :
    RelatorCompatible R hR basis word := by
  unfold RelatorCompatible
  rw [Subgroup.map_normalClosure _ basis.toMonoidHom basis.surjective,Set.image_singleton]
  change Subgroup.normalClosure ({basis word}:Set (FundamentalGroup ↥(rim R hR) (rimBase R hR))) = _
  rcases h with h | h
  · rw [h,normalClosure_conjugate]
  · rw [h,normalClosure_conjugate,normalClosure_inverse]

theorem faithful_presentation_of_conjugate_or_inverse
    (g : FundamentalGroup ↥(rim R hR) (rimBase R hR))
    (h : basis word = g * rimMeridian R hR * g⁻¹ ∨
      basis word = g * (rimMeridian R hR)⁻¹ * g⁻¹) :
    ∃ E : PresentedGroup ({word}:Set (FreeGroup A)) ≃* FundamentalGroup (Space R) (center R),
      ∀ w, E (PresentedGroup.mk ({word}:Set (FreeGroup A)) w) =
        originalAttachment R hR (basis w) :=
  (faithful_presentation_iff R hR basis word).mpr
    (compatible_of_conjugate_or_inverse R hR basis word g h)

end RauzyN4.CanonicalRimPresentation
