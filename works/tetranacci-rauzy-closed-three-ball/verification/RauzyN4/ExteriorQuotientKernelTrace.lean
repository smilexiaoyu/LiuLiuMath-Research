import RauzyN4.OriginalBoundaryLocalH1Certified
import RauzyN4.ExteriorHandleAmbientMaps
import Mathlib.GroupTheory.IsPerfect

/-! Pure group consequences for a finite exterior compression trace.

The geometric trace supplies its actual composite quotient q and the literal
ambient triangle. These lemmas retain the initial kernel by its exact image;
they do not identify a vanishing kernel or assume that any group is free.

-/

noncomputable section

namespace RauzyN4.ExteriorQuotientKernelTrace

set_option autoImplicit false
set_option Elab.async false

universe u v w

section Algebra

variable {G : Type u} {H : Type v} {K : Type w}
  [Group G] [Group H] [Group K]

/-- The remaining ambient kernel is the exact image of the original one.
The already proved one-step helper applies to the actual finite composite. -/
theorem ker_eq_image_of_surjective_square
    (q : G →* H) (α : G →* K) (β : H →* K)
    (hq : Function.Surjective q) (h : β.comp q = α) :
    β.ker = α.ker.map q := by
  calc
    β.ker = (β.comp q).ker.map q :=
      ExteriorHandleAmbientMaps.ker_eq_map_ker_comp_of_surjective q β hq
    _ = α.ker.map q := by rw [h]

/-- The actual ambient range also remains unchanged through the quotient. -/
theorem range_eq_of_surjective_square
    (q : G →* H) (α : G →* K) (β : H →* K)
    (hq : Function.Surjective q) (h : β.comp q = α) :
    β.range = α.range := by
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    obtain ⟨x, rfl⟩ := hq y
    exact ⟨x, (DFunLike.congr_fun h x).symm⟩
  · rintro ⟨x, rfl⟩
    exact ⟨q x, DFunLike.congr_fun h x⟩

/-- Terminal ambient injectivity is precisely the assertion that the
composite quotient has killed the entire original ambient kernel. -/
theorem injective_iff_original_kernel_eq_quotient_kernel
    (q : G →* H) (α : G →* K) (β : H →* K)
    (hq : Function.Surjective q) (h : β.comp q = α) :
    Function.Injective β ↔ α.ker = q.ker := by
  have hiff := ExteriorHandleAmbientMaps.injective_iff_ker_comp_eq_of_surjective
    q β hq
  rw [h] at hiff
  exact hiff

/-- No perfectness premise is imposed on the whole original source group.
Only its exact original ambient kernel is used. -/
theorem isPerfect_kernel_of_surjective_square
    (q : G →* H) (α : G →* K) (β : H →* K)
    (hq : Function.Surjective q) (h : β.comp q = α)
    (hperfect : Group.IsPerfect α.ker) : Group.IsPerfect β.ker := by
  letI : Group.IsPerfect α.ker := hperfect
  rw [ker_eq_image_of_surjective_square q α β hq h]
  exact Group.IsPerfect.map q

/-- The raw commutator equality matches the certified local-kernel output. -/
theorem commutator_top_of_surjective_square
    (q : G →* H) (α : G →* K) (β : H →* K)
    (hq : Function.Surjective q) (h : β.comp q = α)
    (hperfect : commutator α.ker = ⊤) : commutator β.ker = ⊤ := by
  letI : Group.IsPerfect α.ker := ⟨hperfect⟩
  letI : Group.IsPerfect β.ker :=
    isPerfect_kernel_of_surjective_square q α β hq h inferInstance
  exact Group.IsPerfect.commutator_eq_top

/-- Every relation killed during the trace was already null in the original
ambient target. This is inclusion, not equality of the two kernels. -/
theorem quotient_kernel_le_original_kernel
    (q : G →* H) (α : G →* K) (β : H →* K)
    (h : β.comp q = α) : q.ker ≤ α.ker := by
  intro x hx
  change α x = 1
  rw [← h]
  change β (q x) = 1
  rw [MonoidHom.mem_ker.mp hx, map_one]

end Algebra

section OriginalKernel

open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal SameKernelCommutatorGoal

variable {H : Type*} {K : Type*} [Group H] [Group K]

/-- The image of the SAME certified original local kernel remains perfect
under the actual map recorded by a geometric trace. -/
theorem original_local_kernel_image_isPerfect
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O))
    (q : FundamentalGroup ↥(openSide inside ∩ O) a →* H) :
    Group.IsPerfect ((localKernel inside O a).map q) := by
  letI : Group.IsPerfect (localKernel inside O a) :=
    ⟨OriginalBoundaryLocalH1Certified.same_local_kernel_commutator_top
      inside O hO a⟩
  exact Group.IsPerfect.map q

/-- Consume the trace's exact kernel-image identity without replacing the
original local kernel by a different stage kernel. -/
theorem kernel_isPerfect_of_eq_original_local_kernel_image
    (inside : Bool) (O : Set Space3) (hO : IsOpen O)
    (a : ↥(openSide inside ∩ O))
    (q : FundamentalGroup ↥(openSide inside ∩ O) a →* H)
    (β : H →* K)
    (hker : β.ker = (localKernel inside O a).map q) :
    Group.IsPerfect β.ker := by
  rw [hker]
  exact original_local_kernel_image_isPerfect inside O hO a q

end OriginalKernel

end RauzyN4.ExteriorQuotientKernelTrace
