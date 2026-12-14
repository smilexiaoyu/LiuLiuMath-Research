import LiuLiuMath.CRC.EdgeCechTransfer
import LiuLiuMath.CRC.SuspensionCechEquiv

/-!
# First rational Čech cohomology of the unit suspension of an edge substitution

Every local class is a constant by integration in the tower. The class of
one survives, since a locally constant function on the compact shift has
a maximum. We transport the resulting isomorphism along the comparison
for the unit roof to obtain both module finiteness and dimension one.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine

variable {A V : Type*} {σ : A → List A} {q : ℕ}
  [TopologicalSpace A] [DiscreteTopology A] [Finite A]

namespace EdgeCech

def oneLocal (σ : A → List A) : (symbolic σ).locals :=
  ⟨fun _ => 1, Suspension.mem_locals (IsLocallyConstant.const 1)⟩

def oneClass (σ : A → List A) : (symbolic σ).Coinvariants :=
  Submodule.Quotient.mk (oneLocal σ)

variable (D : Tower σ q)

include D in
/-- The onto address map supplies a point even without a separate
nonemptiness hypothesis. Compactness gives a finite range for the transfer. -/
theorem oneClass_ne_zero : oneClass σ ≠ 0 := by
  intro he
  obtain ⟨u,hu⟩ := (Submodule.Quotient.mk_eq_zero (symbolic σ).differences).mp he
  obtain ⟨x,_⟩ := D.onto (fun _ => ⟨0, Nat.zero_lt_of_lt D.large⟩)
  have hf := (Suspension.local_constant u).range_finite
  obtain ⟨a,ha,hmax⟩ := hf.toFinset.exists_max_image id
    ⟨u.val x, hf.mem_toFinset.mpr ⟨x,rfl⟩⟩
  obtain ⟨z,rfl⟩ := hf.mem_toFinset.mp ha
  have hm : u.val ((symbolic σ).shift z) ≤ u.val z :=
    hmax _ (hf.mem_toFinset.mpr ⟨_,rfl⟩)
  have h : (1 : ℚ) = u.val ((symbolic σ).shift z) - u.val z := hu z
  linarith only [hm,h]

variable [DecidableEq A] (E : Edges σ q V)

include D E in
theorem oneClass_spans (y : (symbolic σ).Coinvariants) :
    ∃ c : ℚ, c • oneClass σ = y := by
  obtain ⟨f,rfl⟩ := Submodule.Quotient.mk_surjective (symbolic σ).differences y
  obtain ⟨c,u,hu⟩ := local_coboundary D E f
  refine ⟨c, Eq.symm ?_⟩
  change Submodule.Quotient.mk f = Submodule.Quotient.mk (c • oneLocal σ)
  apply (Submodule.Quotient.eq (symbolic σ).differences).mpr
  refine ⟨u, fun x => ?_⟩
  change f.val x - c * 1 = _
  rw [mul_one, hu]

/-- The scalar parametrization by the constant class. -/
def coinvariantsEquiv (D : Tower σ q) (E : Edges σ q V) :
    ℚ ≃ₗ[ℚ] (symbolic σ).Coinvariants :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℚ _ (oneClass σ))
    ⟨smul_left_injective ℚ (oneClass_ne_zero D), oneClass_spans D E⟩

end EdgeCech

open Suspension
variable [DecidableEq A] (E : Edges σ q V) (D : Tower σ q)

/-- The generator is the image of the constant function one under the
Čech comparison for the unit suspension. -/
def edgeCechEquiv (E : Edges σ q V) (D : Tower σ q) :
    ℚ ≃ₗ[ℚ] Cech.H (MappingTorus (oneRoof (Subshift σ))) :=
  (EdgeCech.coinvariantsEquiv D E).trans (cechEquiv (oneRoof (Subshift σ)))

include E D

theorem edgeCech_finite :
    Module.Finite ℚ (Cech.H (MappingTorus (oneRoof (Subshift σ)))) :=
  Module.Finite.equiv (edgeCechEquiv E D)

theorem edgeCech_finrank :
    Module.finrank ℚ (Cech.H (MappingTorus (oneRoof (Subshift σ)))) = 1 :=
  (edgeCechEquiv E D).finrank_eq.symm.trans (Module.finrank_self ℚ)

/-- The actual first rational Čech cohomology of the unit suspension. -/
theorem edgeCech :
    Module.Finite ℚ (Cech.H (MappingTorus (oneRoof (Subshift σ)))) ∧
    Module.finrank ℚ (Cech.H (MappingTorus (oneRoof (Subshift σ)))) = 1 :=
  ⟨edgeCech_finite E D, edgeCech_finrank E D⟩

end LiuLiuMath.CRC.Nine
