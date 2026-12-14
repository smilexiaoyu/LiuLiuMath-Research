import SuspensionCover
import StandardOrbitCech

/-!
# Genuine Čech reduction for the original S3 interval cover and its diagonal quotient

Authors: Chunqing Liu, Chuyu Liu.

The source space here is the ordinary orbit quotient of the two native
variable-roof legal interval hulls.  The rectangle-language homeomorphism
can be composed with this theorem without changing any cohomology model.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC.Suspension Topology
open Pisot79.CechBridge Pisot79.Rule

namespace Pisot79.Native

def nativeForgetOrbit : OrbitQuotient G (X := X) (Y := Y) where
  map := forget
  isQuotientMap := forget_isQuotientMap
  continuous_smul g := (deck g).continuous
  orbit_iff x y := by
    rw [forget_fibres]
    exact ⟨fun ⟨g, hg⟩ => ⟨g, hg.symm⟩, fun ⟨g, hg⟩ => ⟨g, hg.symm⟩⟩

/-- Standard open-cover Čech H¹ of the same native diagonal legal-hull quotient. -/
def nativeDiagonalCechEquiv :
    Cech.H (Quotient (MulAction.orbitRel G (X × X))) ≃ₗ[ℚ] Cech.H Y × Cech.H Y :=
  standardDiagonalCechEquiv nativeForgetOrbit (Classical.arbitrary X)

end Pisot79.Native

#print axioms Pisot79.Native.nativeDiagonalCechEquiv
