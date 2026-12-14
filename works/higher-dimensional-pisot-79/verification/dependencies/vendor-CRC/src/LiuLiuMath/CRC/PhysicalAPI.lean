import LiuLiuMath.CRC.ModelCRC
import LiuLiuMath.CRC.ProperRecoding
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    (S : RealSubstitution A)

def origin (x : Subshift S.σ) : S.hull :=
  arc (symbolic S.σ).shift S.physicalRoof x 0

def Physical (v : Flow ℝ S.hull) : Prop :=
  ∀ (x : Subshift S.σ) (t : unitInterval),
    v (t.val * S.ℓ (x.val 0)) (S.origin x) =
      arc (symbolic S.σ).shift S.physicalRoof x t

def At (v : Flow ℝ S.hull) (p : S.hull) (u : ℝ) (a : A) : Prop :=
  ∃ z : Subshift S.σ, v u p = S.origin z ∧ z.val 0 = a

end LiuLiuMath.CRC.RealSubstitution
