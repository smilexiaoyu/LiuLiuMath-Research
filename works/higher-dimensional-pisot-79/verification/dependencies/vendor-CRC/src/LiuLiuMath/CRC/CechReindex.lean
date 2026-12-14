import Mathlib.LinearAlgebra.Quotient.Basic
import LiuLiuMath.CRC.SuspensionCech

/-! # Homeomorphism invariance of the centred-nerve presentation -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension.Cech
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def inverseCover (f : C(X,Y)) (U : Cover Y) : Cover X :=
  ⟨fun i => f ⁻¹' U.sets (f i), fun i => (U.isOpen (f i)).preimage f.continuous,
    fun i => U.mem (f i)⟩

def cycleMap (f : C(X,Y)) : cycles Y →ₗ[ℚ] cycles X where
  toFun a := ⟨fun i j => a.val (f i) (f j),by
    obtain ⟨U,h⟩ := a.property
    exact ⟨inverseCover f U,fun i j k p hi hj hk => h (f i) (f j) (f k) (f p) hi hj hk⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cohomologyMap (f : C(X,Y)) : H Y →ₗ[ℚ] H X :=
  (boundaries Y).mapQ (boundaries X) (cycleMap f) (by
    rintro a ⟨U,b,h⟩
    exact ⟨inverseCover f U,b ∘ f,fun i j p hi hj => h (f i) (f j) (f p) hi hj⟩)

lemma pull_inverse (e : X ≃ₜ Y) :
    Function.LeftInverse (cohomologyMap (⟨e.symm,e.symm.continuous⟩ : C(Y,X)))
      (cohomologyMap (⟨e,e.continuous⟩ : C(X,Y))) := by
  intro a
  obtain ⟨b,rfl⟩ := (boundaries Y).mkQ_surjective a
  change (boundaries Y).mkQ (cycleMap (⟨e.symm,e.symm.continuous⟩ : C(Y,X))
    (cycleMap (⟨e,e.continuous⟩ : C(X,Y)) b)) = (boundaries Y).mkQ b
  congr 1
  apply Subtype.ext
  funext i j
  change b.val (e (e.symm i)) (e (e.symm j)) = b.val i j
  rw [e.apply_symm_apply,e.apply_symm_apply]

def reindex (e : X ≃ₜ Y) : H X ≃ₗ[ℚ] H Y :=
  LinearEquiv.ofLinearMap (cohomologyMap (⟨e.symm,e.symm.continuous⟩ : C(Y,X))) (cohomologyMap (⟨e,e.continuous⟩ : C(X,Y)))
    (LinearMap.ext (pull_inverse e)) (LinearMap.ext (pull_inverse e.symm))

end LiuLiuMath.CRC.Suspension.Cech
