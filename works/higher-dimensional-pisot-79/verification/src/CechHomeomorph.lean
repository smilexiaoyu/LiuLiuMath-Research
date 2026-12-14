/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Homeomorphism transport of genuine rational Čech H¹.  The map is actual
precomposition of continuous circle-valued representatives, conjugated
by the proved comparison with the all-open-cover Čech model.
-/
import ProductCechEquiv

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC.Suspension Topology

namespace Pisot79.CechBridge

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def circleH1HomeomorphPull (e : X ≃ₜ Y) : H1 Y ≃ₗ[ℚ] H1 X := by
  let f : C(X, Y) := ⟨e, e.continuous⟩
  let g : C(Y, X) := ⟨e.symm, e.symm.continuous⟩
  have hgf : g.comp f = ContinuousMap.id X := by
    ext x
    exact e.symm_apply_apply x
  have hfg : f.comp g = ContinuousMap.id Y := by
    ext y
    exact e.apply_symm_apply y
  refine LinearEquiv.ofLinearMap (circleH1Pull f) (circleH1Pull g) ?_ ?_
  · apply LinearMap.ext
    intro u
    change circleH1Pull f (circleH1Pull g u) = u
    rw [circleH1Pull_comp_apply, hgf, circleH1Pull_id]
    rfl
  · apply LinearMap.ext
    intro u
    change circleH1Pull g (circleH1Pull f u) = u
    rw [circleH1Pull_comp_apply, hfg, circleH1Pull_id]
    rfl

def cechHomeomorphPull [CompactSpace X] [T2Space X]
    [CompactSpace Y] [T2Space Y] (e : X ≃ₜ Y) : Cech.H Y ≃ₗ[ℚ] Cech.H X :=
  (Cech.comparisonEquiv Y).symm.trans
    ((circleH1HomeomorphPull e).trans (Cech.comparisonEquiv X))

#print axioms cechHomeomorphPull

end Pisot79.CechBridge
