import RauzyN4.FrozenOriginalBallUnionGoal
import RauzyN4.BrownLocalEngulfing
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Exact Euclidean coordinate charts on interiors of the ORIGINAL PL
balls. The interior equality comes from the already verified invariance
of domain theorem; no shell or sphere-straightening hypothesis is used. -/
noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalPLBallCell
open BrownLocalEngulfing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev E:=EuclideanSpace ℝ (Fin 3)

theorem interior_iff (B:Set E)(e:B≃ₜclosedBall (0:E) 1)(x:B):
    x.val∈interior B ↔ (e x).val∈ball (0:E) 1:=by
  rw [interior_eq_image_of_homeomorphClosedBall e]
  constructor
  · rintro ⟨y,hy,he⟩
    have hh:e.symm y=x:=Subtype.ext he
    have heq:y=e x:=by rw [←hh,e.apply_symm_apply]
    exact heq ▸ hy
  · intro hx
    exact ⟨e x,hx,congrArg Subtype.val (e.symm_apply_apply x)⟩

def interiorHomeomorph (B:Set E)(e:B≃ₜclosedBall (0:E) 1):
    interior B≃ₜball (0:E) 1 where
  toFun x:=⟨(e ⟨x.val,interior_subset x.property⟩).val,(interior_iff B e _).mp x.property⟩
  invFun y:=⟨(e.symm ⟨y.val,ball_subset_closedBall y.property⟩).val,
    (interior_iff B e _).mpr (by rw [e.apply_symm_apply];exact y.property)⟩
  left_inv x:=by
    apply Subtype.ext
    change (e.symm (e ⟨x.val,interior_subset x.property⟩)).val=x.val
    exact congrArg (fun y:B=>y.val) (e.symm_apply_apply ⟨x.val,interior_subset x.property⟩)
  right_inv y:=by
    apply Subtype.ext
    change (e (e.symm ⟨y.val,ball_subset_closedBall y.property⟩)).val=y.val
    exact congrArg (fun x:closedBall (0:E) 1=>x.val)
      (e.apply_symm_apply ⟨y.val,ball_subset_closedBall y.property⟩)
  continuous_toFun:=(continuous_subtype_val.comp (e.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun:=(continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

theorem exists_interior_chart (B:Set E)(hB:IsPLBall 3 B):Nonempty (interior B≃ₜE):=by
  obtain ⟨f,hf⟩:=hB
  let e:B≃ₜclosedBall (0:E) 1:=hf.homeomorph.symm.trans
    (DifferentialGeometry.Simplex.stdSimplexNormedBallHomeomorph (EuclideanSpace.equiv (Fin 3) ℝ).symm)
  exact ⟨(interiorHomeomorph B e).trans (Homeomorph.unitBall (E:=E)).symm⟩

end RauzyN4.OriginalPLBallCell
