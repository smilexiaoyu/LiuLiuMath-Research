import RauzyN4.CapturedAmalgam
import RauzyN4.FrozenCrossStageGoal

/-! Connected open-cover generation in the actual ambient group. The
normal-form intersection theorem is reused; no freely-generated or
boundary-surjective hypothesis is smuggled into the conclusion. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.CapturedOpenCover
open InjectiveOpenCoverGluing
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X:Type u}[TopologicalSpace X]

theorem overlap_right_surjective (U V:Set X)(hU:IsOpen U)(hV:IsOpen V)
    (hcover:U∪V=univ)(x:X)(hx:x∈U∩V)
    [PathConnectedSpace U][PathConnectedSpace V][PathConnectedSpace (↥(U∩V))]
    (hl:Function.Injective (FundamentalGroup.map (interToLeft U V) (overlapBasepoint U V x hx)))
    (hr:Function.Injective (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx)))
    (hs:Function.Surjective (FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x hx.1))):
    Function.Surjective (FundamentalGroup.map (interToRight U V) (overlapBasepoint U V x hx)):=by
  have hφ:∀i,Function.Injective (fundamentalGroupAmalgamation U V x hx i):=by
    intro i
    cases i with
    | false=>
        change Function.Injective (fundamentalGroupInterToLeft U V x hx).hom
        rw [interToLeft_hom_eq_map]
        exact hl
    | true=>
        change Function.Injective (fundamentalGroupInterToRight U V x hx).hom
        rw [interToRight_hom_eq_map]
        exact hr
  let e:=fundamentalGroupEquivAmalgamatedProduct U V hU hV hcover x hx
  have he:e.toMonoidHom.comp (fundamentalGroupAmalgamatedProductLeft U V x hx).hom=
      FundamentalGroup.map (subsetToAmbient U) (leftBasepoint U x hx.1):=by
    rw [fundamentalGroupEquivAmalgamatedProduct_comp_left,leftToAmbient_hom_eq_map]
  have hsleft:Function.Surjective (Monoid.PushoutI.of (φ:=fundamentalGroupAmalgamation U V x hx) false):=by
    intro g
    obtain ⟨a,ha⟩:=hs (e g)
    refine ⟨a,e.injective ?_⟩
    exact (congrArg (fun f=>f a) he).trans ha
  have hh:=CapturedAmalgam.opposite_map_surjective (fundamentalGroupAmalgamation U V x hx) hφ
    (i:=false) (j:=true) Bool.false_ne_true hsleft
  change Function.Surjective (fundamentalGroupInterToRight U V x hx).hom at hh
  rwa [interToRight_hom_eq_map] at hh

end RauzyN4.CapturedOpenCover
