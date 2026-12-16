import RauzyN4.R148NonReturningClock
import Mathlib.Topology.ContinuousMap.Basic

/-! Genuine injective arc extraction from a metric-space path. The clock
has exactly the original fibers; quotient descent therefore gives an
injective continuous map, not a chosen inverse without a continuity proof.
Endpoint values and inclusion in the entire original path image are retained.
No preservation of a loop's homotopy, winding, or separation is asserted. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148PathArcExtraction
open R148PathParameterErasure R148NonReturningClock
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X : Type*} [MetricSpace X]

/-- Remove all pauses from a non-returning path using the exact scalar clock. -/
theorem injective_reparametrization (g : C(I,X)) (hg : NonReturning g)
    (hne : g 0 ≠ g 1) :
    ∃ η : Path (g 0) (g 1), Function.Injective η ∧ range η = range g := by
  obtain ⟨u,hum,hker⟩ := exists_exact_clock g hg
  have hu01 : u 0 < u 1 := lt_of_le_of_ne (hum (by exact zero_le_one))
    (fun he => hne ((hker 0 1).mp he))
  let J := Icc (u 0) (u 1)
  let c : C(I,J) := {
    toFun t := ⟨u t,hum (by exact t.property.1),hum (by exact unitInterval.le_one t)⟩
    continuous_toFun := u.continuous.subtype_mk _ }
  have hc : Function.Surjective c := by
    intro y
    obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show (0:I) ≤ 1 by exact zero_le_one)
      u.continuous.continuousOn y.property
    exact ⟨t,Subtype.ext ht⟩
  have hquot : IsQuotientMap c := c.continuous.isClosedMap.isQuotientMap c.continuous hc
  have hfac : Function.FactorsThrough g c := by
    intro s t he
    exact (hker s t).mp (congrArg Subtype.val he)
  let v : C(J,X) := hquot.lift g hfac
  have htri (t : I) : v (c t) = g t :=
    congrArg (fun k : C(I,X) => k t) (hquot.lift_comp g hfac)
  have hvinj : Function.Injective v := by
    intro x y he
    obtain ⟨s,rfl⟩ := hc x
    obtain ⟨t,rfl⟩ := hc y
    apply Subtype.ext
    exact (hker s t).mpr ((htri s).symm.trans (he.trans (htri t)))
  let e : I ≃ₜ J := (iccHomeoI (u 0) (u 1) hu01).symm
  have he0 : e 0 = c 0 := by
    apply Subtype.ext
    change ((iccHomeoI (u 0) (u 1) hu01).symm 0 : ℝ) = u 0
    rw [iccHomeoI_symm_apply_coe]
    simp
  have he1 : e 1 = c 1 := by
    apply Subtype.ext
    change ((iccHomeoI (u 0) (u 1) hu01).symm 1 : ℝ) = u 1
    rw [iccHomeoI_symm_apply_coe]
    simp
  let η : Path (g 0) (g 1) := {
    toFun t := v (e t)
    continuous_toFun := v.continuous.comp e.continuous
    source' := (congrArg v he0).trans (htri 0)
    target' := (congrArg v he1).trans (htri 1) }
  refine ⟨η,hvinj.comp e.injective,?_⟩
  apply Subset.antisymm
  · rintro _ ⟨s,rfl⟩
    obtain ⟨t,ht⟩ := hc (e s)
    exact ⟨t,(htri t).symm.trans (congrArg v ht)⟩
  · rintro _ ⟨t,rfl⟩
    exact ⟨e.symm (c t), (congrArg v (e.apply_symm_apply (c t))).trans (htri t)⟩

/-- Every metric path between distinct endpoints contains an actual
injective path with those same endpoints. No arc or chart is a premise. -/
theorem exists_injective_path {a b : X} (γ : Path a b) (hab : a ≠ b) :
    ∃ η : Path a b, Function.Injective η ∧ range η ⊆ range γ := by
  obtain ⟨g,hsub,hno⟩ := exists_nonreturning_path γ
  have hne : g 0 ≠ g 1 := by simpa only [g.source,g.target] using hab
  obtain ⟨η,hinj,hrange⟩ := injective_reparametrization g.toContinuousMap hno hne
  let ξ : Path a b := η.cast g.source.symm g.target.symm
  refine ⟨ξ,hinj,?_⟩
  change range η ⊆ range γ
  exact hrange.subset.trans hsub

/-- Compact-domain injectivity is upgraded to an actual closed embedding. -/
theorem exists_embedded_path {a b : X} (γ : Path a b) (hab : a ≠ b) :
    ∃ η : Path a b, IsClosedEmbedding η ∧ range η ⊆ range γ := by
  obtain ⟨η,hinj,hrange⟩ := exists_injective_path γ hab
  exact ⟨η,IsClosedEmbedding.of_continuous_injective_isClosedMap
    η.continuous hinj η.continuous.isClosedMap,hrange⟩

end RauzyN4.R148PathArcExtraction
