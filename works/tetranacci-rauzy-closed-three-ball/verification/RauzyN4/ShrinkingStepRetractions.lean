import RauzyN4.FrozenRetractiveCompressionGoal

/-! Genuine old carrier restoration is one handle attached to the WHOLE
next carrier, not just its operated component. Every actual next component
therefore retracts from the unchanged old carrier, including all siblings.
Shrinking excludes the exterior-handle branch by contractibility of its disk. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.ShrinkingStepRetractions
open MixedCoreGoal RetractiveCompressionGoal InteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]{U:Set E}

theorem actual_shrinking_step (A T:MultiCoreIn U)(h:ActualComponentMixedStep T A)
    (hTA:T.carrier⊆A.carrier):ComponentRetractions A T:=by
  obtain ⟨a,B,hBfin,hB,hBs,c,D,r,hr,hbd,hnon,hcases⟩:=h
  let P:=connectedComponentComplex A.complex a
  letI:Finite P.faces:=(connectedComponentComplex_faces_finite A.complex a).to_subtype
  rcases hcases with hinner|houter
  · obtain ⟨_,_,d,_,_,hT⟩:=hinner
    have hrestore:T.carrier∪d.ball=A.carrier:=by
      rw [hT]
      calc
        (d.cut.space∪B.space)∪d.ball=(d.cut.space∪d.ball)∪B.space:=by
          ext x; simp only [mem_union]; tauto
        _=P.space∪B.space:=by rw [d.restoration]
        _=A.carrier:=by
          rw [hBs]
          ext x
          constructor
          · rintro (hp|hq)
            · exact ActualCoreComponents.component_subset A.complex a hp
            · exact hq.1
          · intro hx
            by_cases hp:x∈P.space
            · exact Or.inl hp
            · exact Or.inr ⟨hx,hp⟩
    have hcaps:T.carrier∩d.ball=d.prism '' (stdSimplex ℝ (Fin 3)×ˢ({-1,1}:Set ℝ)):=by
      rw [hT,Set.union_inter_distrib_right,d.intersection_eq]
      have hempty:B.space∩d.ball=∅:=by
        apply Subset.antisymm _ (empty_subset _)
        rintro x ⟨hx,hb⟩
        exact ((hBs.subset hx).2 (d.ball_in_core hb)).elim
      rw [hempty,union_empty]
    refine ⟨hTA,?_⟩
    intro j
    obtain ⟨hsub,ρ,hρ,_⟩:=actual_cut_component_retraction A.complex T.complex T.finite_faces
      d.prism_homeomorph hrestore hcaps j
    exact ⟨ρ,hρ⟩
  · obtain ⟨hDC,_,d,hT⟩:=houter
    have hDA:D⊆A.carrier:=by
      intro x hx
      apply hTA
      rw [hT]
      exact Or.inl (d.union_eq.symm.subset (Or.inr (d.disk_inside hx)))
    have he:D=r '' stdSimplexBoundary 2:=by
      calc
        D=D∩A.carrier:=(inter_eq_left.mpr hDA).symm
        _=r '' stdSimplexBoundary 2:=hDC
    have hd:IsPLBall 2 D:=⟨r,hr⟩
    letI:ContractibleSpace (r '' stdSimplexBoundary 2):=he ▸ hd.contractibleSpace
    have hh:(ContinuousMap.inclusion hbd).Nullhomotopic:=by
      simpa only [ContinuousMap.comp_id] using
        (id_nullhomotopic (r '' stdSimplexBoundary 2)).comp_right (ContinuousMap.inclusion hbd)
    exact (hnon hh).elim

theorem original_frozen_step:FrozenShrinkingStepRetractions (E:=E):=by
  intro U A T h hs
  exact actual_shrinking_step A T h hs

end RauzyN4.ShrinkingStepRetractions
