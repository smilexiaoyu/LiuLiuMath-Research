import RauzyN4.R148CyclicLoopCircle

/-! Two genuine embedded arcs between any two specified distinct original
circle points. The entire circle and the exact two-point intersection are
retained. The cut is not restricted to the previously fixed half-period. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148MarkedCircleArcs
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {X : Type} [MetricSpace X]

theorem exists_marked_arcs (j : C(loopCircle,X)) (hj : IsClosedEmbedding j)
    (a b : X) (ha : a ∈ range j) (hb : b ∈ range j) (hab : a ≠ b) :
    ∃ (α : Path a b) (β : Path b a), IsClosedEmbedding α ∧ IsClosedEmbedding β ∧
      range α ∪ range β = range j ∧ range α ∩ range β = {a,b} := by
  obtain ⟨s,hs⟩ := ha
  obtain ⟨t,ht⟩ := hb
  let k : C(loopCircle,X) := ⟨fun u => j (s+u),
    j.continuous.comp (continuous_const.add continuous_id)⟩
  have hk : Function.Injective k := fun u v he => add_left_cancel (hj.injective he)
  obtain ⟨r,hr,hrt⟩ := AddCircle.eq_coe_Ico (t-s)
  let f : C(ℝ,X) := k.comp ⟨fun u => (u : loopCircle),AddCircle.continuous_mk' 1⟩
  have hf0 : f 0 = a := by simpa only [f,k,ContinuousMap.comp_apply,
    ContinuousMap.coe_mk,AddCircle.coe_zero,add_zero] using hs
  have hfr : f r = b := by
    change j (s+(r:loopCircle)) = b
    rw [hrt]
    have hst : s+(t-s) = t := by abel
    rw [hst,ht]
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 (by
    intro he
    have hab' : a = b := hf0.symm.trans ((congrArg f he).trans hfr)
    exact hab hab')
  have hf1 : f 1 = a := by
    change k ((1:ℝ):loopCircle) = a
    rw [AddCircle.coe_period]
    exact hf0
  have eqIco {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1)
      (he : f u = f v) : u = v :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1:ℝ)) (a := 0)
      (by simpa using hu) (by simpa using hv)).mp (hk he)
  have eqIoc {u v : ℝ} (hu : u ∈ Ioc 0 1) (hv : v ∈ Ioc 0 1)
      (he : f u = f v) : u = v :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1:ℝ)) (a := 0)
      (by simpa using hu) (by simpa using hv)).mp (hk he)
  let eA := (iccHomeoI 0 r hr0).symm
  let eB := (iccHomeoI r 1 hr.2).symm
  let α : Path a b := {
    toFun u := f (eA u)
    continuous_toFun := f.continuous.comp (continuous_subtype_val.comp eA.continuous)
    source' := by simpa [eA,iccHomeoI_symm_apply_coe] using hf0
    target' := by simpa [eA,iccHomeoI_symm_apply_coe] using hfr }
  let β : Path b a := {
    toFun u := f (eB u)
    continuous_toFun := f.continuous.comp (continuous_subtype_val.comp eB.continuous)
    source' := by simpa [eB,iccHomeoI_symm_apply_coe] using hfr
    target' := by simpa [eB,iccHomeoI_symm_apply_coe] using hf1 }
  have hαinj : Function.Injective α := by
    intro u v he
    apply eA.injective
    apply Subtype.ext
    exact eqIco ⟨(eA u).property.1,(eA u).property.2.trans_lt hr.2⟩
      ⟨(eA v).property.1,(eA v).property.2.trans_lt hr.2⟩ he
  have hβinj : Function.Injective β := by
    intro u v he
    apply eB.injective
    apply Subtype.ext
    exact eqIoc ⟨hr0.trans_le (eB u).property.1,(eB u).property.2⟩
      ⟨hr0.trans_le (eB v).property.1,(eB v).property.2⟩ he
  have hA : range α = f '' Icc 0 r := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨eA u,(eA u).property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨eA.symm ⟨u,hu⟩,congrArg (fun v : Icc 0 r => f v) (eA.apply_symm_apply _)⟩
  have hB : range β = f '' Icc r 1 := by
    ext x
    constructor
    · rintro ⟨u,rfl⟩; exact ⟨eB u,(eB u).property,rfl⟩
    · rintro ⟨u,hu,rfl⟩
      exact ⟨eB.symm ⟨u,hu⟩,congrArg (fun v : Icc r 1 => f v) (eB.apply_symm_apply _)⟩
  refine ⟨α,β,IsClosedEmbedding.of_continuous_injective_isClosedMap α.continuous hαinj α.continuous.isClosedMap,
    IsClosedEmbedding.of_continuous_injective_isClosedMap β.continuous hβinj β.continuous.isClosedMap,?_,?_⟩
  · rw [hA,hB]
    ext x
    constructor
    · rintro (⟨u,_,rfl⟩ | ⟨u,_,rfl⟩) <;> exact ⟨s+(u:loopCircle),rfl⟩
    · rintro ⟨v,rfl⟩
      obtain ⟨u,hu,huv⟩ := AddCircle.eq_coe_Ico (v-s)
      have he : f u = j v := by
        change j (s+(u:loopCircle)) = j v
        rw [huv]
        congr 1
        abel
      rcases le_total u r with hur | hru
      · exact Or.inl ⟨u,⟨hu.1,hur⟩,he⟩
      · exact Or.inr ⟨u,⟨hru,hu.2.le⟩,he⟩
  · rw [hA,hB]
    ext x
    constructor
    · rintro ⟨⟨u,hu,hux⟩,⟨v,hv,hvx⟩⟩
      have he : f u = f v := hux.trans hvx.symm
      by_cases hv1 : v < 1
      · have huv := eqIco ⟨hu.1,hu.2.trans_lt hr.2⟩ ⟨hr.1.trans hv.1,hv1⟩ he
        have hur : u = r := by linarith [hu.2,hv.1]
        exact Or.inr (hux.symm.trans ((congrArg f hur).trans hfr))
      · have hv1 : v = 1 := le_antisymm hv.2 (le_of_not_gt hv1)
        have he0 : f u = f 0 := he.trans ((congrArg f hv1).trans (hf1.trans hf0.symm))
        have hu0 := eqIco ⟨hu.1,hu.2.trans_lt hr.2⟩ (by norm_num) he0
        exact Or.inl (hux.symm.trans ((congrArg f hu0).trans hf0))
    · rintro (rfl | rfl)
      · exact ⟨⟨0,⟨le_rfl,hr.1⟩,hf0⟩,⟨1,⟨hr.2.le,le_rfl⟩,hf1⟩⟩
      · exact ⟨⟨r,⟨hr.1,le_rfl⟩,hfr⟩,⟨r,⟨le_rfl,hr.2.le⟩,hfr⟩⟩

end RauzyN4.R148MarkedCircleArcs
