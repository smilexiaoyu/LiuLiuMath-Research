import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! Literal closed-half-circle decomposition in the original target.
All intersections are full images, including the identified parameter endpoint. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CircleTwoArcCover
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 800000
variable {X : Type} [TopologicalSpace X]

theorem exists_two_proper_compact_arcs (j : C(loopCircle,X)) (hj : Function.Injective j) :
    ∃ (A D : Set X) (a b : X), a ≠ b ∧ IsCompact A ∧ IsCompact D ∧
      A ∪ D = range j ∧ A ∩ D = {a,b} ∧ A ≠ range j ∧ D ≠ range j := by
  let f : ℝ → X := fun t => j (t : loopCircle)
  have hf : Continuous f := j.continuous.comp (AddCircle.continuous_mk' (1 : ℝ))
  have eqIco {s t : ℝ} (hs : s ∈ Ico 0 1) (ht : t ∈ Ico 0 1)
      (he : f s = f t) : s = t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0)
      (by simpa using hs) (by simpa using ht)).mp (hj he)
  have eqIoc {s t : ℝ} (hs : s ∈ Ioc 0 1) (ht : t ∈ Ioc 0 1)
      (he : f s = f t) : s = t :=
    (AddCircle.coe_eq_coe_iff_of_mem_Ioc (p := (1 : ℝ)) (a := 0)
      (by simpa using hs) (by simpa using ht)).mp (hj he)
  have hf10 : f 1 = f 0 := by simp only [f,AddCircle.coe_period,AddCircle.coe_zero]
  let A := f '' Icc 0 (1/2 : ℝ)
  let D := f '' Icc (1/2 : ℝ) 1
  have hA : IsCompact A := isCompact_Icc.image hf
  have hD : IsCompact D := isCompact_Icc.image hf
  have hab : f 0 ≠ f (1/2) := by
    intro he
    have h := eqIco (by norm_num) (by norm_num) he
    norm_num at h
  have hcover : A ∪ D = range j := by
    ext x
    constructor
    · rintro (⟨t,_,rfl⟩|⟨t,_,rfl⟩) <;> exact ⟨(t : loopCircle),rfl⟩
    · rintro ⟨z,rfl⟩
      obtain ⟨t,ht,rfl⟩ := AddCircle.eq_coe_Ico z
      by_cases hth : t ≤ 1/2
      · exact Or.inl ⟨t,⟨ht.1,hth⟩,rfl⟩
      · exact Or.inr ⟨t,⟨le_of_not_ge hth,ht.2.le⟩,rfl⟩
  have hmeet : A ∩ D = {f 0,f (1/2)} := by
    ext x
    constructor
    · rintro ⟨⟨s,hs,hsx⟩,⟨t,ht,htx⟩⟩
      have he : f s = f t := hsx.trans htx.symm
      by_cases ht1 : t < 1
      · have hst := eqIco ⟨hs.1,by linarith [hs.2]⟩ ⟨by linarith [ht.1],ht1⟩ he
        have hs2 : s = 1/2 := by linarith [hs.2,ht.1]
        exact Or.inr (hsx.symm.trans (congrArg f hs2))
      · have ht1 : t = 1 := le_antisymm ht.2 (le_of_not_gt ht1)
        have he0 : f s = f 0 := he.trans ((congrArg f ht1).trans hf10)
        have hs0 := eqIco ⟨hs.1,by linarith [hs.2]⟩ (by norm_num) he0
        exact Or.inl (hsx.symm.trans (congrArg f hs0))
    · rintro (rfl|rfl)
      · exact ⟨⟨0,by norm_num,rfl⟩,⟨1,by norm_num,hf10⟩⟩
      · exact ⟨⟨1/2,by norm_num,rfl⟩,⟨1/2,by norm_num,rfl⟩⟩
  have hAp : A ≠ range j := by
    intro he
    have hx : f (3/4) ∈ A := he.symm ▸ (show f (3/4) ∈ range j from ⟨_,rfl⟩)
    obtain ⟨s,hs,heq⟩ := hx
    have h := eqIco ⟨hs.1,by linarith [hs.2]⟩ (by norm_num) heq
    linarith [hs.2]
  have hDp : D ≠ range j := by
    intro he
    have hx : f (1/4) ∈ D := he.symm ▸ (show f (1/4) ∈ range j from ⟨_,rfl⟩)
    obtain ⟨t,ht,heq⟩ := hx
    have h := eqIoc ⟨by linarith [ht.1],ht.2⟩ (by norm_num) heq
    linarith [ht.1]
  exact ⟨A,D,f 0,f (1/2),hab,hA,hD,hcover,hmeet,hAp,hDp⟩

end RauzyN4.R148CircleTwoArcCover
