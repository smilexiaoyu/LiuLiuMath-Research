import RBWindowHull
import RBMeasureFrequencies
import RBWordFrequencyAbstract
import Mathlib.Topology.Instances.Discrete

open scoped Topology BigOperators
open Filter Set MeasureTheory

namespace RationalBase

def hullCylinders {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A) :
    Set (Set (WindowHull (I:=I) x)) :=
  { B | ∃ (S : Finset I) (z : I→A),B=Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder S z }

theorem hullCylinders_pi {A I : Type*} [AddCommMonoidWithOne I] (x : Nat→A) :
    IsPiSystem (hullCylinders (I:=I) x) := by
  classical
  rintro C ⟨S,z,rfl⟩ D ⟨T,w,rfl⟩ ⟨v,hv,hw⟩
  refine ⟨S∪T,v.val,Set.ext (fun y=>?_ )⟩
  change ((∀ i∈S,y.val i=z i)∧(∀ i∈T,y.val i=w i)) ↔
    ∀ i∈S∪T,y.val i=v.val i
  constructor
  · rintro ⟨hy,hy'⟩ i hi
    rcases Finset.mem_union.mp hi with hs|ht
    · exact (hy i hs).trans (hv i hs).symm
    · exact (hy' i ht).trans (hw i ht).symm
  · intro hy
    exact ⟨fun i hi=>(hy i (Finset.mem_union_left _ hi)).trans (hv i hi),
      fun i hi=>(hy i (Finset.mem_union_right _ hi)).trans (hw i hi)⟩

theorem hullCylinders_basis {A I : Type*} [AddCommMonoidWithOne I]
    [TopologicalSpace A] [DiscreteTopology A] (x : Nat→A) :
    TopologicalSpace.IsTopologicalBasis (hullCylinders (I:=I) x) := by
  apply TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
  · rintro B ⟨S,z,rfl⟩
    exact (SymbolicDynamics.FullShift.isOpen_cylinder S z).preimage continuous_subtype_val
  · intro z V hz hV
    obtain ⟨S,hS⟩ := windowHull_capture_cylinder x hV z hz
    exact ⟨_,⟨S,z.val,rfl⟩,fun _ _=>rfl,hS⟩

theorem hull_cylinder_frequency {A I : Type*} [AddCommMonoidWithOne I] (hI : finiteWindows I)
    (x : Nat→A) (hx : HasUniformOffsetFrequencies x) (S : Finset I) (z : I→A) :
    ∃ f : ℝ,∀ y : WindowHull (I:=I) x,
      Tendsto (fun N=>visitsAverage (hullStep x)
        (Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder S z) N y) atTop (𝓝 f) := by
  classical
  obtain ⟨a,K,ha⟩ := hI S
  let k := Fintype.card (↥S)
  let e : Fin k≃↥S := (Fintype.equivFin (↥S)).symm
  have exp (i : Fin k) : ∃ j : Fin K,(e i).val=a+(j.val:I) := ha (e i).val (e i).property
  choose U hU using exp
  let h : Fin k→Nat := fun j=>(U j).val
  let t : Fin k→A := fun j=>z (e j).val
  obtain ⟨f,hf,-⟩ := hx k h t
  refine ⟨f,fun y=>?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨B,hB⟩ := hf ε hε
  filter_upwards [eventually_ge_atTop B] with N hN
  obtain ⟨b,hb⟩ := y.property (N+1+K) a
  let C : Set (WindowHull (I:=I) x) := Subtype.val ⁻¹' SymbolicDynamics.FullShift.cylinder S z
  have evt (r : Nat) (hr : r∈Finset.range (N+1)) :
      ((hullStep x)^[r] y ∈ C) ↔ offsetOccurs x h t (b+r) := by
    have hr' := Finset.mem_range.mp hr
    have hval (j : Fin k) : ((hullStep x)^[r] y).val (e j).val=x (b+r+h j) := by
      let jj : Fin (N+1+K) := ⟨r+h j,by have := (U j).isLt; unfold h; omega⟩
      have e' : (e j).val+(r:I)=a+(jj.val:I) := by
        rw [hU]
        change _=a+((r+(U j).val:Nat):I)
        rw [Nat.cast_add]
        ac_rfl
      rw [hullStep_iterate,e',hb jj]
      simp only [jj,Nat.add_assoc]
    change (∀ i∈S, ((hullStep x)^[r] y).val i=z i) ↔ _
    constructor
    · intro hy j
      exact (hval j).symm.trans (hy (e j).val (e j).property)
    · intro hreq i hi
      let j := e.symm ⟨i,hi⟩
      have he : (e j).val=i := congrArg Subtype.val (e.apply_symm_apply ⟨i,hi⟩)
      rw [←he,hval]
      exact hreq j
  have heq : visitsAverage (hullStep x) C N y = normOffsetCount x h t b N := by
    unfold visitsAverage normOffsetCount offsetCount
    congr 1
    have card : (((Finset.range (N+1)).filter (fun j=>offsetOccurs x h t (b+j))).card:ℝ)=
        ∑ r ∈ Finset.range (N+1), if offsetOccurs x h t (b+r) then (1:ℝ) else 0 := by
      rw [←Finset.sum_filter]
      simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
    rw [card]
    refine Finset.sum_congr rfl (fun r hr=>?_ )
    simp only [Set.indicator_apply,Set.mem_preimage,evt r hr,Pi.one_apply]
  change dist (visitsAverage (hullStep x) C N y) f < ε
  rw [Real.dist_eq,heq]
  exact hB b N hN

end RationalBase
