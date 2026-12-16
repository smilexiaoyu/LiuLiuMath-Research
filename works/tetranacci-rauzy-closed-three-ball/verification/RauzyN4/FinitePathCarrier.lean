import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.Sum
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-! Compact path-connected realization of a finite family of actual
compact pieces, their GIVEN connecting paths, and GIVEN loop paths.
No PL embedding, regular-neighborhood or faithfulness conclusion is assumed. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.FinitePathCarrier
set_option autoImplicit false
set_option Elab.async false
universe u v w
variable {X:Type u}[TopologicalSpace X]{U:Set X}{I:Type v}{J:Type w}
variable (P:I→Set X)(hPU:∀i,P i⊆U)(b:U)(a:∀i,P i)
variable (p:∀i,Path b (Set.inclusion (hPU i) (a i)))(q:J→Path b b)

def trace {x y:U}(r:Path x y):Set X:=range (fun t=>(r t).val)

def arm:I⊕J→Set X
  | Sum.inl i=>P i∪trace (p i)
  | Sum.inr j=>trace (q j)

def carrier:Set X:={b.val}∪⋃z:I⊕J,arm P hPU b a p q z

theorem base_mem:b.val∈carrier P hPU b a p q:=Or.inl (mem_singleton _)

theorem piece_subset (i:I):P i⊆carrier P hPU b a p q:=by
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨Sum.inl i,Or.inl hx⟩)

theorem connector_trace_subset (i:I):trace (p i)⊆carrier P hPU b a p q:=by
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨Sum.inl i,Or.inr hx⟩)

theorem loop_trace_subset (j:J):trace (q j)⊆carrier P hPU b a p q:=by
  intro x hx
  exact Or.inr (mem_iUnion.mpr ⟨Sum.inr j,hx⟩)

theorem inside:carrier P hPU b a p q⊆U:=by
  rintro x (hx|hx)
  · have he:x=b.val:=mem_singleton_iff.mp hx
    exact he.symm ▸ b.property
  · obtain ⟨z,hz⟩:=mem_iUnion.mp hx
    rcases z with i|j
    · rcases hz with hx|⟨t,rfl⟩
      · exact hPU i hx
      · exact (p i t).property
    · obtain ⟨t,rfl⟩:=hz
      exact (q j t).property

theorem compact [Finite I][Finite J](hP:∀i,IsCompact (P i)):
    IsCompact (carrier P hPU b a p q):=by
  letI:Fintype I:=Fintype.ofFinite I
  letI:Fintype J:=Fintype.ofFinite J
  apply isCompact_singleton.union
  apply isCompact_iUnion
  intro z
  rcases z with i|j
  · exact (hP i).union (isCompact_range (continuous_subtype_val.comp (p i).continuous))
  · exact isCompact_range (continuous_subtype_val.comp (q j).continuous)

theorem pathConnected (hP:∀i,IsPathConnected (P i)):
    IsPathConnected (carrier P hPU b a p q):=by
  have hc:Convex ℝ (Icc (0:ℝ) 1):=convex_Icc 0 1
  letI:PathConnectedSpace unitInterval:=isPathConnected_iff_pathConnectedSpace.mp
    (hc.isPathConnected ⟨0,by constructor <;> norm_num⟩)
  have harmp:∀z:I⊕J,IsPathConnected (arm P hPU b a p q z) ∧ b.val∈arm P hPU b a p q z:=by
    intro z
    rcases z with i|j
    · have hp:IsPathConnected (trace (p i)):=isPathConnected_range
        (continuous_subtype_val.comp (p i).continuous)
      have he:(a i).val∈trace (p i):=⟨1,congrArg Subtype.val (p i).target⟩
      exact ⟨(hP i).union hp ⟨(a i).val,(a i).property,he⟩,
        Or.inr ⟨0,congrArg Subtype.val (p i).source⟩⟩
    · exact ⟨isPathConnected_range (continuous_subtype_val.comp (q j).continuous),
        ⟨0,congrArg Subtype.val (q j).source⟩⟩
  refine ⟨b.val,base_mem P hPU b a p q,?_⟩
  rintro x (hx|hx)
  · have he:x=b.val:=mem_singleton_iff.mp hx
    subst x
    exact JoinedIn.refl (base_mem P hPU b a p q)
  · obtain ⟨z,hz⟩:=mem_iUnion.mp hx
    exact ((harmp z).1.joinedIn b.val (harmp z).2 x hz).mono
      ((subset_iUnion _ z).trans subset_union_right)

end RauzyN4.FinitePathCarrier
