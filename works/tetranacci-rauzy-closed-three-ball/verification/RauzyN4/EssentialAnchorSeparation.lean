import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Tactic

/-! A fixed genuine essential loop prevents a connected anchor from being
swallowed by any simply-connected closed filling whose frontier avoids it.
This is geometric separation, not a new group-presentation hypothesis. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
namespace RauzyN4.EssentialAnchorSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {X:Type*}[TopologicalSpace X]

def EssentialLoop (U K:Set X):Prop:=
  ∃b:U,∃a:Path b b,(∀t,(a t).val∈K) ∧ ¬a.Homotopic (Path.refl b)

theorem essential_mono {U K L:Set X}(h:EssentialLoop U K)(hKL:K⊆L):EssentialLoop U L:=by
  obtain ⟨b,a,ha,hn⟩:=h
  exact ⟨b,a,fun t=>hKL (ha t),hn⟩

theorem no_simply_connected_enclosure {U K B:Set X}(h:EssentialLoop U K)
    (hBU:B⊆U)[SimplyConnectedSpace B] : ¬K⊆B:=by
  intro hKB
  obtain ⟨b,a,ha,hn⟩:=h
  have hb:b.val∈B:=by
    have hh:=hKB (ha 0)
    simpa only [a.source] using hh
  let q:Path (⟨b.val,hb⟩:B) ⟨b.val,hb⟩:={
    toFun:=fun t=>⟨(a t).val,hKB (ha t)⟩
    continuous_toFun:=(continuous_subtype_val.comp a.continuous).subtype_mk _
    source':=Subtype.ext (congrArg (fun z:U=>z.val) a.source)
    target':=Subtype.ext (congrArg (fun z:U=>z.val) a.target) }
  have hq:q.Homotopic (Path.refl (⟨b.val,hb⟩:B)):=SimplyConnectedSpace.paths_homotopic _ _
  have hm:=hq.map (ContinuousMap.inclusion hBU)
  exact hn hm

theorem connected_avoiding_frontier {K B:Set X}(hK:IsPreconnected K)
    (hB:IsClosed B)(hd:Disjoint K (frontier B)) :
    K⊆interior B ∨ K⊆Bᶜ := by
  have hc:K⊆interior B∪Bᶜ:=by
    intro x hx
    by_cases hi:x∈interior B
    · exact Or.inl hi
    · right
      intro hb
      exact disjoint_left.mp hd hx ⟨subset_closure hb,hi⟩
  have hh:Disjoint (interior B) Bᶜ:=disjoint_left.mpr (fun _ hi hn=>hn (interior_subset hi))
  exact hK.subset_or_subset isOpen_interior hB.isOpen_compl hh hc

theorem essential_anchor_ball_avoided {U K B:Set X}(hK:IsPreconnected K)
    (h:EssentialLoop U K)(hBU:B⊆U)(hB:IsClosed B)
    [SimplyConnectedSpace B](hd:Disjoint K (frontier B)) : Disjoint K B := by
  rcases connected_avoiding_frontier hK hB hd with hi|ho
  · exact (no_simply_connected_enclosure h hBU (hi.trans interior_subset)).elim
  · exact disjoint_left.mpr (fun _ hk hb=>ho hk hb)

theorem exists_compact_essential_anchor (U:Set X)(b:U)
    [Nontrivial (FundamentalGroup U b)] :
    ∃K:Set X,IsCompact K ∧ IsConnected K ∧ K⊆U ∧ EssentialLoop U K := by
  obtain ⟨g,hg⟩:=exists_ne (1:FundamentalGroup U b)
  obtain ⟨a,rfl⟩:=Path.Homotopic.Quotient.mk_surjective g
  let f:unitInterval→X:=fun t=>(a t).val
  have hf:Continuous f:=continuous_subtype_val.comp a.continuous
  refine ⟨range f,isCompact_range hf,isConnected_range hf,?_,b,a,?_,?_⟩
  · rintro x ⟨t,rfl⟩;exact (a t).property
  · intro t;exact ⟨t,rfl⟩
  · intro h
    apply hg
    exact Path.Homotopic.Quotient.eq.mpr h

end RauzyN4.EssentialAnchorSeparation
