import RauzyN4.CavityHull
import RauzyN4.BoundaryDeletionRetention
import RauzyN4.RetainedChartFillings

/-! Fill precisely the complementary components of N which cannot reach
outside W. The operation is relative to the SAME source W. It retains
every original closed filling, not only a chosen list of spheres. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.RelativeCavityHull
open BoundaryDeletionRetention
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X:Type*}[TopologicalSpace X][LocallyConnectedSpace X]
variable (W N:Set X)

def filled:Set X:=CavityHull.hull N (fun a:↥(Wᶜ)=>a.val)

theorem original_subset:N⊆filled W N:=CavityHull.subset_hull N _

theorem inside (hNW:N⊆W):filled W N⊆W:=by
  intro x hx
  by_contra hn
  apply hx
  exact mem_iUnion.mpr ⟨⟨x,hn⟩,mem_connectedComponentIn (fun h=>hn (hNW h))⟩

theorem closed (hN:IsClosed N):IsClosed (filled W N):=
  CavityHull.hull_closed N _ hN

theorem compact [T2Space X](hW:IsCompact W)(hN:IsClosed N)(hNW:N⊆W):
    IsCompact (filled W N):=
  hW.of_isClosed_subset (closed W N hN) (inside W N hNW)

theorem regular (hN:IsClosed N)(hreg:closure (interior N)=N):
    closure (interior (filled W N))=filled W N:=
  CavityHull.hull_regular N _ hN hreg

theorem connected [PreconnectedSpace X](hN:IsClosed N)(hc:IsConnected N):
    IsConnected (filled W N):=
  CavityHull.hull_connected N _ hN hc

theorem frontier_subset (hN:IsClosed N):frontier (filled W N)⊆frontier N:=by
  intro x hx
  have hxH:x∈filled W N:=(closed W N hN).frontier_subset hx
  have hxN:x∈N:=by
    by_contra hn
    exact hx.2 (CavityHull.added_points_interior N _ hN hxH hn)
  exact ⟨subset_closure hxN,fun hi=>hx.2 (interior_mono (original_subset W N) hi)⟩

theorem same_original_germ (hNW:N⊆W)(V:Set X)(hg:N∩V=W∩V):
    filled W N∩V=W∩V:=by
  apply Subset.antisymm
  · exact inter_subset_inter_left V (inside W N hNW)
  · rintro x ⟨hx,hv⟩
    exact ⟨original_subset W N (hg.symm.subset ⟨hx,hv⟩).1,hv⟩

theorem retained_component (hNW:N⊆W)(a:↥(Wᶜ)):
    connectedComponentIn (filled W N)ᶜ a.val=connectedComponentIn Nᶜ a.val:=
  CavityHull.retained_component_unchanged N (fun a:↥(Wᶜ)=>a.val)
    (fun a ha=>a.property (hNW ha)) a

theorem idempotent (hNW:N⊆W):filled W (filled W N)=filled W N:=
  CavityHull.hull_idempotent N (fun a:↥(Wᶜ)=>a.val)
    (fun a ha=>a.property (hNW ha))

/-- Every closed filling already contained in the OLD source interior is
kept when its complete boundary lies in the NEW carrier interior. -/
theorem retains_original_fillings (hNW:N⊆W):Retains W (filled W N):=by
  refine ⟨inside W N hNW,?_⟩
  intro Q hQc hQW hfr
  have haway:∀a:↥(Wᶜ),connectedComponentIn Nᶜ a.val⊆Qᶜ:=by
    intro a
    have hd:Disjoint (connectedComponentIn Nᶜ a.val) (frontier Q):=by
      apply disjoint_left.mpr
      intro x hx hxf
      exact (interior_subset (hfr hxf)) (mem_iUnion.mpr ⟨a,hx⟩)
    rcases EssentialAnchorSeparation.connected_avoiding_frontier
      isPreconnected_connectedComponentIn hQc hd with hin|hout
    · have ha:a.val∈connectedComponentIn Nᶜ a.val:=
        mem_connectedComponentIn (fun h=>a.property (hNW h))
      exact (a.property (interior_subset (hQW (interior_subset (hin ha))))).elim
    · exact hout
  have hQH:Q⊆filled W N:=by
    intro x hx hn
    obtain ⟨a,ha⟩:=mem_iUnion.mp hn
    exact haway a ha hx
  intro x hx
  by_cases hi:x∈interior Q
  · exact interior_mono hQH hi
  · exact hfr ⟨subset_closure hx,hi⟩


end RauzyN4.RelativeCavityHull
