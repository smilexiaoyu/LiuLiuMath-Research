import RauzyN4.R148ProtectedJordanSubdivision
import RauzyN4.R148BoundarySingletonGluing

/-! Actual bridges across two nested original Jordan regions. Endpoints
are on the two specified circles and every other parameter stays in their
actual annular difference. No annulus or disk homeomorphism is assumed. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
namespace RauzyN4.R148CellBridges
open R148FiniteJordanProtection R148ProtectedJordanSubdivision
open R148ComponentAccessArcs R148BoundarySideCrosscuts R148BoundaryOpenPunctureH0
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def reverse (D : Cell) : Cell where
  circle := D.circle
  embedded := D.embedded
  inside := D.outside
  outside := D.inside
  inside_open := D.outside_open
  outside_open := D.inside_open
  inside_pathConnected := D.outside_pathConnected
  outside_pathConnected := D.inside_pathConnected
  sides_disjoint := D.sides_disjoint.symm
  sides_cover := (union_comm _ _).trans D.sides_cover
  inside_frontier := D.outside_frontier
  outside_frontier := D.inside_frontier
  inside_closure := D.outside_closure
  outside_closure := D.inside_closure

@[simp] theorem closed_compl (D : Cell) : D.closedᶜ = D.outside := by
  rw [Cell.closed,D.inside_closure,compl_compl]

theorem circle_subset_closed (D : Cell) : range D.circle ⊆ D.closed :=
  D.inside_frontier.symm ▸ frontier_subset_closure

theorem circle_not_inside (D : Cell) : Disjoint (range D.circle) D.inside := by
  apply disjoint_left.mpr
  intro x hx hi
  exact (D.sides_cover.subset (Or.inl hi)) hx

theorem circle_not_outside (D : Cell) : Disjoint (range D.circle) D.outside := by
  apply disjoint_left.mpr
  intro x hx hi
  exact (D.sides_cover.subset (Or.inr hi)) hx

/-- This is only geometric bridge data, with no recognition conclusion. -/
structure Bridge (P D : Cell) where
  a : BoundarySpace
  b : BoundarySpace
  a_circle : a ∈ range P.circle
  b_circle : b ∈ range D.circle
  distinct : a ≠ b
  path : Path a b
  embedded : IsClosedEmbedding path
  carrier_in : range path ⊆ P.closed
  interior_in : ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → path t ∈ P.inside ∩ D.outside
  outer_meet : range path ∩ P.insideᶜ = {a}
  inner_meet : range path ∩ D.closed = {b}

def annulus (P D : Cell) : Set BoundarySpace := P.inside ∩ D.outside

theorem bridge_avoiding (P D : Cell) (hDP : D.closed ⊆ P.inside)
    (E : Set BoundarySpace) (hE : IsClosed E)
    (hroute : ∀ x y, x ∈ annulus P D \ E → y ∈ annulus P D \ E →
      JoinedIn (annulus P D \ E) x y)
    (G : Finset BoundarySpace)
    (x y : BoundarySpace) (hx : x ∈ range P.circle) (hy : y ∈ range D.circle)
    (hxE : x ∉ E ∪ (G : Set BoundarySpace)) (hyE : y ∉ E ∪ (G : Set BoundarySpace)) :
    ∃ T : Bridge P D, Disjoint (range T.path) (E ∪ (G : Set BoundarySpace)) := by
  letI := boundarySpace_locallyPathConnectedSpace
  let H := E ∪ (G : Set BoundarySpace)
  have hH : IsClosed H := hE.union G.finite_toSet.isClosed
  obtain ⟨p,hp⟩ := P.inside_pathConnected.nonempty
  obtain ⟨q,hq⟩ := D.outside_pathConnected.nonempty
  have heP := cell_inside_component P p hp
  have heD := cell_inside_component (reverse D) q hq
  have hxD : x ∉ D.closed := fun h => disjoint_left.mp (circle_not_inside P) hx (hDP h)
  have hyP : y ∈ P.inside := hDP (circle_subset_closed D hy)
  let N := D.outside \ H
  let M := P.inside \ H
  have hxN : x ∈ N := ⟨by rw [←closed_compl D]; exact hxD,hxE⟩
  have hyM : y ∈ M := ⟨hyP,hyE⟩
  obtain ⟨a,⟨haC,haN⟩,u,hu,α,hα,hαN,hαI,_⟩ := exists_access_in_patch
    (range P.circle) (isCompact_range P.circle.continuous).isClosed p N
    (D.outside_open.sdiff hH) x hx
    (heP ▸ circle_subset_closed P hx) hxN
  obtain ⟨b,⟨hbC,hbM⟩,v,hv,β,hβ,hβM,hβI,_⟩ := exists_access_in_patch
    (range D.circle) (isCompact_range D.circle.continuous).isClosed q M
    (P.inside_open.sdiff hH) y hy
    (heD ▸ (show y ∈ closure D.outside from frontier_subset_closure (D.outside_frontier.symm ▸ hy))) hyM
  rw [←heP] at hu hαI
  change v ∈ connectedComponentIn (range (reverse D).circle)ᶜ q at hv
  rw [←heD] at hv
  have hβI' (t : unitInterval) (ht : t ≠ 0) : β t ∈ D.outside := by
    have h := hβI t ht
    change β t ∈ connectedComponentIn (range (reverse D).circle)ᶜ q at h
    rw [←heD] at h
    exact h
  have huH : u ∉ H := (hαN ⟨1,α.target⟩).2
  have hvH : v ∉ H := (hβM ⟨1,β.target⟩).2
  have huR : u ∈ annulus P D \ E := ⟨⟨hu,(hαN ⟨1,α.target⟩).1⟩,fun h => huH (Or.inl h)⟩
  have hvR : v ∈ annulus P D \ E := ⟨⟨(hβM ⟨1,β.target⟩).1,hv⟩,fun h => hvH (Or.inl h)⟩
  have hRc : IsPathConnected (annulus P D \ E) := ⟨u,huR,fun _ h => hroute u _ huR h⟩
  obtain ⟨μ,hμ⟩ := openDomain_avoiding_finite_paths (annulus P D \ E)
    ((P.inside_open.inter D.outside_open).sdiff hE) hRc.isConnected G u v
      ⟨huR,fun h => huH (Or.inr h)⟩ ⟨hvR,fun h => hvH (Or.inr h)⟩
  have hab : a ≠ b := fun he => disjoint_left.mp (circle_not_inside P)
    (he ▸ haC) hbM.1
  let R := annulus P D \ H
  let γ := α.trans (μ.trans β.symm)
  have hγ : range γ ⊆ R ∪ {a,b} := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro z (hz|hz|hz)
    · obtain ⟨t,rfl⟩ := hz
      by_cases ht : t = 0
      · exact Or.inr (Or.inl (ht ▸ α.source))
      · exact Or.inl ⟨⟨hαI t ht,(hαN (mem_range_self t)).1⟩,(hαN (mem_range_self t)).2⟩
    · obtain ⟨t,rfl⟩ := hz
      exact Or.inl ⟨(hμ t).1.1,fun h => h.elim (hμ t).1.2 (hμ t).2⟩
    · obtain ⟨t,rfl⟩ := hz
      by_cases ht : t = 0
      · exact Or.inr (Or.inr (ht ▸ β.source))
      · exact Or.inl ⟨⟨(hβM (mem_range_self t)).1,hβI' t ht⟩,(hβM (mem_range_self t)).2⟩
  obtain ⟨η,hη,hηγ,hηR⟩ := extract_crosscut R γ hab hγ
  have hηH : Disjoint (range η) H := by
    apply disjoint_left.mpr
    intro z hz he
    rcases hγ (hηγ hz) with h | h | h
    · exact h.2 he
    · exact haN.2 (h ▸ he)
    · exact hbM.2 (h ▸ he)
  have hout : range η ∩ P.insideᶜ = {a} := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,hn⟩
      by_cases h0 : t = 0
      · simp only [h0,η.source,mem_singleton_iff]
      by_cases h1 : t = 1
      · exact False.elim (hn (h1.symm ▸ (η.target.symm ▸ hbM.1)))
      exact False.elim (hn (hηR t h0 h1).1.1)
    · rintro rfl
      exact ⟨⟨0,η.source⟩,fun h => disjoint_left.mp (circle_not_inside P) haC h⟩
  have hin : range η ∩ D.closed = {b} := by
    ext z
    constructor
    · rintro ⟨⟨t,rfl⟩,hd⟩
      by_cases h1 : t = 1
      · simp only [h1,η.target,mem_singleton_iff]
      by_cases h0 : t = 0
      · have hn : a ∉ D.closed := by change a ∈ D.closedᶜ; rw [closed_compl]; exact haN.1
        exact False.elim (hn (by simpa only [h0,η.source] using hd))
      have hn : η t ∉ D.closed := by change η t ∈ D.closedᶜ; rw [closed_compl]; exact (hηR t h0 h1).1.2
      exact False.elim (hn hd)
    · rintro rfl
      exact ⟨⟨1,η.target⟩,circle_subset_closed D hbC⟩
  have hcarrier : range η ⊆ P.closed := by
    intro z hz
    rcases hγ (hηγ hz) with h|h|h
    · exact subset_closure h.1.1
    · exact h ▸ circle_subset_closed P haC
    · exact h ▸ subset_closure hbM.1
  exact ⟨⟨a,b,haC,hbC,hab,η,hη,hcarrier,fun t h0 h1 => (hηR t h0 h1).1,hout,hin⟩,hηH⟩

end RauzyN4.R148CellBridges
