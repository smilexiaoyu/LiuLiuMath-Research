import DifferentialGeometry.Topology.Connected.PhragmenBrouwer
import Mathlib.Topology.Connected.LocallyPathConnected

/-! Removing the original closed complement creates NO extra splitting
inside any component of the complement of a disjoint compact obstacle.
Every set and component is in the original ambient space. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.OriginalTailNoSplit
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X]

theorem joinedIn_mem_connected {V : Set X} {x y : X} (h : JoinedIn V x y) :
    y∈connectedComponentIn V x :=
  (isPathConnected_pathComponentIn h.source_mem).isConnected.isPreconnected.subset_connectedComponentIn
    (mem_pathComponentIn_self h.source_mem) pathComponentIn_subset h

/- Reused accepted elementary escape proof; not a new project claim. -/
private theorem paid_escape_meets_shell {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (O Q : Set X) (hO : IsOpen O) (hQ : IsClosed Q) (hQO : Q ⊆ O)
    (a b : X) (ha : a ∈ O) (hb : b ∉ O) (hab : Joined a b) :
    ∃ z ∈ O \ Q, JoinedIn O a z := by
  classical
  by_contra hn
  have hHQ : pathComponentIn O a ⊆ Q := by
    intro x hx
    by_contra hxQ
    exact hn ⟨x,⟨pathComponentIn_subset hx,hxQ⟩,hx⟩
  letI : LocallyPathConnectedSpace ↥O := hO.locallyPathConnectedSpace
  let aa : ↥O := ⟨a,ha⟩
  obtain ⟨F,hF,hpre⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp
    (IsClosed.pathComponent aa)
  have he : pathComponentIn O a = Q ∩ F := by
    ext x
    constructor
    · intro hx
      refine ⟨hHQ hx,?_⟩
      let xx : ↥O := ⟨x,pathComponentIn_subset hx⟩
      have hj : xx ∈ pathComponent aa := (joinedIn_iff_joined ha xx.property).mp hx
      have hm : xx ∈ Subtype.val ⁻¹' F := hpre.symm ▸ hj
      exact hm
    · intro hx
      let xx : ↥O := ⟨x,hQO hx.1⟩
      have hj : xx ∈ pathComponent aa := hpre ▸ (show xx ∈ Subtype.val ⁻¹' F from hx.2)
      exact (joinedIn_iff_joined ha xx.property).mpr hj
  have hc : IsClopen (pathComponentIn O a) :=
    ⟨he.symm ▸ hQ.inter hF,hO.pathComponentIn a⟩
  have hbH : b ∈ pathComponentIn O a :=
    hc.connectedComponent_subset (mem_pathComponentIn_self ha)
      (pathComponent_subset_component a hab)
  exact hb (pathComponentIn_subset hbH)


variable [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- A pair joinable separately outside each of two disjoint closed sets
is joinable outside their union. This is the exact original-space form. -/
theorem joined_outside_disjoint_union
    (C D : Set X) (hC : IsClosed C) (hD : IsClosed D) (hd : Disjoint C D)
    (x y : X) (hc : JoinedIn Cᶜ x y) (hdj : JoinedIn Dᶜ x y) :
    JoinedIn (C∪D)ᶜ x y := by
  have hx : {x}⊆(C∪D)ᶜ := by
    intro z hz
    have he : z=x := Set.mem_singleton_iff.mp hz
    subst z
    exact fun h => h.elim hc.source_mem hdj.source_mem
  have hy : {y}⊆(C∪D)ᶜ := by
    intro z hz
    have he : z=y := Set.mem_singleton_iff.mp hz
    subst z
    exact fun h => h.elim hc.target_mem hdj.target_mem
  apply joinedIn_compl_of_not_separates
    (fun V hV hconn => hV.isConnected_iff_isPathConnected.mp hconn)
    (hC.union hD) isPreconnected_singleton isPreconnected_singleton hx hy
    _ (Set.mem_singleton x) (Set.mem_singleton y)
  intro h
  rcases phragmen_brouwer hC hD hd isPreconnected_singleton isPreconnected_singleton h with h|h
  · exact h.not_mem_connectedComponentIn (Set.mem_singleton x) (Set.mem_singleton y)
      (joinedIn_mem_connected hc)
  · exact h.not_mem_connectedComponentIn (Set.mem_singleton x) (Set.mem_singleton y)
      (joinedIn_mem_connected hdj)

theorem component_joined (V : Set X) (hV : IsOpen V) {x y : X}
    (hx : x∈V) (hy : y∈connectedComponentIn V x) : JoinedIn V x y :=
  ((hV.connectedComponentIn.isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hx)).joinedIn x (mem_connectedComponentIn hx) y hy).mono
    (connectedComponentIn_subset V x)

/-- Exact component formula, including a literal arbitrary closed K⊆U. -/
theorem original_tail_component_formula
    (U K : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    (hK : IsClosed K) (hKU : K⊆U) {x : X} (hx : x∈U\K) :
    pathComponentIn (U\K) x = connectedComponentIn Kᶜ x∩U := by
  ext y
  constructor
  · intro h
    exact ⟨joinedIn_mem_connected (h.mono (fun _ hz => hz.2)),h.target_mem.1⟩
  · rintro ⟨hy,hyU⟩
    have hc : JoinedIn U x y := (hU.isConnected_iff_isPathConnected.mp hcU).joinedIn x hx.1 y hyU
    have hdj : JoinedIn Kᶜ x y := component_joined Kᶜ hK.isOpen_compl hx.2 hy
    have hd : Disjoint Uᶜ K := disjoint_left.mpr (fun z hz hk => hz (hKU hk))
    have hj := joined_outside_disjoint_union Uᶜ K hU.isClosed_compl hK hd x y
      (by simpa only [compl_compl] using hc) hdj
    change JoinedIn (U\K) x y
    simpa only [compl_union,compl_compl,sdiff_eq] using hj

/-- Every ambient component meeting the original closed complement has
points in U, provided K contains one actual point of U. -/
theorem component_meets_original_domain
    (U K : Set X) (hU : IsOpen U) (hK : IsClosed K) (hKU : K⊆U)
    (b : K) (a : ↥Uᶜ) : (connectedComponentIn Kᶜ a.val∩U).Nonempty := by
  have hAK : Uᶜ⊆Kᶜ := fun z hz hk => hz (hKU hk)
  obtain ⟨z,hz,hj⟩ := paid_escape_meets_shell Kᶜ Uᶜ hK.isOpen_compl
    hU.isClosed_compl hAK a.val b.val (hAK a.property) (by simpa using b.property)
    (PathConnectedSpace.joined a.val b.val)
  exact ⟨z,joinedIn_mem_connected hj,by simpa only [Set.mem_compl_iff,not_not] using hz.2⟩

theorem original_tail_isPathConnected
    (U K : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    (hK : IsClosed K) (hKU : K⊆U) (b : K) (a : ↥Uᶜ) :
    IsPathConnected (connectedComponentIn Kᶜ a.val∩U) := by
  obtain ⟨x,hxB,hxU⟩ := component_meets_original_domain U K hU hK hKU b a
  have hx : x∈U\K := ⟨hxU,connectedComponentIn_subset _ _ hxB⟩
  rw [connectedComponentIn_eq hxB,← original_tail_component_formula U K hU hcU hK hKU hx]
  exact isPathConnected_pathComponentIn hx

end RauzyN4.OriginalTailNoSplit
