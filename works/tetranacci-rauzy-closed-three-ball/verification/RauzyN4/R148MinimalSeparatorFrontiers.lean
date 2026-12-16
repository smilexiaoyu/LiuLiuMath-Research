import RauzyN4.R148CompactMinimalSeparator
import DifferentialGeometry.Topology.Connected.PhragmenBrouwer
import DifferentialGeometry.Topology.Connected.RegularClosedComponents

/-! Intrinsic minimal separators have exact common frontiers of the two
specified sides. Simple connectedness implies connectedness of the separator.
This does not assert that there are only two complementary components, that
the separator is locally connected, or that it is a Jordan curve. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148MinimalSeparatorFrontiers
open DifferentialGeometry.Topology R148CompactMinimalSeparator
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000
variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyPathConnectedSpace X]

/-- The actual complement of the frontier is partitioned by an open set and
its exterior, not by an abstract side label. -/
theorem separates_frontier_of_open {U H K : Set X} (hU : IsOpen U)
    (hH : H ⊆ U) (hK : K ⊆ (closure U)ᶜ) : Separates (frontier U) H K := by
  classical
  refine ⟨U,(closure U)ᶜ,hU,isClosed_closure.isOpen_compl,?_,?_,hH,hK⟩
  · exact disjoint_left.mpr (fun x hx hn => hn (subset_closure hx))
  · ext x
    simp only [frontier, hU.interior_eq, mem_union, mem_compl_iff, Set.mem_sdiff]
    tauto

namespace MinimalSeparator
variable {F Q : Set X} {p : X}

def inner : Set X := connectedComponentIn Fᶜ p

theorem inner_open (h : MinimalSeparator F p Q) : IsOpen (inner (F := F) (p := p)) :=
  h.compact.isClosed.isOpen_compl.connectedComponentIn

theorem center_mem_inner (hp : p ∉ F) : p ∈ inner (F := F) (p := p) := mem_connectedComponentIn hp

theorem inner_pathConnected (h : MinimalSeparator F p Q) (hp : p ∉ F) : IsPathConnected (inner (F := F) (p := p)) :=
  (inner_open h).isConnected_iff_isPathConnected.mp
    (isConnected_connectedComponentIn_iff.mpr hp)

theorem outer_avoids_inner_closure (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) : Q ⊆ (closure (inner (F := F) (p := p)))ᶜ := by
  intro q hq hc
  have hqF : q ∈ Fᶜ := fun hf => disjoint_left.mp hQ hf hq
  have hi : q ∈ inner (F := F) (p := p) := by
    change q ∈ connectedComponentIn Fᶜ p
    rw [← closure_connectedComponentIn_inter Fᶜ p]
    exact ⟨hc,hqF⟩
  exact (h.blocks.separates h.compact.isClosed hp hQ).not_mem_connectedComponentIn
    (mem_singleton p) hq hi

theorem inner_frontier (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) : frontier (inner (F := F) (p := p)) = F := by
  have hf : frontier (inner (F := F) (p := p)) ⊆ F := by
    have hh := frontier_connectedComponentIn_subset Fᶜ p
    rw [frontier_compl] at hh
    exact hh.trans h.compact.isClosed.frontier_subset
  apply Subset.antisymm hf
  apply h.minimal _ isClosed_frontier hf
  exact blocks_of_separates (separates_frontier_of_open (inner_open h)
    (singleton_subset_iff.mpr (center_mem_inner hp)) (outer_avoids_inner_closure h hp hQ))

theorem outer_subset_component (hQ : Disjoint F Q) (hQc : IsPreconnected Q) {q : X} (hq : q ∈ Q) :
    Q ⊆ connectedComponentIn Fᶜ q :=
  hQc.subset_connectedComponentIn hq (fun z hz hf => disjoint_left.mp hQ hf hz)

theorem center_avoids_outer_closure (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) {q : X} (hq : q ∈ Q) :
    p ∉ closure (connectedComponentIn Fᶜ q) := by
  intro hc
  have hi : p ∈ connectedComponentIn Fᶜ q := by
    rw [← closure_connectedComponentIn_inter Fᶜ q]
    exact ⟨hc,hp⟩
  exact (h.blocks.separates h.compact.isClosed hp hQ).symm.not_mem_connectedComponentIn
    hq (mem_singleton p) hi

theorem outer_frontier (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) (hQc : IsPreconnected Q) {q : X} (hq : q ∈ Q) :
    frontier (connectedComponentIn Fᶜ q) = F := by
  have hf : frontier (connectedComponentIn Fᶜ q) ⊆ F := by
    have hh := frontier_connectedComponentIn_subset Fᶜ q
    rw [frontier_compl] at hh
    exact hh.trans h.compact.isClosed.frontier_subset
  apply Subset.antisymm hf
  apply h.minimal _ isClosed_frontier hf
  exact blocks_of_separates (separates_frontier_of_open
    h.compact.isClosed.isOpen_compl.connectedComponentIn
    (outer_subset_component hQ hQc hq)
    (singleton_subset_iff.mpr (center_avoids_outer_closure h hp hQ hq))).symm

/-- Outer control is retained even after taking an arbitrary minimal subset:
the entire complement of O is in the connected designated outer carrier Q. -/
theorem inner_closure_subset (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) {O : Set X} (hO : Oᶜ ⊆ Q) :
    closure (inner (F := F) (p := p)) ⊆ O := by
  classical
  intro x hx
  by_contra hn
  exact outer_avoids_inner_closure h hp hQ (hO hn) hx

/-- Simple connectedness is used here, not inferred from H1=0. -/
theorem isConnected (h : MinimalSeparator F p Q) (hp : p ∉ F) (hQ : Disjoint F Q) [SimplyConnectedSpace X] (hQc : IsConnected Q) : IsConnected F := by
  have hs := h.blocks.separates h.compact.isClosed hp hQ
  obtain ⟨q,hq⟩ := hQc.nonempty
  obtain ⟨t,ht⟩ := h.blocks q hq (PathConnectedSpace.somePath p q)
  refine ⟨⟨_,ht⟩,isPreconnected_closed_iff.mpr ?_⟩
  intro C D hC hD hcover hFC hFD
  by_contra hn
  let A := F ∩ C
  let B := F ∩ D
  have hd : Disjoint A B := by
    apply disjoint_left.mpr
    intro x hx hy
    exact hn ⟨x,hx.1,hx.2,hy.2⟩
  have he : A ∪ B = F := by
    ext x
    constructor
    · rintro (hx | hx) <;> exact hx.1
    · intro hx
      exact (hcover hx).elim (fun hc => Or.inl ⟨hx,hc⟩) (fun hd => Or.inr ⟨hx,hd⟩)
  have hab : Separates (A ∪ B) {p} Q := he.symm ▸ hs
  rcases phragmen_brouwer (h.compact.isClosed.inter hC) (h.compact.isClosed.inter hD)
    hd isPreconnected_singleton hQc.isPreconnected hab with ha | hb
  · have hFA := h.minimal A (h.compact.isClosed.inter hC) inter_subset_left (blocks_of_separates ha)
    obtain ⟨x,hxF,hxD⟩ := hFD
    exact hn ⟨x,hxF,(hFA hxF).2,hxD⟩
  · have hFB := h.minimal B (h.compact.isClosed.inter hD) inter_subset_left (blocks_of_separates hb)
    obtain ⟨x,hxF,hxC⟩ := hFC
    exact hn ⟨x,hxF,hxC,(hFB hxF).2⟩

/-- Every nonempty relative open patch is indispensable. Removing that patch
permits an actual bypass which meets the separator only in that patch. -/
theorem bypass_patch (h : MinimalSeparator F p Q) {N : Set X} (hN : IsOpen N) {x : X} (hx : x ∈ F) (hxN : x ∈ N) :
    ∃ q ∈ Q, ∃ γ : Path p q, ∀ t : unitInterval, γ t ∈ F → γ t ∈ N := by
  obtain ⟨q,hq,γ,hγ⟩ := h.bypass (h.compact.isClosed.sdiff hN) sdiff_subset
    (fun hh => (hh hx).2 hxN)
  refine ⟨q,hq,γ,?_⟩
  intro t ht
  by_contra hn
  exact hγ t ⟨ht,hn⟩

end MinimalSeparator
end RauzyN4.R148MinimalSeparatorFrontiers
