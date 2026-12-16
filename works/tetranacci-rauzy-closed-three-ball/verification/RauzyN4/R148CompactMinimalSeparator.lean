import Mathlib.Order.Zorn
import Mathlib.Topology.Compactness.Compact
import DifferentialGeometry.Topology.Connected.Separation

/-! Minimal compact separators defined by the actual continuous paths.
Descending chains retain separation by compactness of each path parameter
interval. No finite-graph or embedded-curve hypothesis is used. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148CompactMinimalSeparator
open DifferentialGeometry.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {X : Type*} [TopologicalSpace X]

/-- Every actual path from p to the designated outer set meets F. -/
def Blocks (F : Set X) (p : X) (Q : Set X) : Prop :=
  ∀ q ∈ Q, ∀ γ : Path p q, ∃ t : unitInterval, γ t ∈ F

structure MinimalSeparator (F : Set X) (p : X) (Q : Set X) : Prop where
  compact : IsCompact F
  blocks : Blocks F p Q
  minimal : ∀ C : Set X, IsClosed C → C ⊆ F → Blocks C p Q → F ⊆ C

/-- Both directions refer to the same actual complement and points. -/
theorem Blocks.separates [LocallyPathConnectedSpace X]
    {F Q : Set X} {p : X} (h : Blocks F p Q)
    (hF : IsClosed F) (hp : p ∉ F) (hQ : Disjoint F Q) :
    Separates F {p} Q := by
  apply separates_of_not_joinedIn hF (singleton_subset_iff.mpr hp)
    (fun q hq hqF => disjoint_left.mp hQ hqF hq)
  intro x hx q hq hj
  have hx' : x = p := mem_singleton_iff.mp hx
  subst x
  obtain ⟨t,ht⟩ := h q hq hj.somePath
  exact hj.somePath_mem t ht

theorem blocks_of_separates {F Q : Set X} {p : X}
    (h : Separates F {p} Q) : Blocks F p Q := by
  intro q hq γ
  by_contra hn
  have hs : range γ ⊆ Fᶜ := by
    rintro _ ⟨t,rfl⟩ ht
    exact hn ⟨t,ht⟩
  exact h.not_mem_connectedComponentIn (mem_singleton p) hq
    ((isConnected_range γ.continuous).isPreconnected.subset_connectedComponentIn
      ⟨0,γ.source⟩ hs ⟨1,γ.target⟩)

/-- Every compact separating carrier contains a minimal closed one. -/
theorem exists_minimal_separator [T2Space X] {F₀ Q : Set X} {p : X}
    (hF₀ : IsCompact F₀) (hblock : Blocks F₀ p Q) :
    ∃ F : Set X, F ⊆ F₀ ∧ MinimalSeparator F p Q := by
  classical
  let P : Set (Set X) := {F | IsClosed F ∧ F ⊆ F₀ ∧ Blocks F p Q}
  have lower (c : Set (Set X)) (hcP : c ⊆ P) (hc : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ F ∈ P, ∀ C ∈ c, F ⊆ C := by
    obtain ⟨C₀,hC₀⟩ := hne
    letI : Nonempty c := ⟨⟨C₀,hC₀⟩⟩
    refine ⟨⋂₀ c,⟨isClosed_sInter (fun C hC => (hcP hC).1),
      (sInter_subset_of_mem hC₀).trans (hcP hC₀).2.1,?_⟩,
      fun C hC => sInter_subset_of_mem hC⟩
    intro q hq γ
    let T : c → Set unitInterval := fun C => γ ⁻¹' C.val
    have hTc (C : c) : IsClosed (T C) := (hcP C.property).1.preimage γ.continuous
    have hTn (C : c) : (T C).Nonempty := (hcP C.property).2.2 q hq γ
    have hdir : Directed (· ⊇ ·) T := by
      intro C D
      rcases hc.total C.property D.property with hCD | hDC
      · exact ⟨C,Subset.rfl,preimage_mono hCD⟩
      · exact ⟨D,preimage_mono hDC,Subset.rfl⟩
    obtain ⟨t,ht⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      T hdir hTn (fun C => (hTc C).isCompact) hTc
    refine ⟨t,mem_sInter.mpr ?_⟩
    intro C hC
    exact mem_iInter.mp ht ⟨C,hC⟩
  obtain ⟨F,_,hm⟩ := zorn_superset_nonempty P lower F₀ ⟨hF₀.isClosed,Subset.rfl,hblock⟩
  refine ⟨F,hm.1.2.1,⟨hF₀.of_isClosed_subset hm.1.1 hm.1.2.1,hm.1.2.2,?_⟩⟩
  intro C hC hCF hblocks
  exact hm.2 ⟨hC,hCF.trans hm.1.2.1,hblocks⟩ hCF

/-- Every closed proper deletion has a real bypass path, not just loss of a label. -/
theorem MinimalSeparator.bypass {F Q C : Set X} {p : X}
    (hF : MinimalSeparator F p Q) (hC : IsClosed C) (hCF : C ⊆ F) (hFC : ¬ F ⊆ C) :
    ∃ q ∈ Q, ∃ γ : Path p q, ∀ t : unitInterval, γ t ∉ C := by
  classical
  have hn : ¬ Blocks C p Q := fun h => hFC (hF.minimal C hC hCF h)
  simpa only [Blocks, not_forall, not_exists, exists_prop] using hn

end RauzyN4.R148CompactMinimalSeparator
