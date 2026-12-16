import Mathlib.Topology.Connected.PathConnected

/-!
Connectedness of an actual cut remainder from an actual bridge between
its two seams.  The argument uses closed-set separations directly and
needs neither a finite component enumeration nor local connectedness.
-/

noncomputable section
open Set Topology Classical

namespace RauzyN4.AnnularCutConnectedness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

variable {X : Type*} [TopologicalSpace X]

private theorem subset_or_subset_closed {S A B : Set X}
    (hS : IsPreconnected S) (hA : IsClosed A) (hB : IsClosed B)
    (hAB : Disjoint A B) (hcover : S ⊆ A ∪ B) : S ⊆ A ∨ S ⊆ B := by
  by_cases hSA : (S ∩ A).Nonempty
  · left
    have hSB : ¬ (S ∩ B).Nonempty := by
      intro hSB
      obtain ⟨x, _, hxA, hxB⟩ :=
        isPreconnected_closed_iff.mp hS A B hA hB hcover hSA hSB
      exact Set.disjoint_left.mp hAB hxA hxB
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact hxA
    · exact False.elim (hSB ⟨x, hx, hxB⟩)
  · right
    intro x hx
    rcases hcover hx with hxA | hxB
    · exact False.elim (hSA ⟨x, hx, hxA⟩)
    · exact hxB

private theorem no_closed_separation_of_seam_subset
    {N R W S A B : Set X}
    (hN : IsPreconnected N) (hW : IsClosed W)
    (hcover : R ∪ W = N) (hseam : R ∩ W ⊆ S)
    (hA : IsClosed A) (hB : IsClosed B) (hABcover : A ∪ B = R)
    (hAB : Disjoint A B) (hAne : A.Nonempty) (hBne : B.Nonempty)
    (hSA : S ⊆ A) : False := by
  have hAR : A ⊆ R := by rw [← hABcover]; exact subset_union_left
  have hBR : B ⊆ R := by rw [← hABcover]; exact subset_union_right
  have hRN : R ⊆ N := by rw [← hcover]; exact subset_union_left
  have hsplit : N ⊆ (A ∪ W) ∪ B := by
    intro x hx
    rw [← hcover] at hx
    rcases hx with hxR | hxW
    · rw [← hABcover] at hxR
      exact hxR.elim (fun h => Or.inl (Or.inl h)) Or.inr
    · exact Or.inl (Or.inr hxW)
  have hleft : (N ∩ (A ∪ W)).Nonempty := by
    obtain ⟨a, ha⟩ := hAne
    exact ⟨a, hRN (hAR ha), Or.inl ha⟩
  have hright : (N ∩ B).Nonempty := by
    obtain ⟨b, hb⟩ := hBne
    exact ⟨b, hRN (hBR hb), hb⟩
  obtain ⟨x, _, hxAW, hxB⟩ :=
    isPreconnected_closed_iff.mp hN (A ∪ W) B (hA.union hW) hB hsplit hleft hright
  rcases hxAW with hxA | hxW
  · exact Set.disjoint_left.mp hAB hxA hxB
  · exact Set.disjoint_left.mp hAB (hSA (hseam ⟨hBR hxB, hxW⟩)) hxB

/-- Removing a closed neighborhood preserves preconnectedness when
its whole seam lies in one actual preconnected subset of the remainder. -/
theorem isPreconnected_remainder_of_seam_carried
    {N R W S : Set X} (hN : IsPreconnected N)
    (hR : IsClosed R) (hW : IsClosed W) (hcover : R ∪ W = N)
    (hseam : R ∩ W ⊆ S) (hSR : S ⊆ R) (hS : IsPreconnected S) :
    IsPreconnected R := by
  apply isPreconnected_closed_iff.mpr
  intro U V hU hV hUV hRU hRV
  by_contra hno
  let A := R ∩ U
  let B := R ∩ V
  have hA : IsClosed A := hR.inter hU
  have hB : IsClosed B := hR.inter hV
  have hABcover : A ∪ B = R := by
    apply Subset.antisymm
    · exact union_subset inter_subset_left inter_subset_left
    · intro x hx
      exact (hUV hx).elim (fun hu => Or.inl ⟨hx, hu⟩) (fun hv => Or.inr ⟨hx, hv⟩)
  have hAB : Disjoint A B := by
    apply Set.disjoint_left.mpr
    intro x hxA hxB
    exact hno ⟨x, hxA.1, hxA.2, hxB.2⟩
  have hSAB : S ⊆ A ∪ B := by rw [hABcover]; exact hSR
  rcases subset_or_subset_closed hS hA hB hAB hSAB with hSA | hSB
  · exact no_closed_separation_of_seam_subset hN hW hcover hseam
      hA hB hABcover hAB hRU hRV hSA
  · exact no_closed_separation_of_seam_subset hN hW hcover hseam
      hB hA (by rw [union_comm]; exact hABcover) hAB.symm hRV hRU hSB

theorem isConnected_remainder_of_seam_carried
    {N R W S : Set X} (hN : IsPreconnected N)
    (hR : IsClosed R) (hW : IsClosed W) (hcover : R ∪ W = N)
    (hseam : R ∩ W ⊆ S) (hSR : S ⊆ R) (hS : IsConnected S) :
    IsConnected R :=
  ⟨hS.nonempty.mono hSR,
    isPreconnected_remainder_of_seam_carried hN hR hW hcover hseam hSR hS.isPreconnected⟩

/-- An actual connected late-cut boundary set joining the two actual
connected seams supplies the whole connected carrier internally. -/
theorem isConnected_remainder_of_connected_bridge
    {N R W J₀ J₁ C : Set X} (hN : IsPreconnected N)
    (hR : IsClosed R) (hW : IsClosed W) (hcover : R ∪ W = N)
    (hseam : R ∩ W ⊆ J₀ ∪ J₁)
    (hJ₀ : IsConnected J₀) (hJ₁ : IsConnected J₁) (hC : IsConnected C)
    (hJ₀R : J₀ ⊆ R) (hJ₁R : J₁ ⊆ R) (hCR : C ⊆ R)
    (h₀ : (J₀ ∩ C).Nonempty) (h₁ : (C ∩ J₁).Nonempty) :
    IsConnected R := by
  have hS : IsConnected ((J₀ ∪ C) ∪ J₁) :=
    (hJ₀.union h₀ hC).union (h₁.mono (by
      intro x hx
      exact ⟨Or.inr hx.1, hx.2⟩)) hJ₁
  apply isConnected_remainder_of_seam_carried hN hR hW hcover _ _ hS
  · intro x hx
    exact (hseam hx).elim (fun h => Or.inl (Or.inl h)) Or.inr
  · exact union_subset (union_subset hJ₀R hCR) hJ₁R

/-- The bridge can be a literal path in the actual remainder, for
example one in the nonseparating late-cut boundary surface. -/
theorem isConnected_remainder_of_path_between_seams
    {N R W J₀ J₁ : Set X} (hN : IsPreconnected N)
    (hR : IsClosed R) (hW : IsClosed W) (hcover : R ∪ W = N)
    (hseam : R ∩ W ⊆ J₀ ∪ J₁)
    (hJ₀ : IsConnected J₀) (hJ₁ : IsConnected J₁)
    (hJ₀R : J₀ ⊆ R) (hJ₁R : J₁ ⊆ R)
    {a b : X} (p : Path a b) (ha : a ∈ J₀) (hb : b ∈ J₁)
    (hp : range p ⊆ R) : IsConnected R := by
  apply isConnected_remainder_of_connected_bridge hN hR hW hcover hseam
    hJ₀ hJ₁ (isConnected_range p.continuous) hJ₀R hJ₁R hp
  · exact ⟨a, ha, ⟨0, p.source⟩⟩
  · exact ⟨b, ⟨1, p.target⟩, hb⟩

end RauzyN4.AnnularCutConnectedness
