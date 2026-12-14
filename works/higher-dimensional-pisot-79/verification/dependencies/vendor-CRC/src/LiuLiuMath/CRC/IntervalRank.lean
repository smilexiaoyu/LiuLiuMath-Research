import LiuLiuMath.CRC.LocalCech

/-!
# Divisibility for the largest number of persistent rows

The multiplicity here is defined using just letters, their real offsets
in the length group, and their iterated finite substitution words.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC
open Set Filter
namespace Geometry
variable {A L : Type*} [AddCommGroup L] (G : Geometry L A) {c : ℕ}

def widths : Set ℕ := {m | ∃ (K : Fin m → L × A) (a b : ℝ),
    a < b ∧ ∀ t ∈ Ioo a b, G.Separated K t}

theorem nowhere_of_not_width {m : ℕ} (hm : m ∉ G.widths) (K : Fin m → L × A) :
    IsNowhereDense {y | G.Separated K y} := by
  apply Set.not_nonempty_iff_eq_empty.mp
  rintro ⟨z,hz⟩
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp hz)
  apply hm
  refine ⟨K,a,b,ha.trans hb,?_⟩
  rintro x ⟨hax,hxb⟩
  apply separated_of_right
  intro d hd
  obtain ⟨w,hw,hw'⟩ := exists_between (lt_min hd hxb)
  have hcl := hs (show w ∈ Ioo a b from ⟨hax.trans hw, hw'.trans_le (min_le_right ..)⟩)
  obtain ⟨y,hy,hy'⟩ := mem_closure_iff.mp hcl (Ioo x d) isOpen_Ioo
    ⟨hw,hw'.trans_le (min_le_left ..)⟩
  exact ⟨y,hy.1,hy.2,hy'⟩

theorem count_of_width [Finite A] (hc : 0 < c) (hρ : 1 < G.ρ)
    (hw : IsGreatest G.widths c) : ∀ᶠ t in residual ℝ, Nat.card (G.Fibre t) = c := by
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  obtain ⟨K,a,b,hab,hK⟩ := hw.1
  have hn : ¬ IsMeagre {t | Nonempty (Fin c ↪ G.Fibre t)} := by
    intro h
    apply (not_isMeagre_of_isOpen isOpen_Ioo (Set.nonempty_Ioo.mpr hab))
    exact h.mono (fun t ht => separated_iff.mpr ⟨K,hK t ht⟩)
  have hu := G.pos (K ⟨0,hc⟩).2
  have lower := lower_everywhere hρ _ hu hn
  have miss : c+1 ∉ G.widths := fun h => (Nat.not_succ_le_self c) (hw.2 h)
  have hm : IsMeagre {t | Nonempty (Fin (c+1) ↪ G.Fibre t)} := by
    apply (isMeagre_iUnion (fun k => (G.nowhere_of_not_width miss k).isMeagre)).mono
    exact fun _ ht => mem_iUnion.mpr (separated_iff.mp ht)
  have upper : ∀ᶠ t in residual ℝ, ¬ Nonempty (Fin (c+1) ↪ G.Fibre t) := hm
  filter_upwards [upper] with t ht
  obtain ⟨e⟩ := lower t
  have sur : Function.Surjective e := by
    intro x
    by_contra hn
    exact ht ⟨⟨Fin.cons x e,Fin.cons_injective_iff.mpr ⟨hn,e.injective⟩⟩⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨e.injective,sur⟩)).symm.trans (Nat.card_fin c)
end Geometry

namespace RealSubstitution
open Suspension
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  (S : RealSubstitution A) {c : ℕ}

theorem cech_width_power (hc : 0 < c) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    [Module.Finite ℚ (Cech.H S.hull)]
    (dim : Module.finrank ℚ (Cech.H S.hull) ≤ (minpoly ℤ S.ρ).natDegree)
    (hw : IsGreatest S.geometry.widths c) :
    ∃ k : ℕ, c ∣ absNorm S.ρ ^ k := by
  let := cech_finite S.physicalRoof
  exact S.degree_of_residual hc (S.geometry.count_of_width hc hρ hw) hρ prim proper
    ((cech_finrank_le S.physicalRoof).trans dim)

end RealSubstitution
end LiuLiuMath.CRC
