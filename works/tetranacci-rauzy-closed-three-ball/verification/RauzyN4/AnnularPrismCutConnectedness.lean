import RauzyN4.AnnularPrismClosedCut

/-! Connectivity of the same literal middle-band cut.  Enlarging a
connected actual remainder by the two remaining product bands preserves
path connectivity.  The middle product band is also path connected.
Neither statement uses a group-theoretic characterization of a product. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

theorem isPathConnected_closedBand [PathConnectedSpace A]
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IsPathConnected (closedBand e a b) := by
  letI : ContractibleSpace (Icc a b) :=
    (convex_Icc a b).contractibleSpace ⟨a, le_rfl, hab⟩
  let f : A × Icc a b → X := fun p =>
    (e (p.1, ⟨p.2.val, ha.trans p.2.property.1, p.2.property.2.trans hb⟩) : X)
  have hf : Continuous f := continuous_subtype_val.comp
    (e.continuous.comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))
  have hr : range f = closedBand e a b := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(p.1, ⟨p.2.val, ha.trans p.2.property.1,
        p.2.property.2.trans hb⟩), p.2.property, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, ⟨p.2.val, hp⟩), rfl⟩
  rw [← hr]
  exact isPathConnected_range hf

theorem remainder_eq_union {C : Set X} (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    (band e a b)ᶜ = (C ∪ closedBand e 0 a) ∪ closedBand e b 1 := by
  ext x
  constructor
  · intro hx
    rcases hcover.symm.subset (mem_univ x) with hxC | hxW
    · exact Or.inl (Or.inl hxC)
    · obtain ⟨p, hp⟩ := e.surjective ⟨x, hxW⟩
      have hpx : (e p : X) = x := congrArg Subtype.val hp
      have hn : ¬ (a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b) :=
        fun ht => hx (hpx ▸ (mem_band e a b p).mpr ht)
      have ht : (p.2 : ℝ) ≤ a ∨ b ≤ (p.2 : ℝ) := by
        by_cases hl : (p.2 : ℝ) ≤ a
        · exact Or.inl hl
        · exact Or.inr (le_of_not_gt (fun hr => hn ⟨lt_of_not_ge hl, hr⟩))
      rcases ht with ht | ht
      · exact Or.inl (Or.inr (hpx ▸ (mem_closedBand e 0 a p).mpr
          ⟨p.2.property.1, ht⟩))
      · exact Or.inr (hpx ▸ (mem_closedBand e b 1 p).mpr ⟨ht, p.2.property.2⟩)
  · rintro ((hxC | hxL) | hxR) hm
    · obtain ⟨p, hp, hpx⟩ := hm
      have hpx' : (e p : X) = x := hpx
      have ht := (hends p).mp (by rw [hpx']; exact hxC)
      rcases ht with ht | ht
      · have ht' : (p.2 : ℝ) = 0 := congrArg Subtype.val ht
        linarith [hp.1]
      · have ht' : (p.2 : ℝ) = 1 := congrArg Subtype.val ht
        linarith [hp.2]
    · obtain ⟨p, hp, rfl⟩ := hxL
      exact (not_lt_of_ge hp.2) ((mem_band e a b p).mp hm).1
    · obtain ⟨p, hp, rfl⟩ := hxR
      exact (not_lt_of_ge hp.1) ((mem_band e a b p).mp hm).2

theorem isPathConnected_remainder [PathConnectedSpace A]
    {C : Set X} (hC : IsPathConnected C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a ≤ b) :
    IsPathConnected (band e a b)ᶜ := by
  have hL := isPathConnected_closedBand e (le_refl 0) (hab.trans hb) ha
  have hR := isPathConnected_closedBand e (ha.trans hab) (le_refl 1) hb
  let a0 : A := Classical.arbitrary A
  have he0 : (e (a0, 0) : X) ∈ C := (hends _).mpr (Or.inl rfl)
  have he1 : (e (a0, 1) : X) ∈ C := (hends _).mpr (Or.inr rfl)
  have heL : (e (a0, 0) : X) ∈ closedBand e 0 a :=
    (mem_closedBand e 0 a (a0, 0)).mpr ⟨le_rfl, ha⟩
  have heR : (e (a0, 1) : X) ∈ closedBand e b 1 :=
    (mem_closedBand e b 1 (a0, 1)).mpr ⟨hb, le_rfl⟩
  rw [remainder_eq_union e hcover hends ha hb]
  exact (hC.union hL ⟨_, he0, heL⟩).union hR ⟨_, Or.inl he1, heR⟩

end RauzyN4.AnnularPrismClosedCut
