import RauzyN4.PinnedLoopCompatible

/-!
Literal closed cuts inside an actual product neighborhood.  The middle
closed band and the complement of its open band are constructed in the
original ambient space.  Both complementary interiors are dense, and
the entire interface is exactly the two specified product levels.
The fiber is arbitrary and compact; no disk or annulus classification,
fundamental-group equivalence, or cut-side conclusion is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap

namespace RauzyN4.AnnularPrismClosedCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

def band (a b : ℝ) : Set X :=
  (fun p : A × unitInterval => (e p : X)) ''
    {p | a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b}

def closedBand (a b : ℝ) : Set X :=
  (fun p : A × unitInterval => (e p : X)) ''
    {p | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b}

def level (a : ℝ) : Set X :=
  (fun p : A × unitInterval => (e p : X)) '' {p | (p.2 : ℝ) = a}

theorem mem_band (a b : ℝ) (p : A × unitInterval) :
    (e p : X) ∈ band e a b ↔ a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := e.injective (Subtype.ext heq)
    exact hp ▸ hq
  · exact fun hp => ⟨p, hp, rfl⟩

theorem mem_closedBand (a b : ℝ) (p : A × unitInterval) :
    (e p : X) ∈ closedBand e a b ↔ a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := e.injective (Subtype.ext heq)
    exact hp ▸ hq
  · exact fun hp => ⟨p, hp, rfl⟩

theorem mem_level (a : ℝ) (p : A × unitInterval) :
    (e p : X) ∈ level e a ↔ (p.2 : ℝ) = a := by
  constructor
  · rintro ⟨q, hq, heq⟩
    have hp : q = p := e.injective (Subtype.ext heq)
    exact hp ▸ hq
  · exact fun hp => ⟨p, hp, rfl⟩

theorem band_subset_closedBand (a b : ℝ) : band e a b ⊆ closedBand e a b := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1.le, hp.2.le⟩, rfl⟩

theorem isClosed_closedBand [CompactSpace A] [T2Space X] (a b : ℝ) :
    IsClosed (closedBand e a b) := by
  have hc : IsClosed {p : A × unitInterval | a ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ b} :=
    (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
      (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)
  exact (hc.isCompact.image (continuous_subtype_val.comp e.continuous)).isClosed

private theorem interval_mem_closure {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hab : a < b) (t : unitInterval) (ht : a ≤ (t : ℝ) ∧ (t : ℝ) ≤ b) :
    t ∈ closure {u : unitInterval | a < (u : ℝ) ∧ (u : ℝ) < b} := by
  have hi : ((↑) : unitInterval → ℝ) ''
      {u : unitInterval | a < (u : ℝ) ∧ (u : ℝ) < b} = Ioo a b := by
    ext r
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro hr
      exact ⟨⟨r, ha.trans hr.1.le, hr.2.le.trans hb⟩, hr, rfl⟩
  rw [closure_subtype, hi, closure_Ioo hab.ne]
  exact ht

theorem closedBand_subset_closure_band {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
    closedBand e a b ⊆ closure (band e a b) := by
  rintro x ⟨p, hp, rfl⟩
  let f : unitInterval → X := fun t => (e (p.1, t) : X)
  have hf : Continuous f :=
    continuous_subtype_val.comp (e.continuous.comp (continuous_const.prodMk continuous_id))
  have hh := mem_closure_image hf.continuousAt (interval_mem_closure ha hb hab p.2 hp)
  exact closure_mono (by
    rintro y ⟨t, ht, rfl⟩
    exact ⟨(p.1, t), ht, rfl⟩) hh

/-- Relative openness is paid by the actual complementary closed piece.
The only intersection with that piece is at the two genuine end levels. -/
theorem isOpen_band [CompactSpace A] [T2Space X]
    {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) : IsOpen (band e a b) := by
  let M := (fun p : A × unitInterval => (e p : X)) ''
    {p | (p.2 : ℝ) ≤ a ∨ b ≤ (p.2 : ℝ)}
  have hM : IsClosed M :=
    (((isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const).union
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd))).isCompact.image
        (continuous_subtype_val.comp e.continuous)).isClosed
  have hcompl : (band e a b)ᶜ = C ∪ M := by
    ext x
    constructor
    · intro hx
      rcases hcover.symm.subset (mem_univ x) with hxC | hxW
      · exact Or.inl hxC
      · right
        obtain ⟨p, hp⟩ := e.surjective ⟨x, hxW⟩
        have hpx : (e p : X) = x := congrArg Subtype.val hp
        refine ⟨p, ?_, hpx⟩
        by_contra hn
        have ht : a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b := by
          change ¬ ((p.2 : ℝ) ≤ a ∨ b ≤ (p.2 : ℝ)) at hn
          exact ⟨lt_of_not_ge (fun h => hn (Or.inl h)),
            lt_of_not_ge (fun h => hn (Or.inr h))⟩
        exact hx (hpx ▸ (mem_band e a b p).mpr ht)
    · rintro (hx | ⟨p, hp, rfl⟩) hm
      · obtain ⟨p, hp, hpx⟩ := hm
        have hpx' : (e p : X) = x := hpx
        have ht := (hends p).mp (by rw [hpx']; exact hx)
        rcases ht with ht | ht
        · have ht' : (p.2 : ℝ) = 0 := congrArg Subtype.val ht
          linarith [hp.1]
        · have ht' : (p.2 : ℝ) = 1 := congrArg Subtype.val ht
          linarith [hp.2]
      · have ht := (mem_band e a b p).mp hm
        rcases hp with hp | hp <;> linarith [ht.1, ht.2]
  exact isClosed_compl_iff.mp (hcompl.symm ▸ hC.union hM)

theorem closed_cut_cover (a b : ℝ) :
    (band e a b)ᶜ ∪ closedBand e a b = univ := by
  apply eq_univ_of_forall
  intro x
  by_cases hx : x ∈ band e a b
  · exact Or.inr (band_subset_closedBand e a b hx)
  · exact Or.inl hx

theorem closed_cut_meet {a b : ℝ} (hab : a ≤ b) :
    (band e a b)ᶜ ∩ closedBand e a b = level e a ∪ level e b := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    have hn : ¬ (a < (p.2 : ℝ) ∧ (p.2 : ℝ) < b) :=
      fun ht => hx ((mem_band e a b p).mpr ht)
    have ht : (p.2 : ℝ) = a ∨ (p.2 : ℝ) = b := by
      by_cases ha : (p.2 : ℝ) = a
      · exact Or.inl ha
      · right
        by_contra hb
        exact hn ⟨lt_of_le_of_ne hp.1 (Ne.symm ha), lt_of_le_of_ne hp.2 hb⟩
    exact ht.elim (fun h => Or.inl ((mem_level e a p).mpr h))
      (fun h => Or.inr ((mem_level e b p).mpr h))
  · rintro (⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩)
    · change (p.2 : ℝ) = a at hp
      refine ⟨?_, (mem_closedBand e a b p).mpr ?_⟩
      · intro hx
        exact (ne_of_gt ((mem_band e a b p).mp hx).1) hp
      · simpa only [hp] using (show a ≤ a ∧ a ≤ b from ⟨le_rfl, hab⟩)
    · change (p.2 : ℝ) = b at hp
      refine ⟨?_, (mem_closedBand e a b p).mpr ?_⟩
      · intro hx
        exact (ne_of_lt ((mem_band e a b p).mp hx).2) hp
      · simpa only [hp] using (show a ≤ b ∧ b ≤ b from ⟨hab, le_rfl⟩)

theorem closed_cut_regular [CompactSpace A] [T2Space X]
    {C : Set X} (hC : IsClosed C) (hcover : C ∪ W = univ)
    (hends : ∀ p : A × unitInterval, (e p : X) ∈ C ↔ p.2 = 0 ∨ p.2 = 1)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    closure ((band e a b)ᶜ \ closedBand e a b) = (band e a b)ᶜ ∧
      closure (closedBand e a b \ (band e a b)ᶜ) = closedBand e a b := by
  have hP := (isOpen_band e hC hcover hends ha.le hb.le).isClosed_compl
  have hQ := isClosed_closedBand e a b
  constructor
  · apply Subset.antisymm (closure_minimal sdiff_subset hP)
    intro x hx
    by_cases hxQ : x ∈ closedBand e a b
    · have hm : x ∈ level e a ∪ level e b :=
        (closed_cut_meet e hab.le).subset ⟨hx, hxQ⟩
      rcases hm with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
      · change (p.2 : ℝ) = a at hp
        have hc : (e p : X) ∈ closure (band e 0 a) :=
          closedBand_subset_closure_band e (le_refl 0) (hab.le.trans hb.le) ha
            ((mem_closedBand e 0 a p).mpr (by rw [hp]; exact ⟨ha.le, le_rfl⟩))
        apply closure_mono (t := (band e a b)ᶜ \ closedBand e a b) ?_ hc
        rintro y ⟨q, hq, rfl⟩
        refine ⟨?_, ?_⟩
        · exact fun h => (not_lt_of_ge ((mem_band e a b q).mp h).1.le) hq.2
        · exact fun h => (not_lt_of_ge ((mem_closedBand e a b q).mp h).1) hq.2
      · change (p.2 : ℝ) = b at hp
        have hc : (e p : X) ∈ closure (band e b 1) :=
          closedBand_subset_closure_band e (ha.le.trans hab.le) (le_refl 1) hb
            ((mem_closedBand e b 1 p).mpr (by rw [hp]; exact ⟨le_rfl, hb.le⟩))
        apply closure_mono (t := (band e a b)ᶜ \ closedBand e a b) ?_ hc
        rintro y ⟨q, hq, rfl⟩
        refine ⟨?_, ?_⟩
        · exact fun h => (not_lt_of_ge ((mem_band e a b q).mp h).2.le) hq.1
        · exact fun h => (not_lt_of_ge ((mem_closedBand e a b q).mp h).2) hq.1
    · exact subset_closure ⟨hx, hxQ⟩
  · have hs : closedBand e a b \ (band e a b)ᶜ = band e a b := by
      ext x
      constructor
      · exact fun hx => not_not.mp hx.2
      · exact fun hx => ⟨band_subset_closedBand e a b hx, not_not.mpr hx⟩
    rw [hs]
    exact Subset.antisymm
      (closure_minimal (band_subset_closedBand e a b) hQ)
      (closedBand_subset_closure_band e ha.le hb.le hab)

end RauzyN4.AnnularPrismClosedCut
