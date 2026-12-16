import Mathlib.Order.Zorn
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Order.Compact
import DifferentialGeometry.Topology.Connected.CompactIntersection

/-! Carrier-preserving path simplification. Minimize a CLOSED subset of the
original parameter interval, retaining connected images of each retained
subinterval. This is not minimalization of a separator in the target space.
All removed intervals have equal actual endpoint values. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148PathParameterErasure
open DifferentialGeometry.Topology
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev I := unitInterval
variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Compact nested carriers commute with the original continuous image. -/
theorem image_iInter_directed {A : Type*} [TopologicalSpace A] [T2Space A]
    {ι : Type*} [Nonempty ι] (C : ι → Set A)
    (hC : ∀ i, IsCompact (C i)) (hdir : Directed (· ⊇ ·) C)
    (f : A → X) (hf : Continuous f) :
    f '' (⋂ i, C i) = ⋂ i, f '' C i := by
  apply Subset.antisymm
  · rintro _ ⟨a,ha,rfl⟩
    exact mem_iInter.mpr fun i => ⟨a,mem_iInter.mp ha i,rfl⟩
  · intro x hx
    let D : ι → Set A := fun i => C i ∩ f ⁻¹' {x}
    have hDn (i : ι) : (D i).Nonempty := by
      obtain ⟨a,ha,hax⟩ := mem_iInter.mp hx i
      exact ⟨a,ha,hax⟩
    have hDc (i : ι) : IsCompact (D i) :=
      (hC i).inter_right (isClosed_singleton.preimage hf)
    have hDd : Directed (· ⊇ ·) D := by
      intro i j
      obtain ⟨k,hki,hkj⟩ := hdir i j
      exact ⟨k,inter_subset_inter_left _ hki,inter_subset_inter_left _ hkj⟩
    obtain ⟨a,ha⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      D hDd hDn hDc (fun i => (hDc i).isClosed)
    exact ⟨a,mem_iInter.mpr (fun i => (mem_iInter.mp ha i).1),
      (mem_iInter.mp ha (Classical.arbitrary ι)).2⟩

/-- Every closed retained interval has a connected ACTUAL image. -/
structure Admissible (f : I → X) (K : Set I) : Prop where
  closed : IsClosed K
  zero_mem : (0 : I) ∈ K
  one_mem : (1 : I) ∈ K
  intervals : ∀ a ∈ K, ∀ b ∈ K, IsPreconnected (f '' (K ∩ Icc a b))

theorem admissible_univ (f : I → X) (hf : Continuous f) : Admissible f univ := by
  refine ⟨isClosed_univ,mem_univ _,mem_univ _,?_⟩
  intro a _ b _
  simpa only [univ_inter] using isPreconnected_Icc.image f hf.continuousOn

theorem admissible_iInter (f : I → X) (hf : Continuous f)
    {ι : Type*} [Nonempty ι] (C : ι → Set I)
    (hC : ∀ i, Admissible f (C i)) (hdir : Directed (· ⊇ ·) C) :
    Admissible f (⋂ i, C i) := by
  refine ⟨isClosed_iInter (fun i => (hC i).closed),
    mem_iInter.mpr (fun i => (hC i).zero_mem),
    mem_iInter.mpr (fun i => (hC i).one_mem),?_⟩
  intro a ha b hb
  let D : ι → Set I := fun i => C i ∩ Icc a b
  have hDc (i : ι) : IsCompact (D i) := ((hC i).closed.inter isClosed_Icc).isCompact
  have hDd : Directed (· ⊇ ·) D := by
    intro i j
    obtain ⟨k,hki,hkj⟩ := hdir i j
    exact ⟨k,inter_subset_inter_left _ hki,inter_subset_inter_left _ hkj⟩
  have he : (⋂ i, C i) ∩ Icc a b = ⋂ i, D i := by
    ext t
    simp only [D,mem_inter_iff,mem_iInter]
    exact ⟨fun h i => ⟨h.1 i,h.2⟩,fun h =>
      ⟨fun i => (h i).1,(h (Classical.arbitrary ι)).2⟩⟩
  rw [he,image_iInter_directed D hDc hDd f hf]
  apply isPreconnected_iInter_of_directed_isCompact
  · intro i j
    obtain ⟨k,hki,hkj⟩ := hDd i j
    exact ⟨k,image_mono hki,image_mono hkj⟩
  · intro i
    exact (hDc i).image hf
  · intro i
    exact (hC i).intervals a (mem_iInter.mp ha i) b (mem_iInter.mp hb i)

/-- Deleting one entire return interval retains every genuine interval image. -/
theorem Admissible.trim {f : I → X} {K : Set I} (hK : Admissible f K)
    {a b : I} (ha : a ∈ K) (hb : b ∈ K) (hab : a ≤ b) (hf : f a = f b) :
    Admissible f (K \ Ioo a b) := by
  refine ⟨hK.closed.sdiff isOpen_Ioo,⟨hK.zero_mem,fun h => (not_lt_of_ge bot_le) h.1⟩,
    ⟨hK.one_mem,fun h => (not_lt_of_ge le_top) h.2⟩,?_⟩
  intro x hx y hy
  by_cases hxy : x ≤ y
  · by_cases hya : y ≤ a
    · have he : (K \ Ioo a b) ∩ Icc x y = K ∩ Icc x y := by
        ext t
        constructor
        · exact fun h => ⟨h.1.1,h.2⟩
        · exact fun h => ⟨⟨h.1,fun ht => (not_lt_of_ge (h.2.2.trans hya)) ht.1⟩,h.2⟩
      rw [he]
      exact hK.intervals x hx.1 y hy.1
    · by_cases hbx : b ≤ x
      · have he : (K \ Ioo a b) ∩ Icc x y = K ∩ Icc x y := by
          ext t
          constructor
          · exact fun h => ⟨h.1.1,h.2⟩
          · exact fun h => ⟨⟨h.1,fun ht => (not_lt_of_ge (hbx.trans h.2.1)) ht.2⟩,h.2⟩
        rw [he]
        exact hK.intervals x hx.1 y hy.1
      · have hxa : x ≤ a := le_of_not_gt (fun h => hx.2 ⟨h,lt_of_not_ge hbx⟩)
        have hby : b ≤ y := le_of_not_gt (fun h => hy.2 ⟨lt_of_not_ge hya,h⟩)
        have he : (K \ Ioo a b) ∩ Icc x y =
            (K ∩ Icc x a) ∪ (K ∩ Icc b y) := by
          ext t
          constructor
          · intro ht
            by_cases hta : t ≤ a
            · exact Or.inl ⟨ht.1.1,ht.2.1,hta⟩
            · exact Or.inr ⟨ht.1.1,le_of_not_gt (fun h => ht.1.2 ⟨lt_of_not_ge hta,h⟩),ht.2.2⟩
          · rintro (ht | ht)
            · exact ⟨⟨ht.1,fun h => (not_lt_of_ge ht.2.2) h.1⟩,
                ht.2.1,ht.2.2.trans (hab.trans hby)⟩
            · exact ⟨⟨ht.1,fun h => (not_lt_of_ge ht.2.1) h.2⟩,
                (hxa.trans hab).trans ht.2.1,ht.2.2⟩
        rw [he,image_union]
        exact (hK.intervals x hx.1 a ha).union'
          ⟨f a,⟨a,⟨ha,hxa,le_rfl⟩,rfl⟩,⟨b,⟨hb,le_rfl,hby⟩,hf.symm⟩⟩
          (hK.intervals b hb y hy.1)
  · rw [Icc_eq_empty_of_lt (lt_of_not_ge hxy),inter_empty,image_empty]
    exact isPreconnected_empty

/-- Minimal retained parameters: every surviving return has no surviving
parameter strictly between its endpoints. This is still before reparametrization. -/
theorem exists_minimal_parameters (f : I → X) (hf : Continuous f) :
    ∃ K : Set I, Admissible f K ∧
      ∀ a ∈ K, ∀ b ∈ K, f a = f b → ∀ t ∈ K, ¬ (a < t ∧ t < b) := by
  classical
  let P : Set (Set I) := {K | Admissible f K}
  have lower (c : Set (Set I)) (hcP : c ⊆ P) (hc : IsChain (· ⊆ ·) c)
      (hne : c.Nonempty) : ∃ K ∈ P, ∀ C ∈ c, K ⊆ C := by
    letI : Nonempty c := hne.to_subtype
    let D : c → Set I := Subtype.val
    have hdir : Directed (· ⊇ ·) D := by
      intro C E
      rcases hc.total C.property E.property with h | h
      · exact ⟨C,Subset.rfl,h⟩
      · exact ⟨E,h,Subset.rfl⟩
    exact ⟨⋂ C : c, D C,admissible_iInter f hf D (fun C => hcP C.property) hdir,
      fun C hC => iInter_subset D ⟨C,hC⟩⟩
  obtain ⟨K,_,hm⟩ := zorn_superset_nonempty P lower univ (admissible_univ f hf)
  refine ⟨K,hm.1,?_⟩
  intro a ha b hb hab t ht htb
  have htrim := hm.1.trim ha hb (htb.1.trans htb.2).le hab
  exact (hm.2 htrim sdiff_subset ht).2 htb

end RauzyN4.R148PathParameterErasure
