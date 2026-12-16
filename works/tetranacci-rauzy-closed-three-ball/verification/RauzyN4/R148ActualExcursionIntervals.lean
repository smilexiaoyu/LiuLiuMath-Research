import RauzyN4.R148ClosedCoverExcursionEndpoints
import RauzyN4.R148ActualCofinalStoppingCores
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Order.IntermediateValue

/-!
Automatic interval classification of every actual off-old-set excursion.

The component is computed from the whole continuous path and the literal
closed old set. No maximal-interval or endpoint certificate is an input.
The four possible relative interval shapes include both terminal components.
Every full closed excursion interval stays in the second closed carrier.
The finite actual old-cell union supplies its own closedness internally.

This does not assert finite segmentation, a filling, or simple connectivity.
-/

noncomputable section
open Set Topology
open scoped unitInterval

namespace RauzyN4.R148ActualExcursionIntervals

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem included_inf_eq_zero {C : Set I} (hopen : IsOpen C)
    (hbelow : BddBelow C) (hmem : sInf C ∈ C) : sInf C = 0 := by
  by_contra hne
  have hpos : (0 : I) < sInf C :=
    lt_of_le_of_ne unitInterval.nonneg' (Ne.symm hne)
  obtain ⟨u, hu, hsub⟩ :=
    exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds hmem) ⟨0, hpos⟩
  obtain ⟨v, huv, hv⟩ := exists_between hu
  have hvC : v ∈ C := hsub ⟨huv, hv.le⟩
  exact hv.not_ge (csInf_le hbelow hvC)

private theorem included_sup_eq_one {C : Set I} (hopen : IsOpen C)
    (habove : BddAbove C) (hmem : sSup C ∈ C) : sSup C = 1 := by
  by_contra hne
  have hlt : sSup C < (1 : I) :=
    lt_of_le_of_ne unitInterval.le_one' hne
  obtain ⟨u, hu, hsub⟩ :=
    exists_Ico_subset_of_mem_nhds (hopen.mem_nhds hmem) ⟨1, hlt⟩
  obtain ⟨v, hv, hvu⟩ := exists_between hu
  have hvC : v ∈ C := hsub ⟨hv.le, hvu⟩
  exact hv.not_ge (le_csSup habove hvC)

private theorem open_connected_interval_normalize {C : Set I}
    (hconnected : IsConnected C) (hopen : IsOpen C) :
    ∃ a b : I, a < b ∧
      (C = Ioo a b ∨ C = Ico 0 b ∨ C = Ioc a 1 ∨ C = univ) := by
  have hbelow : BddBelow C := ⟨0, fun _ _ => unitInterval.nonneg'⟩
  have habove : BddAbove C := ⟨1, fun _ _ => unitInterval.le_one'⟩
  obtain ⟨u, v, huv, hUV⟩ := hopen.exists_Ioo_subset hconnected.nonempty
  obtain ⟨m₁, hum₁, hm₁v⟩ := exists_between huv
  obtain ⟨m₂, hm₁m₂, hm₂v⟩ := exists_between hm₁v
  have hm₁C : m₁ ∈ C := hUV ⟨hum₁, hm₁v⟩
  have hm₂C : m₂ ∈ C := hUV ⟨hum₁.trans hm₁m₂, hm₂v⟩
  have hab : sInf C < sSup C :=
    (csInf_le hbelow hm₁C).trans_lt (hm₁m₂.trans_le (le_csSup habove hm₂C))
  have hinner : Ioo (sInf C) (sSup C) ⊆ C :=
    hconnected.Ioo_csInf_csSup_subset hbelow habove
  have houter : C ⊆ Icc (sInf C) (sSup C) :=
    subset_Icc_csInf_csSup hbelow habove
  rcases mem_Icc_Ico_Ioc_Ioo_of_subset_of_subset hinner houter with hcc | hco | hoc | hoo
  · have hinf : sInf C ∈ C := hcc.ge ⟨le_rfl, hab.le⟩
    have hsup : sSup C ∈ C := hcc.ge ⟨hab.le, le_rfl⟩
    have hzero := included_inf_eq_zero hopen hbelow hinf
    have hone := included_sup_eq_one hopen habove hsup
    refine ⟨sInf C, sSup C, hab, Or.inr (Or.inr (Or.inr ?_))⟩
    calc
      C = Icc (sInf C) (sSup C) := hcc
      _ = Icc (0 : I) 1 := by rw [hzero, hone]
      _ = univ := unitInterval.univ_eq_Icc.symm
  · have hinf : sInf C ∈ C := hco.ge ⟨le_rfl, hab⟩
    have hzero := included_inf_eq_zero hopen hbelow hinf
    refine ⟨sInf C, sSup C, hab, Or.inr (Or.inl ?_)⟩
    calc
      C = Ico (sInf C) (sSup C) := hco
      _ = Ico (0 : I) (sSup C) := by rw [hzero]
  · have hsup : sSup C ∈ C := hoc.ge ⟨hab, le_rfl⟩
    have hone := included_sup_eq_one hopen habove hsup
    refine ⟨sInf C, sSup C, hab, Or.inr (Or.inr (Or.inl ?_))⟩
    calc
      C = Ioc (sInf C) (sSup C) := hoc
      _ = Ioc (sInf C) (1 : I) := by rw [hone]
  · exact ⟨sInf C, sSup C, hab, Or.inl hoo⟩

private theorem off_component_interval_normalize
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A : Set X) (hA : IsClosed A)
    (z : I) (hz : γ z ∉ A) :
    ∃ a b : I, a < b ∧
      (connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioo a b ∨
       connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ico 0 b ∨
       connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioc a 1 ∨
       connectedComponentIn ((γ ⁻¹' A)ᶜ) z = univ) := by
  letI : LocallyPathConnectedSpace I :=
    (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
  have hO : IsOpen ((γ ⁻¹' A)ᶜ) :=
    (hA.preimage γ.continuous).isOpen_compl
  exact open_connected_interval_normalize
    (isConnected_connectedComponentIn_iff.mpr hz) hO.connectedComponentIn

private theorem left_terminal_controls
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A B : Set X) (hB : IsClosed B)
    (hcover : ∀ t : I, γ t ∈ A ∪ B)
    (b z : I) (hz : γ z ∉ A)
    (hcomponent : connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ico 0 b) :
    γ b ∈ A ∩ B ∧ ∀ t ∈ Icc 0 b, γ t ∈ B := by
  let O : Set I := (γ ⁻¹' A)ᶜ
  have hzC : z ∈ Ico 0 b := hcomponent ▸ mem_connectedComponentIn hz
  have h0b : (0 : I) < b := hzC.1.trans_lt hzC.2
  have hout : ∀ t ∈ Ioo 0 b, γ t ∉ A := by
    intro t ht
    exact connectedComponentIn_subset O z (hcomponent.symm ▸ ⟨ht.1.le, ht.2⟩)
  have hall :=
    RauzyN4.R148ClosedCoverExcursionEndpoints.closed_cover_full_excursion_interval
      γ A B hB hcover 0 b h0b hout
  have hbA : γ b ∈ A := by
    by_contra hb
    have hsub : Icc 0 b ⊆ O := by
      intro t ht
      by_cases htb : t = b
      · subst t
        exact hb
      · exact connectedComponentIn_subset O z
          (hcomponent.symm ▸ ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩)
    have hmax : Icc 0 b ⊆ connectedComponentIn O z :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨hzC.1, hzC.2.le⟩ hsub
    have hbC : b ∈ Ico 0 b := hcomponent ▸ hmax ⟨h0b.le, le_rfl⟩
    exact (lt_irrefl b) hbC.2
  exact ⟨⟨hbA, hall b ⟨h0b.le, le_rfl⟩⟩, hall⟩

private theorem right_terminal_controls
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A B : Set X) (hB : IsClosed B)
    (hcover : ∀ t : I, γ t ∈ A ∪ B)
    (a z : I) (hz : γ z ∉ A)
    (hcomponent : connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioc a 1) :
    γ a ∈ A ∩ B ∧ ∀ t ∈ Icc a 1, γ t ∈ B := by
  let O : Set I := (γ ⁻¹' A)ᶜ
  have hzC : z ∈ Ioc a 1 := hcomponent ▸ mem_connectedComponentIn hz
  have ha1 : a < (1 : I) := hzC.1.trans_le hzC.2
  have hout : ∀ t ∈ Ioo a 1, γ t ∉ A := by
    intro t ht
    exact connectedComponentIn_subset O z (hcomponent.symm ▸ ⟨ht.1, ht.2.le⟩)
  have hall :=
    RauzyN4.R148ClosedCoverExcursionEndpoints.closed_cover_full_excursion_interval
      γ A B hB hcover a 1 ha1 hout
  have haA : γ a ∈ A := by
    by_contra ha
    have hsub : Icc a 1 ⊆ O := by
      intro t ht
      by_cases hta : t = a
      · subst t
        exact ha
      · exact connectedComponentIn_subset O z
          (hcomponent.symm ▸ ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩)
    have hmax : Icc a 1 ⊆ connectedComponentIn O z :=
      isPreconnected_Icc.subset_connectedComponentIn ⟨hzC.1.le, hzC.2⟩ hsub
    have haC : a ∈ Ioc a 1 := hcomponent ▸ hmax ⟨le_rfl, ha1.le⟩
    exact (lt_irrefl a) haC.1
  exact ⟨⟨haA, hall a ⟨le_rfl, ha1.le⟩⟩, hall⟩

/-- Automatic classification of every off-A component of a whole continuous
path. Internal excursions have two contact endpoints; each terminal excursion
has its contact endpoint. All closed excursion parameters remain in B. -/
theorem closed_cover_excursion_interval_classification
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ t : I, γ t ∈ A ∪ B) (z : I) (hz : γ z ∉ A) :
    ∃ a b : I, a < b ∧
      ((connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioo a b ∧
        γ a ∈ A ∩ B ∧ γ b ∈ A ∩ B ∧ ∀ t ∈ Icc a b, γ t ∈ B) ∨
       (connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ico 0 b ∧
        γ b ∈ A ∩ B ∧ ∀ t ∈ Icc 0 b, γ t ∈ B) ∨
       (connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioc a 1 ∧
        γ a ∈ A ∩ B ∧ ∀ t ∈ Icc a 1, γ t ∈ B) ∨
       (connectedComponentIn ((γ ⁻¹' A)ᶜ) z = univ ∧ ∀ t : I, γ t ∈ B)) := by
  obtain ⟨a, b, hab, hcomponent⟩ := off_component_interval_normalize γ A hA z hz
  rcases hcomponent with hio | hco | hoc | hu
  · exact ⟨a, b, hab, Or.inl ⟨hio,
      RauzyN4.R148ClosedCoverExcursionEndpoints.closed_cover_excursion_component_endpoints
        γ A B hB hcover a b z hab hz hio⟩⟩
  · have hcontrols := left_terminal_controls γ A B hB hcover b z hz hco
    exact ⟨a, b, hab, Or.inr (Or.inl ⟨hco, hcontrols⟩)⟩
  · have hcontrols := right_terminal_controls γ A B hB hcover a z hz hoc
    exact ⟨a, b, hab, Or.inr (Or.inr (Or.inl ⟨hoc, hcontrols⟩))⟩
  · refine ⟨a, b, hab, Or.inr (Or.inr (Or.inr ⟨hu, ?_⟩))⟩
    intro t
    have ht : t ∈ connectedComponentIn ((γ ⁻¹' A)ᶜ) z := by
      rw [hu]
      exact mem_univ _
    exact (hcover t).resolve_left (connectedComponentIn_subset _ _ ht)

/-- The actual components cover every off-A parameter, and any two of them
are equal or disjoint. No countable enumeration or finite sample is assumed. -/
theorem closed_cover_excursion_components_cover_disjoint
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A : Set X) :
    let O : Set I := (γ ⁻¹' A)ᶜ
    (O = ⋃ z : O, connectedComponentIn O (z : I)) ∧
      ∀ z w : O,
        connectedComponentIn O (z : I) = connectedComponentIn O (w : I) ∨
        Disjoint (connectedComponentIn O (z : I)) (connectedComponentIn O (w : I)) := by
  classical
  dsimp only
  let O : Set I := (γ ⁻¹' A)ᶜ
  constructor
  · apply Set.Subset.antisymm
    · intro t ht
      exact mem_iUnion.mpr ⟨⟨t, ht⟩, mem_connectedComponentIn ht⟩
    · intro t ht
      obtain ⟨z, hz⟩ := mem_iUnion.mp ht
      exact connectedComponentIn_subset O (z : I) hz
  · intro z w
    by_cases he : connectedComponentIn O (z : I) = connectedComponentIn O (w : I)
    · exact Or.inl he
    · refine Or.inr (Set.disjoint_left.mpr ?_)
      intro t htz htw
      exact he ((connectedComponentIn_eq htz).trans (connectedComponentIn_eq htw).symm)

private theorem strict_excursions_of_endpoints_in_first
    {X : Type*} [TopologicalSpace X] {x y : X}
    (γ : Path x y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ t : I, γ t ∈ A ∪ B) (hx : x ∈ A) (hy : y ∈ A)
    (z : I) (hz : γ z ∉ A) :
    ∃ a b : I, a < b ∧ connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioo a b ∧
      γ a ∈ A ∩ B ∧ γ b ∈ A ∩ B ∧ ∀ t ∈ Icc a b, γ t ∈ B := by
  have hzero : γ 0 ∈ A := by rwa [γ.source]
  have hone : γ 1 ∈ A := by rwa [γ.target]
  obtain ⟨a, b, hab, hcases⟩ :=
    closed_cover_excursion_interval_classification γ A B hA hB hcover z hz
  rcases hcases with hio | hco | hoc | hu
  · exact ⟨a, b, hab, hio⟩
  · have hzC : z ∈ Ico 0 b := hco.1 ▸ mem_connectedComponentIn hz
    have h0b : (0 : I) < b := hzC.1.trans_lt hzC.2
    have h0 : (0 : I) ∈ connectedComponentIn ((γ ⁻¹' A)ᶜ) z :=
      hco.1.symm ▸ ⟨le_rfl, h0b⟩
    exact False.elim (connectedComponentIn_subset _ _ h0 hzero)
  · have hzC : z ∈ Ioc a 1 := hoc.1 ▸ mem_connectedComponentIn hz
    have ha1 : a < (1 : I) := hzC.1.trans_le hzC.2
    have h1 : (1 : I) ∈ connectedComponentIn ((γ ⁻¹' A)ᶜ) z :=
      hoc.1.symm ▸ ⟨ha1, le_rfl⟩
    exact False.elim (connectedComponentIn_subset _ _ h1 hone)
  · have h0 : (0 : I) ∈ connectedComponentIn ((γ ⁻¹' A)ᶜ) z := by
      rw [hu.1]
      exact mem_univ _
    exact False.elim (connectedComponentIn_subset _ _ h0 hzero)

private theorem finite_old_cell_union_isClosed (old : Finset OriginalStopping.Blocks) :
    IsClosed (⋃ b ∈ old, OriginalStopping.planeCell b) := by
  have hcompact : IsCompact (⋃ b ∈ old, OriginalStopping.planeCell b) :=
    old.isCompact_biUnion
      (fun b _ => RauzyN4.R148ActualCofinalStoppingCores.whole_planeCell_isCompact b)
  exact hcompact.isClosed

/-- Arbitrary paths in the literal finite old-cell union plus one complete
actual new cell have the full four-way excursion classification. Both carrier
closedness facts are derived internally from the actual whole cells. -/
theorem actual_finite_stopping_cell_excursion_interval_classification
    (old : Finset OriginalStopping.Blocks) (blocks : OriginalStopping.Blocks) :
    let P : Set stablePlane := ⋃ b ∈ old, OriginalStopping.planeCell b
    ∀ x y : ↥(P ∪ OriginalStopping.planeCell blocks), ∀ γ : Path x y,
      ∀ z : I, (γ z : stablePlane) ∉ P →
        ∃ a b : I, a < b ∧
          ((connectedComponentIn
              (((fun t : I => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = Ioo a b ∧
            (γ a : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
            (γ b : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
              ∀ t ∈ Icc a b, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks) ∨
           (connectedComponentIn
              (((fun t : I => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = Ico 0 b ∧
            (γ b : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
              ∀ t ∈ Icc 0 b, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks) ∨
           (connectedComponentIn
              (((fun t : I => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = Ioc a 1 ∧
            (γ a : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
              ∀ t ∈ Icc a 1, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks) ∨
           (connectedComponentIn
              (((fun t : I => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = univ ∧
              ∀ t : I, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks)) := by
  dsimp only
  intro x y γ z hz
  let P : Set stablePlane := ⋃ b ∈ old, OriginalStopping.planeCell b
  let γ' : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  exact closed_cover_excursion_interval_classification γ' P
    (OriginalStopping.planeCell blocks) (finite_old_cell_union_isClosed old)
    (OriginalStopping.planeCell_isClosed blocks) (fun t => (γ t).property) z hz

/-- With both original endpoints in the literal finite old set, every actual
off-old component is automatically a strict Ioo excursion. Its exact two
endpoints lie in the full contact and its entire Icc stays in the actual cell. -/
theorem actual_finite_stopping_cell_excursion_intervals_with_endpoints_in_old
    (old : Finset OriginalStopping.Blocks) (blocks : OriginalStopping.Blocks) :
    let P : Set stablePlane := ⋃ b ∈ old, OriginalStopping.planeCell b
    ∀ x y : ↥(P ∪ OriginalStopping.planeCell blocks), ∀ γ : Path x y,
      (x : stablePlane) ∈ P → (y : stablePlane) ∈ P →
        ∀ z : I, (γ z : stablePlane) ∉ P →
          ∃ a b : I, a < b ∧
            connectedComponentIn
              (((fun t : I => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = Ioo a b ∧
            (γ a : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
            (γ b : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
              ∀ t ∈ Icc a b, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks := by
  dsimp only
  intro x y γ hx hy z hz
  let P : Set stablePlane := ⋃ b ∈ old, OriginalStopping.planeCell b
  let γ' : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  exact strict_excursions_of_endpoints_in_first γ' P
    (OriginalStopping.planeCell blocks) (finite_old_cell_union_isClosed old)
    (OriginalStopping.planeCell_isClosed blocks) (fun t => (γ t).property) hx hy z hz

end RauzyN4.R148ActualExcursionIntervals
