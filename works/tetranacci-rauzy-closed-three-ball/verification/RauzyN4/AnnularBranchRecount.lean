import RauzyN4.AnnularFiniteBranches
import Mathlib.Topology.Connected.Clopen

/-!
Rebuilding the actual normal one-manifold triangulation after surgery
does not reset its complexity.  A connected old surviving branch lies
inside one actual new connected component.  The resulting map from
the finite surviving family onto the new component set is constructed
inside the proof; no component correspondence is an input.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularFiniteBranches.Data

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {S Bd : Set E}

theorem isClopen_preimage_carrier (T : Data S Bd) (c : T.Branch) :
    IsClopen (((↑) : S → E) ⁻¹' T.carrier c) := by
  have hcomp : (((↑) : S → E) ⁻¹' T.carrier c)ᶜ =
      ((↑) : S → E) ⁻¹' (S \ T.carrier c) := by
    ext x
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  have hc : IsClosed ((((↑) : S → E) ⁻¹' T.carrier c)ᶜ) :=
    hcomp.symm ▸ (T.rest_closed c).preimage continuous_subtype_val
  exact ⟨(T.branch_closed c).preimage continuous_subtype_val,
    by simpa only [compl_compl] using hc.isOpen_compl⟩

/-- A connected subset meeting one of the actual finite components
stays in that component.  Isolation is derived from the actual finite
closed component family. -/
theorem connected_subset_carrier_of_meets (T : Data S Bd)
    {C : Set E} (hC : IsConnected C) (hCS : C ⊆ S)
    (c : T.Branch) (hmeets : (C ∩ T.carrier c).Nonempty) : C ⊆ T.carrier c := by
  let e : C → S := fun x => ⟨x.val, hCS x.property⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  have hclopen : IsClopen (e ⁻¹' (((↑) : S → E) ⁻¹' T.carrier c)) :=
    (T.isClopen_preimage_carrier c).preimage he
  letI : PreconnectedSpace C := isPreconnected_iff_preconnectedSpace.mp hC.isPreconnected
  obtain ⟨x, hxC, hxc⟩ := hmeets
  have hwhole := isPreconnected_univ.subset_isClopen hclopen
    (show (univ ∩ e ⁻¹' (((↑) : S → E) ⁻¹' T.carrier c)).Nonempty from
      ⟨⟨x, hxC⟩, mem_univ _, hxc⟩)
  intro y hy
  exact hwhole (show (⟨y, hy⟩ : C) ∈ univ from mem_univ _)

/-- A finite connected cover bounds the number of actual connected
components, independently of how the new locus was triangulated. -/
theorem branch_card_le_of_finite_connected_cover
    (T : Data S Bd) {ι : Type*} [Fintype ι]
    (B : ι → Set E) (hB : ∀ i, IsConnected (B i)) (hcover : S = ⋃ i, B i) :
    Nat.card T.Branch ≤ Fintype.card ι := by
  have hsub (i : ι) : B i ⊆ S := hcover.symm ▸ subset_iUnion B i
  have hchoose : ∀ i : ι, ∃ c : T.Branch, B i ⊆ T.carrier c := by
    intro i
    obtain ⟨x, hx⟩ := (hB i).nonempty
    obtain ⟨c, hxc⟩ := mem_iUnion.mp (T.iUnion_carrier.symm.subset (hsub i hx))
    exact ⟨c, T.connected_subset_carrier_of_meets (hB i) (hsub i) c ⟨x, hx, hxc⟩⟩
  choose f hf using hchoose
  have hsurj : Function.Surjective f := by
    intro c
    obtain ⟨x, hxc⟩ := (T.branch_connected c).nonempty
    have hxS := T.carrier_subset c hxc
    rw [hcover] at hxS
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxS
    refine ⟨i, ?_⟩
    by_contra hic
    exact disjoint_left.mp (T.pairwise_disjoint hic) (hf i hxi) hxc
  simpa only [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hsurj

/-- The actual rebuilt branch count is at most the number of surviving
old branches.  Only the literal new-locus equality is supplied. -/
theorem branch_card_le_of_eq_subfamily
    {S₀ Bd₀ S₁ Bd₁ : Set E} (T₀ : Data S₀ Bd₀) (T₁ : Data S₁ Bd₁)
    (J : Finset T₀.Branch) (hnew : S₁ = ⋃ c ∈ J, T₀.carrier c) :
    Nat.card T₁.Branch ≤ J.card := by
  have hcover : S₁ = ⋃ c : J, T₀.carrier c := by
    rw [hnew]
    ext x
    constructor
    · intro hx
      obtain ⟨c, hc⟩ := mem_iUnion.mp hx
      obtain ⟨hcJ, hxc⟩ := mem_iUnion.mp hc
      exact mem_iUnion.mpr ⟨⟨c, hcJ⟩, hxc⟩
    · intro hx
      obtain ⟨c, hxc⟩ := mem_iUnion.mp hx
      exact mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨c.property, hxc⟩⟩
  simpa using T₁.branch_card_le_of_finite_connected_cover
    (fun c : J => T₀.carrier c) (fun c => T₀.branch_connected c) hcover

/-- Strict surgery descent survives the actual triangulation rebuild. -/
theorem branch_card_lt_of_eq_strict_subfamily
    {S₀ Bd₀ S₁ Bd₁ : Set E} (T₀ : Data S₀ Bd₀) (T₁ : Data S₁ Bd₁)
    (J : Finset T₀.Branch) (hnew : S₁ = ⋃ c ∈ J, T₀.carrier c)
    (hstrict : J.card < Fintype.card T₀.Branch) :
    Nat.card T₁.Branch < Nat.card T₀.Branch := by
  simpa only [Nat.card_eq_fintype_card] using
    (T₀.branch_card_le_of_eq_subfamily T₁ J hnew).trans_lt hstrict

theorem space_eq_empty_of_branch_card_zero (T : Data S Bd)
    (hzero : Nat.card T.Branch = 0) : S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨c, hxc⟩ := mem_iUnion.mp (T.iUnion_carrier.symm.subset hx)
  have hpos : 0 < Fintype.card T.Branch := Fintype.card_pos_iff.mpr ⟨c⟩
  have hz : Fintype.card T.Branch = 0 := by simpa only [Nat.card_eq_fintype_card] using hzero
  omega

end RauzyN4.AnnularFiniteBranches.Data
