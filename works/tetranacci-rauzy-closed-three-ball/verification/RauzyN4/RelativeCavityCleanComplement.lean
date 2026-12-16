import RauzyN4.RelativeCavityHull
import RauzyN4.OriginalTailNoSplit

/-! A cavity-saturated compact interlayer leaves one actual connected tail.
The fixed early frontier prevents a retained complementary component from
escaping through the root. Every retained component on the end side must
therefore meet the one connected late region. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.RelativeCavityCleanComplement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]

/-- A component avoiding an entire frontier and meeting its open side
stays on that same side. -/
theorem component_stays_on_root_side (R A : Set X) (hR : IsOpen R)
    (hroot : frontier R ⊆ A) {x : X} (hx : x ∈ R \ A) :
    connectedComponentIn Aᶜ x ⊆ R := by
  have hcover : connectedComponentIn Aᶜ x ⊆ R ∪ (closure R)ᶜ := by
    intro z hz
    by_cases hr : z ∈ R
    · exact Or.inl hr
    · refine Or.inr ?_
      intro hc
      exact connectedComponentIn_subset _ _ hz
        (hroot ⟨hc, fun hi => hr (interior_subset hi)⟩)
  exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hR
    isClosed_closure.isOpen_compl
    (disjoint_left.mpr (fun z hz hn => hn (subset_closure hz))) hcover
    ⟨x, mem_connectedComponentIn hx.2, hx.1⟩

/-- A literal fixed point of relative cavity filling has no trapped
ambient complementary component. Each one meets outside the SAME support. -/
theorem saturated_component_reaches_support_complement
    (W A : Set X) (hsat : RelativeCavityHull.filled W A = A)
    {x : X} (hx : x ∉ A) :
    ∃ a : ↥(Wᶜ), x ∈ connectedComponentIn Aᶜ a.val := by
  have h : x ∉ RelativeCavityHull.filled W A := fun hxH => hx (hsat ▸ hxH)
  change ¬ x ∉ ⋃ a : ↥(Wᶜ), connectedComponentIn Aᶜ a.val at h
  exact mem_iUnion.mp (Classical.not_not.mp h)

/-- Exact original-side complement formula for a saturated interlayer.
`R` is the early open region, `T` the later open region, and `U` the
original domain. No simple-connectivity or group hypothesis is needed
for this ambient component identification. -/
theorem saturated_end_complement_eq
    (U R T A : Set X) (hR : IsOpen R) (hT : IsPreconnected T)
    (hTR : T ⊆ R) (hroot : frontier R ⊆ A)
    (hAW : A ⊆ closure R \ T)
    (hsat : RelativeCavityHull.filled (closure R \ T) A = A)
    {y : X} (hy : y ∈ T ∩ U) :
    (closure R ∩ U) \ A = connectedComponentIn Aᶜ y ∩ U := by
  have hTA : T ⊆ Aᶜ := fun z hz ha => (hAW ha).2 hz
  have hTcomponent : T ⊆ connectedComponentIn Aᶜ y :=
    hT.subset_connectedComponentIn hy.1 hTA
  ext x
  constructor
  · rintro ⟨⟨hxR, hxU⟩, hxA⟩
    have hxR' : x ∈ R := by
      by_contra hn
      exact hxA (hroot ⟨hxR, fun hi => hn (interior_subset hi)⟩)
    obtain ⟨a, hxa⟩ := saturated_component_reaches_support_complement
      (closure R \ T) A hsat hxA
    have haA : a.val ∉ A := fun ha => a.property (hAW ha)
    have hax : a.val ∈ connectedComponentIn Aᶜ x := by
      rw [← connectedComponentIn_eq hxa]
      exact mem_connectedComponentIn haA
    have haR : a.val ∈ R :=
      component_stays_on_root_side R A hR hroot ⟨hxR', hxA⟩ hax
    have haT : a.val ∈ T := by
      by_contra hn
      exact a.property ⟨subset_closure haR, hn⟩
    refine ⟨?_, hxU⟩
    rw [connectedComponentIn_eq (hTcomponent haT)]
    exact hxa
  · rintro ⟨hx, hxU⟩
    exact ⟨⟨subset_closure
      (component_stays_on_root_side R A hR hroot ⟨hTR hy.1, hTA hy.1⟩ hx),
      hxU⟩, connectedComponentIn_subset _ _ hx⟩

/-- In a simply connected locally path connected ambient space, removing
the original closed complement cannot split this retained component.
The resulting end neighborhood is path connected in the literal domain. -/
theorem saturated_end_complement_pathConnected
    [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
    (U R T A : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    (hR : IsOpen R) (hT : IsPreconnected T)
    (hTR : T ⊆ R) (hroot : frontier R ⊆ A)
    (hA : IsClosed A) (hAU : A ⊆ U)
    (hAW : A ⊆ closure R \ T)
    (hsat : RelativeCavityHull.filled (closure R \ T) A = A)
    (hne : (T ∩ U).Nonempty) : IsPathConnected ((closure R ∩ U) \ A) := by
  obtain ⟨y, hy⟩ := hne
  have hyA : y ∈ U \ A := ⟨hy.2, fun ha => (hAW ha).2 hy.1⟩
  rw [saturated_end_complement_eq U R T A hR hT hTR hroot hAW hsat hy,
    ← OriginalTailNoSplit.original_tail_component_formula U A hU hcU hA hAU hyA]
  exact isPathConnected_pathComponentIn hyA

end RauzyN4.RelativeCavityCleanComplement
