import RauzyN4.R148QZCompactSupportRelativeSupport

/-! Actual compact-support Q/Z Mayer–Vietoris.
The connecting morphism is descended from the actual closed-support
relative sequence. Compactness supplies two support pieces; their common
enlargement proves choice-independence. No duality hypothesis is used. -/

noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148QZCompactSupportMayerVietoris
open R148QZRelativeCohomology R148QZCompactSupport R148QZCompactSupportOpen
open R148QZCompactSupportOpenNaturality R148QZCompactSupportDirected
open R148QZCohomologyWithSupportMayerVietoris R148QZCompactSupportRelativeSupport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- The universal property of the existing subspace colimit, written with
ambient compact supports. The inverse is the proved actual excision map. -/
def liftOn (n : ℕ) (U : Set X) (hU : IsOpen U) (M : ModuleCat.{0} Scalars)
    (f : ∀ (K : Compacts X), (K : Set X) ⊆ U → relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars] M)
    (hf : ∀ K L (hKL : K ≤ L) hKU hLU a,
      f L hLU (relativeSupportMap n K L hKL a) = f K hKU a) :
    CompactCohomology (TopCat.of U) n →ₗ[Scalars] M :=
  R148QZCompactSupport.lift (TopCat.of U) n M
    (fun K => (f (supportInAmbient (TopCat.of X) U K)
      (supportInAmbient_subset (TopCat.of X) U K)).comp
        (extensionAtSupport (TopCat.of X) U hU n K)) (by
      intro K L hKL a
      dsimp only [LinearMap.comp_apply]
      rw [extensionAtSupport_compatible]
      exact hf _ _ (supportInAmbient_mono (TopCat.of X) U hKL) _ _ _)

theorem liftOn_of_ambientRestriction (n : ℕ) (U : Set X) (hU : IsOpen U)
    (M : ModuleCat.{0} Scalars)
    (f : ∀ (K : Compacts X), (K : Set X) ⊆ U → relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars] M)
    (hf : ∀ K L (hKL : K ≤ L) hKU hLU a,
      f L hLU (relativeSupportMap n K L hKL a) = f K hKU a)
    (N : Compacts U) (K : Compacts X)
    (hNK : supportInAmbient (TopCat.of X) U N = K) (hKU : (K : Set X) ⊆ U)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    liftOn n U hU M f hf (ofSupport (TopCat.of U) n N
      (ambientRestriction (TopCat.of X) U N K hNK n a)) = f K hKU a := by
  subst K
  simp only [liftOn, lift_ofSupport, LinearMap.comp_apply]
  change f _ _ (extensionAtSupport (TopCat.of X) U hU n N
    (supportRestriction (TopCat.of X) U n N a)) = _
  rw [extensionAtSupport_supportRestriction]

theorem liftOn_toCompactOn (n : ℕ) (U : Set X) (hU : IsOpen U)
    (M : ModuleCat.{0} Scalars)
    (f : ∀ (K : Compacts X), (K : Set X) ⊆ U → relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars] M)
    (hf : ∀ K L (hKL : K ≤ L) hKU hLU a,
      f L hLU (relativeSupportMap n K L hKL a) = f K hKU a)
    (K : Compacts X) (hKU : (K : Set X) ⊆ U) (a : relativeCohomology n (K : Set X)ᶜ) :
    liftOn n U hU M f hf (toCompactOn n U K hKU a) = f K hKU a :=
  liftOn_of_ambientRestriction n U hU M f hf _ K
    (supportInSubspace_ambient (TopCat.of X) U K hKU) hKU a

/-- Compact supports are split using the fixed library's binary compact-cover theorem. -/
theorem exists_compact_support_pair (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts X) (hKUV : (K : Set X) ⊆ U ∪ V) :
    ∃ (A B : Compacts X), (A : Set X) ⊆ U ∧ (B : Set X) ⊆ V ∧ K ≤ A ⊔ B := by
  obtain ⟨A, B, hA, hB, hAU, hBV, hK⟩ := K.isCompact.binary_compact_cover hU hV hKUV
  exact ⟨⟨A, hA⟩, ⟨B, hB⟩, hAU, hBV, by change (K : Set X) ⊆ A ∪ B; rw [hK]⟩

def supportPairConnecting (n : ℕ) (U V : Set X) (K L : Compacts X)
    (hKU : (K : Set X) ⊆ U) (hLV : (L : Set X) ⊆ V) :
    relativeCohomology n ((K ⊔ L : Compacts X) : Set X)ᶜ →ₗ[Scalars]
      CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1) :=
  (toCompactOn (n + 1) (U ∩ V) (K ⊓ L) (fun _ hx => ⟨hKU hx.1, hLV hx.2⟩)).comp
    (closedSupportConnecting n (K : Set X) (L : Set X) K.isCompact.isClosed L.isCompact.isClosed)

def supportPairConnectingFrom (n : ℕ) (U V : Set X) (K A B : Compacts X)
    (hK : K ≤ A ⊔ B) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V) :
    relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars]
      CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1) :=
  (supportPairConnecting n U V A B hA hB).comp (relativeSupportMap n K (A ⊔ B) hK)

theorem supportPairConnecting_mono (n : ℕ) (U V : Set X)
    (A B C D : Compacts X) (hAC : A ≤ C) (hBD : B ≤ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V)
    (α : relativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    supportPairConnecting n U V C D hCU hDV
        (relativeSupportMap n (A ⊔ B) (C ⊔ D) (sup_le_sup hAC hBD) α) =
      supportPairConnecting n U V A B hAU hBV α := by
  have h := closedSupportConnecting_natural n
    (A : Set X) (B : Set X) (C : Set X) (D : Set X)
    A.isCompact.isClosed B.isCompact.isClosed C.isCompact.isClosed D.isCompact.isClosed
    hAC hBD
  have hh := LinearMap.congr_fun h α
  simp only [LinearMap.comp_apply] at hh
  exact (congrArg (toCompactOn (n + 1) (U ∩ V) (C ⊓ D)
      (fun _ hx => ⟨hCU hx.1, hDV hx.2⟩)) hh.symm).trans
    (toCompactOn_mono (n + 1) (U ∩ V) (A ⊓ B) (C ⊓ D) (inf_le_inf hAC hBD)
      (fun _ hx => ⟨hAU hx.1, hBV hx.2⟩) (fun _ hx => ⟨hCU hx.1, hDV hx.2⟩)
      (closedSupportConnecting n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed α))

theorem supportPairConnectingFrom_mono (n : ℕ) (U V : Set X)
    (K A B C D : Compacts X) (hK : K ≤ A ⊔ B) (hAC : A ≤ C) (hBD : B ≤ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V) :
    supportPairConnectingFrom n U V K C D (hK.trans (sup_le_sup hAC hBD)) hCU hDV =
      supportPairConnectingFrom n U V K A B hK hAU hBV := by
  ext α
  have h := LinearMap.congr_fun (relativeSupportMap_comp n K (A ⊔ B) (C ⊔ D)
    hK (sup_le_sup hAC hBD)) α
  change supportPairConnecting n U V C D hCU hDV
    (relativeSupportMap n K (C ⊔ D) _ α) = _
  rw [← h]
  exact supportPairConnecting_mono n U V A B C D hAC hBD hAU hBV hCU hDV _

theorem supportPairConnectingFrom_independent (n : ℕ) (U V : Set X)
    (K A B C D : Compacts X) (hK : K ≤ A ⊔ B) (hK' : K ≤ C ⊔ D)
    (hAU : (A : Set X) ⊆ U) (hBV : (B : Set X) ⊆ V)
    (hCU : (C : Set X) ⊆ U) (hDV : (D : Set X) ⊆ V) :
    supportPairConnectingFrom n U V K A B hK hAU hBV =
      supportPairConnectingFrom n U V K C D hK' hCU hDV := by
  exact (supportPairConnectingFrom_mono n U V K A B (A ⊔ C) (B ⊔ D) hK
    le_sup_left le_sup_left hAU hBV (union_subset hAU hCU) (union_subset hBV hDV)).symm.trans
      (supportPairConnectingFrom_mono n U V K C D (A ⊔ C) (B ⊔ D) hK'
        le_sup_right le_sup_right hCU hDV (union_subset hAU hCU) (union_subset hBV hDV))

private def supportCoverPair (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts X) (hKUV : (K : Set X) ⊆ U ∪ V) :
    {p : Compacts X × Compacts X // (p.1 : Set X) ⊆ U ∧ (p.2 : Set X) ⊆ V ∧ K ≤ p.1 ⊔ p.2} :=
  Classical.choice (by
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair U V hU hV K hKUV
    exact ⟨⟨(A, B), hA, hB, hK⟩⟩)

private def supportCoverConnectingAt (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (K : Compacts X) (hKUV : (K : Set X) ⊆ U ∪ V) :
    relativeCohomology n (K : Set X)ᶜ →ₗ[Scalars]
      CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1) :=
  let p := supportCoverPair U V hU hV K hKUV
  supportPairConnectingFrom n U V K p.val.1 p.val.2 p.property.2.2 p.property.1 p.property.2.1

private theorem supportCoverConnectingAt_eq (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (K : Compacts X) (hKUV : (K : Set X) ⊆ U ∪ V)
    (A B : Compacts X) (hK : K ≤ A ⊔ B)
    (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V) :
    supportCoverConnectingAt n U V hU hV K hKUV =
      supportPairConnectingFrom n U V K A B hK hA hB :=
  supportPairConnectingFrom_independent n U V K _ _ A B _ hK _ _ hA hB

private theorem supportCoverConnectingAt_mono (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (K L : Compacts X) (hKL : K ≤ L)
    (hKU : (K : Set X) ⊆ U ∪ V) (hLU : (L : Set X) ⊆ U ∪ V)
    (a : relativeCohomology n (K : Set X)ᶜ) :
    supportCoverConnectingAt n U V hU hV L hLU (relativeSupportMap n K L hKL a) =
      supportCoverConnectingAt n U V hU hV K hKU a := by
  obtain ⟨A, B, hA, hB, hL⟩ := exists_compact_support_pair U V hU hV L hLU
  rw [supportCoverConnectingAt_eq n U V hU hV L hLU A B hL hA hB,
    supportCoverConnectingAt_eq n U V hU hV K hKU A B (hKL.trans hL) hA hB]
  exact congrArg (supportPairConnecting n U V A B hA hB)
    (LinearMap.congr_fun (relativeSupportMap_comp n K L (A ⊔ B) hKL hL) a)

/-- The actual compact-support connecting map for any two literal opens. -/
def compactSupportConnecting (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    CompactCohomology (TopCat.of ↥(U ∪ V)) n →ₗ[Scalars]
      CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1) :=
  liftOn n (U ∪ V) (hU.union hV)
    (ModuleCat.of Scalars (CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1)))
    (supportCoverConnectingAt n U V hU hV) (supportCoverConnectingAt_mono n U V hU hV)

/-- Exact representative formula with the original actual closed-support δ. -/
theorem compactSupportConnecting_representative (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (A B : Compacts X)
    (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
    (a : relativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    compactSupportConnecting n U V hU hV
      (toCompactOn n (U ∪ V) (A ⊔ B) (union_subset_union hA hB) a) =
    toCompactOn (n + 1) (U ∩ V) (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩)
      (closedSupportConnecting n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed a) := by
  rw [compactSupportConnecting, liftOn_toCompactOn,
    supportCoverConnectingAt_eq n U V hU hV (A ⊔ B) _ A B le_rfl hA hB]
  simp only [supportPairConnectingFrom, relativeSupportMap_id, LinearMap.comp_id,
    supportPairConnecting, LinearMap.comp_apply]
  rfl

theorem supportPairConnecting_eq_zero_iff (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V)
    (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
    (α : relativeCohomology n ((A ⊔ B : Compacts X) : Set X)ᶜ) :
    supportPairConnecting n U V A B hA hB α = 0 ↔
      ∃ (C D : Compacts X) (hAC : A ≤ C) (hBD : B ≤ D),
        (C : Set X) ⊆ U ∧ (D : Set X) ⊆ V ∧
        closedSupportConnecting n (C : Set X) (D : Set X)
          C.isCompact.isClosed D.isCompact.isClosed
          (relativeSupportMap n (A ⊔ B) (C ⊔ D) (sup_le_sup hAC hBD) α) = 0 := by
  constructor
  · intro hα
    obtain ⟨L, hL, hABL, hzero⟩ :=
      (toCompactOn_eq_zero_iff (n + 1) (U ∩ V)
        (hU.inter hV) (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩) _).1 hα
    refine ⟨A ⊔ L, B ⊔ L, le_sup_left, le_sup_left,
      union_subset hA (fun _ hx => (hL hx).1),
      union_subset hB (fun _ hx => (hL hx).2), ?_⟩
    have hLC : L ≤ (A ⊔ L) ⊓ (B ⊔ L) := le_inf le_sup_right le_sup_right
    have hcomp := LinearMap.congr_fun
      (relativeSupportMap_comp (n + 1) (A ⊓ B) L ((A ⊔ L) ⊓ (B ⊔ L)) hABL hLC)
      (closedSupportConnecting n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed α)
    have hnat := LinearMap.congr_fun
      (closedSupportConnecting_natural n
        (A : Set X) (B : Set X) ((A ⊔ L : Compacts X) : Set X)
        ((B ⊔ L : Compacts X) : Set X) A.isCompact.isClosed B.isCompact.isClosed
        (A ⊔ L).isCompact.isClosed (B ⊔ L).isCompact.isClosed le_sup_left le_sup_left) α
    simp only [LinearMap.comp_apply] at hnat hcomp
    change relativeSupportMap (n + 1) (A ⊓ B) L hABL _ = 0 at hzero
    have hz := congrArg (relativeSupportMap (n + 1) L ((A ⊔ L) ⊓ (B ⊔ L)) hLC) hzero
    exact hnat.symm.trans (hcomp.symm.trans
      (hz.trans (map_zero (relativeSupportMap (n + 1) L ((A ⊔ L) ⊓ (B ⊔ L)) hLC))))
  · rintro ⟨C, D, hAC, hBD, hC, hD, hzero⟩
    rw [← supportPairConnecting_mono n U V A B C D hAC hBD hA hB hC hD α]
    exact (congrArg (toCompactOn (n + 1) (U ∩ V) (C ⊓ D)
      (fun _ hx => ⟨hC hx.1, hD hx.2⟩)) hzero).trans (map_zero _)

theorem support_pair_sum_representative_on (n : ℕ) (W : Set X) (A B : Compacts X)
    (hA : (A : Set X) ⊆ W) (hB : (B : Set X) ⊆ W)
    (a : relativeCohomology n (A : Set X)ᶜ)
    (b : relativeCohomology n (B : Set X)ᶜ) :
    toCompactOn n W A hA a +
        toCompactOn n W B hB b =
      toCompactOn n W (A ⊔ B) (union_subset hA hB)
        (relativeSupportMap n A (A ⊔ B) le_sup_left a +
          relativeSupportMap n B (A ⊔ B) le_sup_right b) := by
  rw [map_add]
  exact congrArg₂ (· + ·)
    (toCompactOn_mono n W A (A ⊔ B) le_sup_left
      hA (union_subset hA hB) a).symm
    (toCompactOn_mono n W B (A ⊔ B) le_sup_right
      hB (union_subset hA hB) b).symm

private theorem compact_support_inclusion_sum_zero_on_union (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (a : CompactCohomology (TopCat.of ↥(U ∩ V)) n) :
    extensionBetween (TopCat.of X) hU (hU.union hV) subset_union_left n
        (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left n a) +
      extensionBetween (TopCat.of X) hV (hU.union hV) subset_union_right n
        (-extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right n a) = 0 := by
  have hL := LinearMap.congr_fun (extensionBetween_comp (TopCat.of X)
    (hU.inter hV) hU (hU.union hV) inter_subset_left subset_union_left n) a
  have hR := LinearMap.congr_fun (extensionBetween_comp (TopCat.of X)
    (hU.inter hV) hV (hU.union hV) inter_subset_right subset_union_right n) a
  simp only [LinearMap.comp_apply] at hL hR
  rw [map_neg, hL, hR, add_neg_cancel]

/-- Exactness at the sum of the two actual compact-support cohomology groups. -/
theorem compactSupport_exact_middle (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (a : CompactCohomology (TopCat.of U) n) (b : CompactCohomology (TopCat.of V) n) :
    extensionBetween (TopCat.of X) hU (hU.union hV) subset_union_left n a +
      extensionBetween (TopCat.of X) hV (hU.union hV) subset_union_right n b = 0 ↔
    ∃ c : CompactCohomology (TopCat.of ↥(U ∩ V)) n,
      extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left n c = a ∧
      -extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right n c = b := by
  constructor
  · intro hab
    obtain ⟨A, hA, α, rfl⟩ := toCompactOn_exists_representative n U hU a
    obtain ⟨B, hB, β, rfl⟩ := toCompactOn_exists_representative n V hV b
    rw [toCompactOn_inclusion n U (U ∪ V) hU (hU.union hV) subset_union_left A hA α,
      toCompactOn_inclusion n V (U ∪ V) hV (hU.union hV) subset_union_right B hB β,
      support_pair_sum_representative_on] at hab
    obtain ⟨L, hLUV, hABL, hzero⟩ :=
      (toCompactOn_eq_zero_iff n (U ∪ V)
        (hU.union hV) (A ⊔ B) _ _).1 hab
    obtain ⟨E, F, hE, hF, hL⟩ := exists_compact_support_pair U V hU hV L hLUV
    let C := A ⊔ E
    let D := B ⊔ F
    have hAC : A ≤ C := le_sup_left
    have hBD : B ≤ D := le_sup_left
    have hC : (C : Set X) ⊆ U := union_subset hA hE
    have hD : (D : Set X) ⊆ V := union_subset hB hF
    have hLCD : L ≤ C ⊔ D := hL.trans (sup_le_sup le_sup_right le_sup_right)
    have hmap_comp (P Q R : Compacts X) (hPQ : P ≤ Q) (hQR : Q ≤ R)
        (ξ : relativeCohomology n (P : Set X)ᶜ) :
        relativeSupportMap n Q R hQR (relativeSupportMap n P Q hPQ ξ) =
          relativeSupportMap n P R (hPQ.trans hQR) ξ :=
      LinearMap.congr_fun (relativeSupportMap_comp n P Q R hPQ hQR) ξ
    have hs : relativeSupportMap n C (C ⊔ D) le_sup_left (relativeSupportMap n A C hAC α) +
        relativeSupportMap n D (C ⊔ D) le_sup_right (relativeSupportMap n B D hBD β) = 0 := by
      have hz := congrArg (relativeSupportMap n L (C ⊔ D) hLCD) hzero
      change relativeSupportMap n L (C ⊔ D) hLCD
        (relativeSupportMap n (A ⊔ B) L hABL _) = _ at hz
      simpa only [map_add, hmap_comp, map_zero] using hz
    obtain ⟨γ, hγC, hγD⟩ :=
      (closedSupport_middle_exact n (C : Set X) (D : Set X)
        C.isCompact.isClosed D.isCompact.isClosed
        (relativeSupportMap n A C hAC α) (relativeSupportMap n B D hBD β)).1 hs
    refine ⟨toCompactOn n (U ∩ V) (C ⊓ D)
      (fun _ hx => ⟨hC hx.1, hD hx.2⟩) γ, ?_, ?_⟩
    · erw [toCompactOn_inclusion n (U ∩ V) U (hU.inter hV) hU inter_subset_left]
      rw [← toCompactOn_mono n U (C ⊓ D) C inf_le_left _ hC]
      exact (congrArg (toCompactOn n U C hC) hγC).trans
        (toCompactOn_mono n U A C hAC hA hC α)
    · erw [toCompactOn_inclusion n (U ∩ V) V (hU.inter hV) hV inter_subset_right]
      rw [← toCompactOn_mono n V (C ⊓ D) D inf_le_right _ hD, ← map_neg]
      exact (congrArg (toCompactOn n V D hD) hγD).trans
        (toCompactOn_mono n V B D hBD hB hD β)
  · rintro ⟨γ, hγU, hγV⟩
    rw [← hγU, ← hγV]
    exact compact_support_inclusion_sum_zero_on_union n U V hU hV γ

/-- Exactness at actual compact-support cohomology of the union. -/
theorem compactSupport_exact_union (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (x : CompactCohomology (TopCat.of ↥(U ∪ V)) n) :
    compactSupportConnecting n U V hU hV x = 0 ↔
      ∃ a : CompactCohomology (TopCat.of U) n, ∃ b : CompactCohomology (TopCat.of V) n,
        extensionBetween (TopCat.of X) hU (hU.union hV) subset_union_left n a +
          extensionBetween (TopCat.of X) hV (hU.union hV) subset_union_right n b = x := by
  constructor
  · intro hx
    obtain ⟨K, hKUV, α, rfl⟩ := toCompactOn_exists_representative n
      (U ∪ V) (hU.union hV) x
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair U V hU hV K hKUV
    let α' := relativeSupportMap n K (A ⊔ B) hK α
    have hre : toCompactOn n (U ∪ V) (A ⊔ B)
        (union_subset_union hA hB) α' =
        toCompactOn n (U ∪ V) K hKUV α :=
      toCompactOn_mono n (U ∪ V) K (A ⊔ B) hK
        hKUV (union_subset_union hA hB) α
    rw [← hre, compactSupportConnecting_representative
      n U V hU hV A B hA hB α'] at hx
    obtain ⟨C, D, hAC, hBD, hC, hD, hzero⟩ :=
      (supportPairConnecting_eq_zero_iff n U V hU hV A B hA hB α').1 hx
    obtain ⟨a, b, hab⟩ :=
      (closedSupport_exact_union n (C : Set X) (D : Set X)
        C.isCompact.isClosed D.isCompact.isClosed _).1 hzero
    refine ⟨toCompactOn n U C hC a,
      toCompactOn n V D hD b, ?_⟩
    rw [toCompactOn_inclusion n U (U ∪ V) hU (hU.union hV) subset_union_left C hC a,
      toCompactOn_inclusion n V (U ∪ V) hV (hU.union hV) subset_union_right D hD b,
      support_pair_sum_representative_on]
    exact (congrArg (toCompactOn n (U ∪ V) (C ⊔ D)
      (union_subset_union hC hD)) hab).trans
      ((toCompactOn_mono n (U ∪ V) (A ⊔ B) (C ⊔ D)
        (sup_le_sup hAC hBD) (union_subset_union hA hB) (union_subset_union hC hD) α').trans hre)
  · rintro ⟨a, b, rfl⟩
    obtain ⟨A, hA, α, rfl⟩ := toCompactOn_exists_representative n U hU a
    obtain ⟨B, hB, β, rfl⟩ := toCompactOn_exists_representative n V hV b
    rw [toCompactOn_inclusion n U (U ∪ V) hU (hU.union hV) subset_union_left A hA α,
      toCompactOn_inclusion n V (U ∪ V) hV (hU.union hV) subset_union_right B hB β,
      support_pair_sum_representative_on,
      compactSupportConnecting_representative n U V hU hV A B hA hB]
    have hzero := (closedSupport_exact_union n (A : Set X) (B : Set X)
      A.isCompact.isClosed B.isCompact.isClosed _).2 ⟨α, β, rfl⟩
    exact (congrArg (toCompactOn (n + 1) (U ∩ V) (A ⊓ B)
      (fun _ hx => ⟨hA hx.1, hB hx.2⟩)) hzero).trans (map_zero _)

/-- Exactness at actual compact-support cohomology of the intersection. -/
theorem compactSupport_exact_inter (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (x : CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1)) :
    (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left (n + 1) x = 0 ∧
      extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right (n + 1) x = 0) ↔
      ∃ y : CompactCohomology (TopCat.of ↥(U ∪ V)) n,
        compactSupportConnecting n U V hU hV y = x := by
  constructor
  · rintro ⟨hxU, hxV⟩
    obtain ⟨K, hK, α, rfl⟩ := toCompactOn_exists_representative
      (n + 1) (U ∩ V) (hU.inter hV) x
    rw [toCompactOn_inclusion (n + 1) (U ∩ V) U (hU.inter hV) hU inter_subset_left] at hxU
    rw [toCompactOn_inclusion (n + 1) (U ∩ V) V (hU.inter hV) hV inter_subset_right] at hxV
    obtain ⟨A, hA, hKA, hαA⟩ :=
      (toCompactOn_eq_zero_iff (n + 1) U hU K
        (hK.trans inter_subset_left) α).1 hxU
    obtain ⟨B, hB, hKB, hαB⟩ :=
      (toCompactOn_eq_zero_iff (n + 1) V hV K
        (hK.trans inter_subset_right) α).1 hxV
    let β := relativeSupportMap (n + 1) K (A ⊓ B) (le_inf hKA hKB) α
    have hβA : relativeSupportMap (n + 1) (A ⊓ B) A inf_le_left β = 0 :=
      (LinearMap.congr_fun (relativeSupportMap_comp (n + 1) K (A ⊓ B) A
        (le_inf hKA hKB) inf_le_left) α).trans hαA
    have hβB : relativeSupportMap (n + 1) (A ⊓ B) B inf_le_right β = 0 :=
      (LinearMap.congr_fun (relativeSupportMap_comp (n + 1) K (A ⊓ B) B
        (le_inf hKA hKB) inf_le_right) α).trans hαB
    obtain ⟨γ, hγ⟩ :=
      (closedSupport_exact_inter n (A : Set X) (B : Set X)
        A.isCompact.isClosed B.isCompact.isClosed β).1 ⟨hβA, hβB⟩
    refine ⟨toCompactOn n (U ∪ V) (A ⊔ B)
      (union_subset_union hA hB) γ, ?_⟩
    rw [compactSupportConnecting_representative
      n U V hU hV A B hA hB, hγ]
    exact toCompactOn_mono (n + 1) (U ∩ V)
      K (A ⊓ B) (le_inf hKA hKB) hK _ α
  · rintro ⟨y, rfl⟩
    obtain ⟨K, hKUV, α, rfl⟩ := toCompactOn_exists_representative n
      (U ∪ V) (hU.union hV) y
    obtain ⟨A, B, hA, hB, hK⟩ := exists_compact_support_pair U V hU hV K hKUV
    rw [← toCompactOn_mono n (U ∪ V) K (A ⊔ B) hK
        hKUV (union_subset_union hA hB) α,
      compactSupportConnecting_representative
        n U V hU hV A B hA hB]
    have hzero := (closedSupport_exact_inter n
      (A : Set X) (B : Set X) A.isCompact.isClosed B.isCompact.isClosed _).2
      ⟨relativeSupportMap n K (A ⊔ B) hK α, rfl⟩
    constructor
    · erw [toCompactOn_inclusion (n + 1) (U ∩ V) U (hU.inter hV) hU inter_subset_left]
      erw [← toCompactOn_mono (n + 1) U
        (A ⊓ B) A inf_le_left _ hA, hzero.1, map_zero]
    · erw [toCompactOn_inclusion (n + 1) (U ∩ V) V (hU.inter hV) hV inter_subset_right]
      erw [← toCompactOn_mono (n + 1) V
        (A ⊓ B) B inf_le_right _ hB, hzero.2, map_zero]

end RauzyN4.R148QZCompactSupportMayerVietoris
