import RauzyN4.R148QZCapCover
import RauzyN4.R148QZCapEmpty
import RauzyN4.R148QZCompactSupportVanishingBasis

/-! Local-to-global gluing for the actual Q/Z compact-support cap. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCapBasis
open R148QZCompactSupport R148QZCompactSupportCap R148QZCompactSupportHomeomorph
open R148QZCapOpenCover R148QZCapCover R148QZCapEmpty R148QZCapHomeomorphTransfer
open R148QZCompactSupportVanishingBasis
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem capProperty_union (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hPU : CapProperty (TopCat.of X) n U) (hPV : CapProperty (TopCat.of X) n V)
    (hPI : CapProperty (TopCat.of X) n (U ∩ V))
    (hvanish : ∀ q : ℕ, n < q → ∀ S : Set X, IsOpen S →
      Subsingleton (CompactCohomology (TopCat.of S) q)) :
    CapProperty (TopCat.of X) n (U ∪ V) := by
  intro k m hkm c hp
  let A : Set ↥(U ∪ V) := Subtype.val ⁻¹' U
  let B : Set ↥(U ∪ V) := Subtype.val ⁻¹' V
  have hA : IsOpen A := hU.preimage continuous_subtype_val
  have hB : IsOpen B := hV.preimage continuous_subtype_val
  apply compactSupportCap_bijective_of_two_open_cover n A B hA hB
    (fun p => p.property) ?_ ?_ k m hkm c hp
  · intro S hS
    rcases hS with rfl | rfl | rfl
    · exact capProperty_preimage (TopCat.of X) n (U ∪ V) U subset_union_left hPU
    · exact capProperty_preimage (TopCat.of X) n (U ∪ V) V subset_union_right hPV
    · exact capProperty_preimage (TopCat.of X) n (U ∪ V) (U ∩ V)
        (inter_subset_left.trans subset_union_left) hPI
  · intro q hq
    let e : ↥(A ∩ B) ≃ₜ ↥(U ∩ V) :=
      _root_.Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange
        (show U ∩ V ⊆ range (Subtype.val : ↥(U ∪ V) → X) from
          fun x hx => ⟨⟨x, Or.inl hx.1⟩, rfl⟩)
    letI := hvanish q hq (U ∩ V) (hU.inter hV)
    exact (compactSupportEquiv e q).injective.subsingleton

/-- The fixed proved topological basis induction applies to the actual cap
property.  The binary and directed steps are genuine map-level theorems. -/
theorem capProperty_of_basis (n : ℕ) (B : Set (Set X)) (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B ∨ U ∩ V = ∅)
    (hseed : ∀ S ∈ B, CapProperty (TopCat.of X) n S)
    (hvanish : ∀ q : ℕ, n < q → ∀ S : Set X, IsOpen S →
      Subsingleton (CompactCohomology (TopCat.of S) q))
    (W : Set X) (hW : IsOpen W) : CapProperty (TopCat.of X) n W := by
  exact hB.isOpen_induction_of_union_of_directed_sUnion hinter
    (capProperty_empty (TopCat.of X) n) hseed
    (fun U V hU hV hPU hPV hPI => capProperty_union n U V hU hV hPU hPV hPI hvanish)
    (fun S hSne hdir hS => capProperty_directed_sUnion (TopCat.of X) n S hSne hdir hS) hW

/-- Every open subset of an actual finite-dimensional normed real space of
dimension at least two satisfies Q/Z cap duality in complementary degrees. -/
theorem capProperty_euclidean_open
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E) (W : Set E) (hW : IsOpen W) :
    CapProperty (TopCat.of E) (Module.finrank ℝ E) W := by
  obtain ⟨B, hB, hinter, hhomeo⟩ :=
    exists_isTopologicalBasis_inter_homeomorph_of_finiteDimensional (E := E)
  apply capProperty_of_basis (Module.finrank ℝ E) B hB
    (fun U hU V hV => Or.inl (hinter U hU V hV)) ?_ ?_ W hW
  · intro S hS k m hkm c hp
    rcases S.eq_empty_or_nonempty with rfl | hSne
    · exact cap_bijective_of_isEmpty (TopCat.of (∅ : Set E)) k m c
    · obtain ⟨e⟩ := hhomeo S hS hSne
      exact R148QZCompactSupportHomeomorph.compactSupportCap_bijective_of_homeomorph
        e.symm (Module.finrank ℝ E - 2) (by omega) 0 k m (by omega) c (hp (e.symm 0))
  · intro q hq S hS
    exact compactSupport_subsingleton_of_isOpen_of_finrank_lt hdim S hS q hq

theorem capProperty_charted_open
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M]
    (hdim : 2 ≤ Module.finrank ℝ E) (W : Set M) (hW : IsOpen W) :
    CapProperty (TopCat.of M) (Module.finrank ℝ E) W := by
  obtain ⟨B, hB, hinter, hchart⟩ := ChartedSpace.exists_isTopologicalBasis_homeomorph_open E M
  apply capProperty_of_basis (Module.finrank ℝ E) B hB
    (fun U hU V hV => Or.inl (hinter U hU V hV)) ?_ ?_ W hW
  · intro U hU k m hkm c hp
    obtain ⟨S, hS, ⟨e⟩⟩ := hchart U hU
    exact compactSupportCap_bijective_transfer e.symm k m
      (capProperty_euclidean_open hdim S hS k m hkm) c hp
  · intro q hq S hS
    exact compactSupport_subsingleton_of_isOpen_of_chartedSpace (E := E) hdim S hS q hq

end RauzyN4.R148QZCapBasis
