import DifferentialGeometry.Topology.OpenCoverInduction
import DifferentialGeometry.Topology.OpenBox
import RauzyN4.R148QZCompactSupportVanishing
import RauzyN4.R148QZCompactSupportHomeomorph
import RauzyN4.R148QZEuclideanCompactSupport
import Mathlib.Topology.Homeomorph.Lemmas

/-! Basis induction for the actual Q/Z compact-support vanishing theorem.

The induction is the vendor open-basis induction, with every coefficient
group replaced by the actual Q/Z compact-support colimit.  Intersections are
handled by the actual Q/Z Mayer--Vietoris theorem from
`R148QZCompactSupportVanishing`; directed unions use the actual
extension-by-zero representative theorem and the explicit homeomorphism
transport of compact-support Q/Z cohomology.
-/

noncomputable section
open Set TopologicalSpace Topology

namespace RauzyN4.R148QZCompactSupportVanishingBasis

open R148QZCompactSupport R148QZCompactSupportHomeomorph
open R148QZCompactSupportVanishing
open R148QZRelativeCohomology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

private theorem compactSupport_subsingleton_sUnion_of_directed
    {X : Type} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (S : Set (Set X)) (hdir : DirectedOn (· ⊆ ·) S)
    (hopen : ∀ U ∈ S, IsOpen U)
    (hvan : ∀ U ∈ S, Subsingleton (CompactCohomology (TopCat.of U) n)) :
    Subsingleton (CompactCohomology (TopCat.of ↥(⋃₀ S)) n) := by
  let W := ⋃₀ S
  let V : S → Set W := fun U => Subtype.val ⁻¹' (U : Set X)
  have hdirV : Directed (· ⊆ ·) V := by
    intro U V
    obtain ⟨T, hT, hUT, hVT⟩ := hdir U U.property V V.property
    exact ⟨⟨T, hT⟩, preimage_mono hUT, preimage_mono hVT⟩
  have hcoverV : ⋃ i, V i = Set.univ := by
    apply eq_univ_of_forall
    intro x
    obtain ⟨U, hU, hx⟩ := mem_sUnion.mp x.property
    exact mem_iUnion.mpr ⟨⟨U, hU⟩, hx⟩
  apply compactSupport_subsingleton_of_directed_open_cover n V
    (fun U => (hopen U.1 U.2).preimage continuous_subtype_val) hdirV hcoverV
  intro U
  let e : V U ≃ₜ (U : Set X) :=
    (Topology.IsEmbedding.subtypeVal :
      Topology.IsEmbedding (Subtype.val : W → X)).homeomorphOfSubsetRange
      (by
        intro x hx
        exact ⟨⟨x, mem_sUnion.mpr ⟨U, U.property, hx⟩⟩, rfl⟩)
  let _ := hvan U U.property
  exact (compactSupportEquiv e n).injective.subsingleton

theorem compactSupport_subsingleton_of_isOpen_of_basis
    {X : Type} [TopologicalSpace X] [T2Space X]
    {B : Set (Set X)} (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B ∨ U ∩ V = ∅)
    (d : ℕ) (hseed : ∀ U ∈ B, ∀ n, d < n →
      Subsingleton (CompactCohomology (TopCat.of U) n))
    {W : Set X} (hW : IsOpen W) (n : ℕ) (hn : d < n) :
    Subsingleton (CompactCohomology (TopCat.of W) n) := by
  let P : Set X → Prop := fun U => ∀ n, d < n →
    Subsingleton (CompactCohomology (TopCat.of U) n)
  have hP : P W := hB.isOpen_induction_of_union_of_directed_sUnion
      (P := P) hinter
      (fun n _ => compactSupport_subsingleton_of_isEmpty n)
      hseed
      (fun U V hU hV hPU hPV hPuv n hn => by
        let _ := hPU n hn
        let _ := hPV n hn
        let _ := hPuv (n + 1) (hn.trans (Nat.lt_succ_self n))
        exact compactSupport_subsingleton_union n U V hU hV)
      (fun S hSne hdir hS n hn =>
        compactSupport_subsingleton_sUnion_of_directed n S hdir
          (fun U hU => (hS U hU).1)
          (fun U hU => (hS U hU).2 n hn)) hW
  exact hP n hn

theorem compactSupport_subsingleton_of_isOpen_of_finrank_lt
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    (hdim : 2 ≤ Module.finrank ℝ E)
    (S : Set E) (hS : IsOpen S) (n : ℕ)
    (hn : Module.finrank ℝ E < n) :
    Subsingleton (CompactCohomology (TopCat.of S) n) := by
  obtain ⟨B, hB, hinter, hhomeo⟩ :=
    DifferentialGeometry.Topology.exists_isTopologicalBasis_inter_homeomorph_of_finiteDimensional
      (E := E)
  apply compactSupport_subsingleton_of_isOpen_of_basis hB
    (fun U hU V hV => Or.inl (hinter U hU V hV))
    (Module.finrank ℝ E) ?_ hS n hn
  intro U hU k hk
  rcases U.eq_empty_or_nonempty with rfl | hUne
  · exact compactSupport_subsingleton_of_isEmpty k
  · obtain ⟨e⟩ := hhomeo U hU hUne
    let p : E := 0
    have hdim' : Module.finrank ℝ E = (Module.finrank ℝ E - 2) + 2 := by
      omega
    have hk' : k ≠ (Module.finrank ℝ E - 2) + 2 := by
      omega
    have hlocal := R148QZLocalCapAllDegrees.qzNormedLocalCohomology_isZero
      E (Module.finrank ℝ E - 2) k hdim' hk' p
    let _ : Subsingleton
        (qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k) :=
      ModuleCat.subsingleton_of_isZero hlocal
    let _ : Subsingleton (CompactCohomology (TopCat.of E) k) :=
      (R148QZEuclideanCompactSupport.pointSupportEquiv E k p).symm.injective.subsingleton
    exact (compactSupportEquiv e k).injective.subsingleton

private theorem compactSupport_subsingleton_of_chart_basis
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M]
    (hdim : 2 ≤ Module.finrank ℝ E)
    {B : Set (Set M)} (hB : IsTopologicalBasis B)
    (hinter : ∀ U ∈ B, ∀ V ∈ B, U ∩ V ∈ B)
    (hchart : ∀ U ∈ B, ∃ S : Set E, IsOpen S ∧ Nonempty (U ≃ₜ S))
    (W : Set M) (hW : IsOpen W) (n : ℕ)
    (hn : Module.finrank ℝ E < n) :
    Subsingleton (CompactCohomology (TopCat.of W) n) := by
  apply compactSupport_subsingleton_of_isOpen_of_basis hB
    (fun U hU V hV => Or.inl (hinter U hU V hV))
    (Module.finrank ℝ E) ?_ hW n hn
  intro U hU k hk
  obtain ⟨S, hS, ⟨e⟩⟩ := hchart U hU
  let _ := compactSupport_subsingleton_of_isOpen_of_finrank_lt
    (E := E) hdim S hS k hk
  exact (compactSupportEquiv e k).injective.subsingleton

theorem compactSupport_subsingleton_of_isOpen_of_chartedSpace
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] (hdim : 2 ≤ Module.finrank ℝ E)
    (W : Set M) (hW : IsOpen W) (n : ℕ)
    (hn : Module.finrank ℝ E < n) :
    Subsingleton (CompactCohomology (TopCat.of W) n) := by
  obtain ⟨B, hB, hinter, hchart⟩ :=
    ChartedSpace.exists_isTopologicalBasis_homeomorph_open E M
  exact compactSupport_subsingleton_of_chart_basis hdim hB hinter hchart W hW n hn

theorem compactSupport_subsingleton_of_chartedSpace
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace M] [T2Space M]
    [ChartedSpace E M] (hdim : 2 ≤ Module.finrank ℝ E) (n : ℕ)
    (hn : Module.finrank ℝ E < n) :
    Subsingleton (CompactCohomology (TopCat.of M) n) := by
  let _ := compactSupport_subsingleton_of_isOpen_of_chartedSpace
    (E := E) hdim (Set.univ : Set M) isOpen_univ n hn
  exact (compactSupportEquiv (Homeomorph.Set.univ M).symm n).injective.subsingleton

end RauzyN4.R148QZCompactSupportVanishingBasis
