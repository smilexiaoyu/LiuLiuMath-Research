import RauzyN4.R148QZCompactSupportMayerVietoris
import RauzyN4.R148QZCompactSupportDirected

/-! Actual Q/Z compact-support vanishing infrastructure.

This file is deliberately coefficient-specific: every group below is the
project's `CompactCohomology` built from the actual relative singular
cochains with coefficients in `Q/Z`.  The two input mechanisms are the
actual compact-support Mayer--Vietoris exactness and the actual compact
support representative theorem on a directed open cover.
-/

noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148QZCompactSupportVanishing

open R148QZRelativeCohomology R148QZCompactSupport
open R148QZCompactSupportOpen R148QZCompactSupportDirected
open R148QZCompactSupportOpenNaturality
open R148QZCompactSupportMayerVietoris

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/- The literal full-support pair is zero in the existing actual integer
coefficient relative chain model.  This is used only to establish the empty
space seed for the Q/Z compact-support colimit. -/
theorem actualRelativeHomology_univ_subsingleton
    (X : TopCat.{0}) (n : ℕ) :
    Subsingleton (IntegerHomology.relativeHomology X (Set.univ : Set X) n) := by
  let _ : IsIso (IntegerHomology.inclusion X (Set.univ : Set X)) :=
    inferInstanceAs (IsIso (TopCat.isoOfHomeo
      (X := TopCat.of (Set.univ : Set X)) (Y := X)
      (Homeomorph.Set.univ X)).hom)
  let _ : IsIso (IntegerHomology.chains.map
      (IntegerHomology.inclusion X (Set.univ : Set X))) := inferInstance
  exact ModuleCat.subsingleton_of_isZero
    ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).map_isZero
      (isZero_cokernel_of_epi
        (IntegerHomology.chains.map
          (IntegerHomology.inclusion X (Set.univ : Set X)))))

/-! Empty compact-support cohomology, proved through the actual relative
Q/Z UCT and the literal actual relative pair `(X, univ)`. -/
theorem compactSupport_subsingleton_of_isEmpty
    {X : Type} [TopologicalSpace X] [T2Space X] [IsEmpty X] (n : ℕ) :
    Subsingleton (CompactCohomology (TopCat.of X) n) := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro z
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of X) n z
  have hK : (K : Set X) = ∅ := by
    ext x
    exact isEmptyElim x
  have hrel : IsZero (qzRelativeCohomology (TopCat.of X) (K : Set X)ᶜ n) := by
    apply (qzRelativeCohomology_isZero_iff (TopCat.of X) (K : Set X)ᶜ n).mpr
    letI : Subsingleton
        (IntegerHomology.relativeHomology (TopCat.of X) (Set.univ : Set X) n) :=
      actualRelativeHomology_univ_subsingleton (TopCat.of X) n
    simpa [hK] using
      (ModuleCat.isZero_of_subsingleton
        (IntegerHomology.relativeHomology (TopCat.of X) (Set.univ : Set X) n))
  let _ : Subsingleton (qzRelativeCohomology (TopCat.of X) (K : Set X)ᶜ n) :=
    ModuleCat.subsingleton_of_isZero hrel
  rw [Subsingleton.elim a 0, map_zero]

/-! Compactness plus a directed open cover gives an actual stage
representative.  Unlike the ordered-cover API in
`R148QZCompactSupportDirected`, this form takes the same `Directed` family
interface as the topological basis induction theorem. -/
theorem exists_open_representative_of_directed
    {X : Type} [TopologicalSpace X] [T2Space X]
    {ι : Type} [Nonempty ι] (n : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = Set.univ)
    (z : CompactCohomology (TopCat.of X) n) :
    ∃ (i : ι) (a : CompactCohomology (TopCat.of (U i)) n),
      extensionByZero (TopCat.of X) (U i) (hU i) n a = z := by
  obtain ⟨K, b, rfl⟩ := exists_support_representative (TopCat.of X) n z
  obtain ⟨i, hKi⟩ := K.isCompact.elim_directed_cover U hU
    (by rw [hcover]; exact subset_univ _)
    hdir
  let L := supportInSubspace (TopCat.of X) (U i) K hKi
  have hLK : supportInAmbient (TopCat.of X) (U i) L = K :=
    supportInSubspace_ambient (TopCat.of X) (U i) K hKi
  refine ⟨i,
    ofSupport (TopCat.of (U i)) n L
      (ambientRestriction (TopCat.of X) (U i) L K hLK n b), ?_⟩
  exact extensionByZero_of_ambientRestriction
    (TopCat.of X) (U i) (hU i) L K hLK n b

/-! Binary-open-cover vanishing.  The only geometric input is the actual
MV exactness at the union, together with vanishing of the two degree-`n`
pieces and of the degree-`n+1` intersection. -/
theorem compactSupport_subsingleton_union
    {X : Type} [TopologicalSpace X] [T2Space X]
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    [Subsingleton (CompactCohomology (TopCat.of U) n)]
    [Subsingleton (CompactCohomology (TopCat.of V) n)]
    [Subsingleton (CompactCohomology (TopCat.of ↥(U ∩ V)) (n + 1))] :
    Subsingleton (CompactCohomology (TopCat.of ↥(U ∪ V)) n) := by
  apply (subsingleton_iff_forall_eq 0).mpr
  intro α
  obtain ⟨a, b, hab⟩ :=
    (compactSupport_exact_union n U V hU hV α).mp
      (Subsingleton.elim _ _)
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0,
    map_zero, map_zero, add_zero] at hab
  exact hab.symm

/-! Directed-open-cover vanishing for the actual compact-support colimit. -/
theorem compactSupport_subsingleton_of_directed_open_cover
    {X : Type} [TopologicalSpace X] [T2Space X]
    {ι : Type} (n : ℕ) (U : ι → Set X) (hU : ∀ i, IsOpen (U i))
    (hdir : Directed (· ⊆ ·) U) (hcover : ⋃ i, U i = Set.univ)
    (hvan : ∀ i, Subsingleton (CompactCohomology (TopCat.of (U i)) n)) :
    Subsingleton (CompactCohomology (TopCat.of X) n) := by
  cases isEmpty_or_nonempty ι with
  | inl hι =>
    let _ : IsEmpty X := ⟨fun x => by
      have hx : x ∈ ⋃ i, U i := hcover ▸ mem_univ x
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact isEmptyElim i⟩
    exact compactSupport_subsingleton_of_isEmpty n
  | inr hι =>
    let _ : Nonempty ι := hι
    apply (subsingleton_iff_forall_eq 0).mpr
    intro α
    obtain ⟨i, a, ha⟩ :=
      exists_open_representative_of_directed n U hU hdir hcover α
    let _ := hvan i
    rw [← ha, Subsingleton.elim a 0, map_zero]

end RauzyN4.R148QZCompactSupportVanishing
