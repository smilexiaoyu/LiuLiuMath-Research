import RauzyN4.R148AdaptiveFrozenSequence
import RauzyN4.BingStoppedCellProtection
/-! The literal ancestor mark detects the complete root boundary. A
homeomorphism of the closed root fixing its boundary extends by identity. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148AdaptiveRootPartition

open R148AmbientMacroCover R148MacroTilingFrontier R148GlobalFacetParents
open R148PhysicalAmbientModelCells R148PhysicalExteriorCells R148AdaptiveBlockCoordinates
open R148LiteralPhysicalStageTerminal R148AdaptiveFrozenSequence
open R148ColourThreeSourceChart BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

def mark (S : State) : Set R148NormalizedMacroRecursion.MacroAddress :=
  {t | ancestor t S.depth = colourThree.val}

theorem grouped (S : State) (root : Root S) : S.raw ⁻¹' group 3 (mark S) = sourceSolid := by
  change S.raw ⁻¹' group 3 {t | ancestor t S.depth = colourThree.val} = _
  rw [← body_group_three,← root,S.raw.injective.preimage_image]

theorem marked_inside (S : State) (root : Root S) {s : ValidAddress} (h : s.val ∈ mark S) :
    S.cell s ⊆ sourceSolid := by
  intro x hx
  exact (grouped S root).subset ⟨s.val,h,hx⟩

theorem marked_cover (S : State) (root : Root S) {x : E3} (hx : x ∈ sourceSolid) :
    ∃ s : ValidAddress, s.val ∈ mark S ∧ x ∈ S.cell s := by
  obtain ⟨t,hm,ht⟩ := (grouped S root).symm.subset hx
  exact ⟨⟨t,((mem_body_iff _ _ _).mp ht).1⟩,hm,ht⟩

theorem boundary_marks (S : State) (root : Root S) :
    frontier sourceSolid = {x | (∃ s : ValidAddress, s.val ∈ mark S ∧ x ∈ S.cell s) ∧
      ∃ t : ValidAddress, t.val ∉ mark S ∧ x ∈ S.cell t} := by
  have fr : frontier sourceSolid = S.raw ⁻¹' frontier (group 3 (mark S)) := by
    rw [S.raw.preimage_frontier,grouped S root]
  rw [fr,frontier_group]
  ext x
  constructor
  · rintro ⟨⟨s,hs,bs⟩,⟨t,ht,bt⟩⟩
    exact ⟨⟨⟨s,((mem_body_iff _ _ _).mp bs).1⟩,hs,bs⟩,
      ⟨⟨t,((mem_body_iff _ _ _).mp bt).1⟩,ht,bt⟩⟩
  · rintro ⟨⟨s,hs,bs⟩,⟨t,ht,bt⟩⟩
    exact ⟨⟨s.val,hs,bs⟩,⟨t.val,ht,bt⟩⟩

theorem outside_contact (S : State) (root : Root S) (s : ValidAddress) (outside : s.val ∉ mark S)
    {x : E3} (hx : x ∈ S.cell s) (hB : x ∈ sourceSolid) : x ∈ frontier sourceSolid :=
  (boundary_marks S root).symm.subset ⟨marked_cover S root hB,⟨s,outside,hx⟩⟩

/-- Compactness, metric smallness and PL regularity do not enter this
extension. It is valid for a closed subset of an arbitrary topological space. -/
theorem extend_by_identity {X : Type*} [TopologicalSpace X] (B : Set X) (cb : IsClosed B)
    (h : B ≃ₜ B) (fixed : EqOn h id (Subtype.val ⁻¹' frontier B)) :
    ∃ G : X ≃ₜ X, (∀ x : B, G x.val = (h x).val) ∧ EqOn G id (interior B)ᶜ := by
  classical
  let C : Bool → Set X | true => B | false => (interior B)ᶜ
  let wall (i : Bool) : Set (C i) := Subtype.val ⁻¹' frontier B
  let u : ∀ i : Bool, C i ≃ₜ C i | true => h | false => Homeomorph.refl _
  have cls : ∀ i, IsClosed (C i) := fun i => by cases i <;> first | exact isOpen_interior.isClosed_compl | exact cb
  have covers : ⋃ i, C i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    by_cases hB : x ∈ B
    · exact ⟨true,hB⟩
    · exact ⟨false,fun ht => hB (interior_subset ht)⟩
  have meet : ∀ i j, i ≠ j → ∀ (x : X) (hi : x ∈ C i), x ∈ C j → (⟨x,hi⟩ : C i) ∈ wall i := by
    intro i j ne x hi hj
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact (mem_frontier_iff_notMem_interior hj).mpr hi
    · exact (mem_frontier_iff_notMem_interior hi).mpr hj
    · exact (ne rfl).elim
  have fix : ∀ i, EqOn (u i) id (wall i) := by
    intro i
    cases i
    · exact fun _ _ => rfl
    · exact fixed
  obtain ⟨G,ev,_,_⟩ :=
    BingClosedCellCompactProtection.exists_homeomorph_glued_on_cells C cls covers wall meet u fix
  exact ⟨G,ev true,fun x hx => ev false ⟨x,hx⟩⟩

end RauzyN4.R148AdaptiveRootPartition
