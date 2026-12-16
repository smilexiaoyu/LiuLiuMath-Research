import RauzyN4.R148ActualCanonicalGeometry
import RauzyN4.BingActualInitialPLRealization

/-! The physical stopped surface and its finite list of compulsory old
labels.  A reference placed on this named surface supplies every old-body
membership used by the inside and exterior extensions. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualFiniteSurfaceNames

open R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport R148AdaptiveFiniteGeometry
open R148AdaptivePlanarRead R148AmbientMacroCover R148AmbientMacroStages R148ActualMarkedStopping
open R148ActualStoppedHierarchy R148ActualFirstStops R148ActualStoppedBallLayer R148ActualStoppedRimAmbient
open R148ActualCanonicalGeometry R148ActualGenuineFaceReader R148LiteralFrameRealization
open BingLiteralPLFrameRealization R148ColourThreeSourceChart R148PhysicalAmbientModelCells
open R148LiteralPhysicalStageTerminal BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

abbrev Address := R148LiteralMacroVertexOracle.Address

def stoppedSurface (g : Ambient) (d : ℕ) : Set E3 :=
  ⋃ v : ↥(cut colourThree.val d), frontier (stopCell g 0 d v.val)

def finiteOldAddresses (S : State) : Finset Address :=
  ((body_locallyFinite 3).finite_nonempty_inter_compact (R148AdaptiveFrozenSequence.source_compact.image S.raw.continuous)).toFinset

theorem old_address_named (S : State) (s : ValidAddress) {x : E3} (hx : x ∈ sourceSolid)
    (hs : x ∈ S.cell s) : s.val ∈ finiteOldAddresses S := by
  rw [finiteOldAddresses, Set.Finite.mem_toFinset]
  exact ⟨S.raw x,hs,⟨x,hx,rfl⟩⟩

def footprint (K : Set E3) (position : E3 → E3) (D : Set E3) : Set E3 := K ∩ position ⁻¹' D

/-- A finite target-label family fixed before the grid order or any cut.
The original root and all first stops are in their actual source coordinates. -/
def requiredLabels (g : Ambient) (d : ℕ) (K : Set E3) (position : E3 → E3) : Finset (Set E3) := by
  classical
  exact (cut colourThree.val d).image (fun v => footprint K position (stopCell g 0 d v)) ∪
    (finiteOldAddresses (canonical g d)).image (fun t => footprint K position (cellAt g d t))

private theorem stop_inside {g : Ambient} (hg : Advances g) (d : ℕ) (v : ↥(cut colourThree.val d)) :
    stopCell g 0 d v.val ⊆ sourceSolid := by
  have cover := (first_cell g).symm.trans (stops_cover hg 0 d colourThree.val colourThree.property)
  exact fun x hx => cover.symm.subset (mem_iUnion.mpr ⟨v,hx⟩)

theorem stopped_body {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ)
    (i : Fin (actualStops hg cells d).count) :
    (Subtype.val : Source → E3) '' (actualStops hg cells d).cell i =
      stopCell g 0 d (actualIndex hg cells d i).val := by
  let v := actualIndex hg cells d i
  rw [(actualOccurrences hg cells d i).1]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact hz
  · intro hx
    exact ⟨⟨x,stop_inside hg d v hx⟩,hx,rfl⟩

theorem whole_surface {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ) :
    (Subtype.val : Source → E3) '' lower (actualStops hg cells d) = stoppedSurface g d := by
  let c := actualStops hg cells d
  let a := actualIndex hg cells d
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨i,w,hw,eq⟩ := mem_iUnion.mp hz
    have fr : w.val.val ∈ frontier (stopCell g 0 d (a i).val) := by
      change w ∈ c.wall i at hw
      rwa [(actualOccurrences hg cells d i).2] at hw
    exact mem_iUnion.mpr ⟨a i,eq ▸ fr⟩
  · intro hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp hx
    obtain ⟨i,rfl⟩ := a.surjective v
    let D := stopCell g 0 d (a i).val
    have closed : IsClosed D := cell_closed _ _ _
    have inD : x ∈ D := closed.closure_eq.subset (frontier_subset_closure hv)
    obtain ⟨z,hz,eq⟩ := (stopped_body hg cells d i).symm.subset inD
    subst x
    have wall : (⟨z,hz⟩ : c.cell i) ∈ c.wall i := by
      rw [(actualOccurrences hg cells d i).2]
      exact hv
    exact ⟨z,(mem_lower_iff c i ⟨z,hz⟩).mpr wall,rfl⟩

private def lowerProjection {S : State} (c : Stops S) :
    ↥(lower c) ≃ₜ ↥((Subtype.val : Source → E3) '' lower c) where
  toFun x := ⟨x.val.val,⟨x.val,x.property,rfl⟩⟩
  invFun y := by
    have inB : y.val ∈ sourceSolid := by obtain ⟨z,_,e⟩ := y.property; exact e ▸ z.property
    let z : Source := ⟨y.val,inB⟩
    have low : z ∈ lower c := by
      obtain ⟨w,hw,ew⟩ := y.property
      exact (Subtype.ext ew : w=z) ▸ hw
    exact ⟨z,low⟩
  left_inv x := rfl
  right_inv y := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)

/-- For instance the reference is the physical source patch and the
placement is the identity there.  An ambient placement also permits a
global change of drawing coordinates. Only its values on the patch matter. -/
def patch_of_finite_labels {g : Ambient} (hg : Advances g) (cells : IndividualCells 3) (d : ℕ)
    (p : Reference) (b : E3 ≃ₜ E3) (placed : EqOn p.placement b p.A.carrier)
    (carrier : b '' p.A.carrier = stoppedSurface g d)
    (names : ↑(requiredLabels g d p.A.carrier p.placement) ⊆ p.labels) :
    MarkedPatch (canonical g d) (actualStops hg cells d) p := by
  classical
  let c := actualStops hg cells d
  have image : b '' p.A.carrier = (Subtype.val : Source → E3) '' lower c :=
    carrier.trans (whole_surface hg cells d).symm
  let chart := (b.subtype (in_set b image)).trans (lowerProjection c).symm
  have value (x : p.A.carrier) : (chart x).val.val=p.placement x.val := (placed x.property).symm
  refine ⟨chart,value,?_,?_⟩
  · intro i
    right
    rw [stopped_body hg cells d i]
    apply names
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(actualIndex hg cells d i).val,
      (actualIndex hg cells d i).property,rfl⟩)
  · intro s
    by_cases hit : s.val ∈ finiteOldAddresses (canonical g d)
    · right
      apply names
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s.val,hit,rfl⟩)
    · left
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      let z := chart ⟨x,hx.1⟩
      have inB : p.placement x ∈ sourceSolid := (value ⟨x,hx.1⟩) ▸ z.val.property
      exact hit (old_address_named (canonical g d) s inB hx.2)

/-- A literal, finite planar binding is enough at the actually selected
initial map. The nested stopping trees and both ambient extensions are
constructed by the preceding modules. -/
theorem actual_geometry_family
    (planar : ∀ d : ℕ, ∃ (p : Reference) (b : E3 ≃ₜ E3),
      EqOn p.placement b p.A.carrier ∧ b '' p.A.carrier = stoppedSurface BingActualInitialPLRealization.ambientInitial d ∧
      ↑(requiredLabels BingActualInitialPLRealization.ambientInitial d p.A.carrier p.placement) ⊆ p.labels ∧
      ReadsGenuineWallFaces BingActualInitialPLRealization.ambientInitial d p) :
    ∀ d : ℕ, Nonempty (Geometry BingActualInitialPLRealization.ambientInitial
      (canonical BingActualInitialPLRealization.ambientInitial d)) := by
  intro d
  obtain ⟨p,b,placed,cover,labels,faces⟩ := planar d
  let hg := BingActualInitialPLRealization.ambientInitial_advances
  let cells := BingActualInitialPLRealization.source_cells
  exact ⟨from_named_patch hg BingActualInitialPLRealization.sourceGeometry BingActualInitialPLRealization.targetGeometry
    cells d p (patch_of_finite_labels hg cells d p b placed cover labels) faces⟩

end RauzyN4.R148ActualFiniteSurfaceNames
