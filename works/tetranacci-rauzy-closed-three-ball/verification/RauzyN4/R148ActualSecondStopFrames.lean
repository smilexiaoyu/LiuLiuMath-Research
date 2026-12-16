import RauzyN4.R148ActualFirstStops

/-! Re-root at an actual first stop. The second connected frame is a
union of genuine complete neighbouring-cell contacts, all at its own
depth. All first stops can be synchronized at one calendar depth. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualSecondStopFrames

open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier R148GlobalFacetParents
open R148LiteralMacroVertexOracle R148ActualMarkedStopping R148ActualRegisteredBodyTrace
open R148ActualStoppedHierarchy R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport
open R148AdaptiveFrozenSequence R148PhysicalAmbientModelCells R148LiteralPhysicalStageTerminal
open R148ColourThreeSourceChart R148SteppedSurfaceProjection BingPhysicalColouredTileTransport
open R148AdaptiveFiniteGeometry R148ReachableRootMarkings R148MarkedNeighbourParents

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem later_stop (p : RootAddr) (vp : ValidFacet p.1 p.2) (m n : ℕ) (t : RootAddr)
    (ht : t ∈ tiles p (m+8+n)) : ∃ v : ↥(cut p m), t ∈ tiles v.val.2 (8-v.val.1+n) := by
  obtain ⟨q,hq,htq⟩ := (tiles_split p t (m+8) n).mp ht
  obtain ⟨v,⟨hv,hqv⟩,_⟩ := unique_stop p vp m q hq
  exact ⟨⟨v,hv⟩,(tiles_split v.2 t (8-v.1) n).mpr ⟨q,hqv,htq⟩⟩

/-- Extrinsic whole-pair faces in the physical parameter plane, with
the actual outside address and the numerical bound 27. -/
theorem frame_at {g : Ambient} (hg : Advances g) (k n : ℕ) (p t : RootAddr)
    (vp : ValidFacet p.1 p.2) (s : StateId) (reg : Describes p n t s) :
    ∃ F : Finset RootAddr, F.card ≤ 27 ∧
      (∀ q ∈ F, q ∉ tiles p n ∧ ValidFacet q.1 q.2 ∧
        (cellAt g (k+n) t ∩ cellAt g (k+n) q).Nonempty) ∧
      cellAt g (k+n) t ∩ frontier (cellAt g k p) =
        ⋃ q ∈ F, cellAt g (k+n) t ∩ cellAt g (k+n) q := by
  classical
  let T := (contacts s).image (wPlacement t.1)
  let F := T.filter (fun q => (cellAt g (k+n) t ∩ cellAt g (k+n) q).Nonempty)
  have size : F.card ≤ 27 := (Finset.card_filter_le _ _).trans
    (Finset.card_image_le.trans (contacts_count s))
  have old := actual_finite_frame p t n s vp reg
  have raw : cellAt g (k+n) t ∩ frontier (cellAt g k p) =
      ⋃ v : {v : Neighbour // v ∈ contacts s},
        cellAt g (k+n) t ∩ cellAt g (k+n) (wPlacement t.1 v.val) := by
    rw [trace_in_one_chart hg k n p t vp,old,Set.preimage_iUnion]
    rfl
  refine ⟨F,size,?_,?_⟩
  · intro q hq
    obtain ⟨included,hit⟩ := Finset.mem_filter.mp hq
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp included
    obtain ⟨active,_,flag⟩ := Finset.mem_filter.mp hv
    have on := (Finset.mem_filter.mp active).2
    obtain ⟨x,hx⟩ := hit
    exact ⟨(reg.outside v on).mp flag,((mem_body_iff _ _ _).mp hx.2).1,⟨x,hx⟩⟩
  · rw [raw]
    ext x
    constructor
    · intro hx
      obtain ⟨v,hv⟩ := mem_iUnion.mp hx
      exact mem_iUnion₂.mpr ⟨wPlacement t.1 v.val,Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨v.val,v.property,rfl⟩,⟨x,hv⟩⟩,hv⟩
    · intro hx
      obtain ⟨q,hq,xc⟩ := mem_iUnion₂.mp hx
      obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
      exact mem_iUnion.mpr ⟨⟨v,hv⟩,xc⟩

/-- The single planar incidence interface names an ordinary same-level
pair by addresses. It has neither distance bounds nor topological
connectedness hypotheses and does not supply a homeomorphism. -/
def ReadsWallPairs (g : Ambient) (d : ℕ) (p : R148AdaptivePlanarRead.Reference) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, d+8 ≤ M ∧ ∀ (v : ↥(cut colourThree.val d)) (n : ℕ),
    M ≤ d+v.val.1+n → ∀ t ∈ tiles v.val.2 n, ∀ q : RootAddr, q ∉ tiles v.val.2 n →
    ValidFacet q.1 q.2 → (cellAt g (d+v.val.1+n) t ∩ cellAt g (d+v.val.1+n) q).Nonempty →
    ∃ j ≥ N, ∃ f : p.A.face j, cellAt g (d+v.val.1+n) t ∩ cellAt g (d+v.val.1+n) q ⊆
      p.placement '' p.A.closedFace j f

end RauzyN4.R148ActualSecondStopFrames
