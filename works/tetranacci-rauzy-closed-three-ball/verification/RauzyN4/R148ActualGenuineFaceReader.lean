import RauzyN4.R148MarkedFaceHosts
import RauzyN4.R148ActualSecondStopFrames

/-! The planar binding supplies only actual closed two-faces indexed by
the face table. The 2828 closed-contact host certificate supplies the
remaining whole edge and point contacts. -/

noncomputable section
open Set

namespace RauzyN4.R148ActualGenuineFaceReader

open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection R148AmbientMacroStages R148AmbientMacroCover
open R148CompleteMacroContexts R148ReachableRootMarkings R148MarkedNeighbourParents R148WholeMacroFaces
open R148ActualMarkedStopping R148ActualRegisteredBodyTrace R148MarkedFaceHosts R148ActualStoppedHierarchy
open R148ActualSecondStopFrames R148AdaptivePlanarRead R148LiteralPhysicalStageTerminal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- Only the 76 genuine closed face prototypes occur. The two absolute
addresses lie on opposite sides of the particular first-stop wall. -/
def ReadsGenuineWallFaces (g : Ambient) (d : ℕ) (p : Reference) : Prop :=
  ∀ N : ℕ, ∃ M : ℕ, d+8 ≤ M ∧ ∀ (v : ↥(cut colourThree.val d)) (n : ℕ),
    M ≤ d+v.val.1+n → ∀ (a b : RootAddr) (f : FaceId), a ∈ tiles v.val.2 n →
    b ∉ tiles v.val.2 n → a.2 = (faceState f).1 → b.2 = (faceState f).2.2 →
    a.1+RauzyN4.Coloured.Kernel.carryVector (faceState f).2.1=b.1 →
    (cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b).Nonempty →
    ∃ j ≥ N, ∃ w : p.A.face j, cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b ⊆
      p.placement '' p.A.closedFace j w

theorem reads_all_pairs (g : Ambient) (d : ℕ) (p : Reference) (faces : ReadsGenuineWallFaces g d p) :
    ReadsWallPairs g d p := by
  intro N
  obtain ⟨M,delay,reader⟩ := faces N
  refine ⟨M,delay,?_⟩
  intro v n late t ht q hq _ hit
  have first := (mem_cut_iff colourThree.val d v.val.1 v.val.2).mp v.property
  have valid := descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp first.2.2.1)
  obtain ⟨s,reg⟩ := registered_descendant v.val.2 valid n t ht
  let k := d+v.val.1+n
  obtain ⟨y,yt,yq⟩ := hit
  have ec : (t.1,sourceColour (context s)) = t := Prod.ext rfl reg.colour.symm
  have yc : level g k y ∈ body 3 (t.1,sourceColour (context s)) := ec.symm ▸ yt
  obtain ⟨u,on,e⟩ := all_neighbours (context s) t.1 reg.height_mem q yc (show level g k y ∈ body 3 q from yq)
  have marked : flag s u=true := (reg.outside u on).mpr (e.symm ▸ hq)
  obtain ⟨a,b,f,ain,bout,af,bf,eq,sub⟩ := actual_host reg u on marked
  let A := wPlacement t.1 a
  let B := wPlacement t.1 b
  have hold : cellAt g k t ∩ cellAt g k q ⊆ cellAt g k A ∩ cellAt g k B := by
    intro x hx
    exact sub ⟨hx.1,e.symm ▸ hx.2⟩
  obtain ⟨j,hj,w,small⟩ := reader v n late A B f ain bout af bf eq ⟨y,hold ⟨yt,yq⟩⟩
  exact ⟨j,hj,w,hold.trans small⟩

end RauzyN4.R148ActualGenuineFaceReader
