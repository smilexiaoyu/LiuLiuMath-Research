import RauzyN4.R148BothStageBodyRaster
import RauzyN4.R148FourOverlapBits
import RauzyN4.R148EdgeLabelRegistration

/-! All points of any central macro body incident to at least two, three,
or four distinct active bodies. This is an exhaustion for arbitrary real
points; the input point is not required to lie on any registered stratum. -/
noncomputable section
open Set
namespace RauzyN4.R148FrameContactExhaustion
open R148CubicalCellSemantics R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148WholeMacroFaces R148CompleteMacroContexts R148ActualWholeMacroEdges R148EdgeContactAtoms
open R148RegisteredEdgeEndpoints R148EdgeLabelRegistration R148BothStageBodyRaster R148FourOverlapBits
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 48000
set_option maxHeartbeats 10000000

def faceUses : Context → List FaceId := ![[16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31],[9,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30],[9,12,16,17,18,19,20,21,22,23,24,26,27,28,29,30],[5,6,9,12,16,17,18,19,20,21,22,23,26,27,28,29,30],[5,6,9,12,14,16,17,18,19,20,22,23,26,27,29,30],[5,6,9,12,14,16,17,18,19,20,22,23,26,27,29,30],[5,6,9,12,14,16,17,18,19,20,22,23,26,27,29,30],[5,6,9,11,12,14,16,17,18,19,22,23,26,27,29,30],[0,1,2,5,6,9,11,12,14,16,17,18,22,23,26,27,29,30],[0,1,2,5,6,9,11,12,14,15,16,17,22,26,27,29],[0,1,2,5,6,8,9,11,12,14,15,16,17,22,26,27],[0,1,2,5,6,8,9,11,12,14,15,16,17,22,26,27],[0,1,2,5,6,8,9,11,12,14,15,16,17,22,26,27],[0,1,2,3,4,5,6,8,9,11,12,14,15,16,17,26,27],[0,1,2,3,4,5,6,8,9,11,12,13,14,15,16,26],[0,1,2,3,4,5,6,7,8,9,11,12,13,14,15,16],[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15],[43,44,45,46,47,48,49,50,51,52,53,54,55],[36,37,43,44,45,46,47,48,50,51,53,54,55],[36,37,43,44,45,46,47,48,50,51,53,54,55],[36,37,40,43,44,45,46,47,48,50,51,53,55],[32,33,34,36,37,40,43,44,45,47,48,50,53,55],[32,33,34,36,37,40,41,42,43,44,47,50,53],[32,33,34,35,36,37,40,41,42,43,44,50,53],[32,33,34,35,36,37,40,41,42,43,44,50,53],[32,33,34,35,36,37,38,39,40,41,42,43,50],[61,62,63,64,65,66,67,68,69],[56,57,58,61,62,63,65,66,67,69],[56,57,58,61,62,63,65,66,67,69],[56,57,58,61,62,63,65,66,67,69],[56,57,58,59,60,61,62,65,67],[70,71,72,73,74,75]]
def sideMask (l : Bool) (p : Slot) : ℕ := mask l p.1 p.2

def faceBits (l : Bool) (f : FaceId) : ℕ := sideMask l (18,(faceState f).1) &&& sideMask l (side f)

def edgeBits (l : Bool) (u : EdgeOccurrence) : ℕ :=
  faceBits l (first (row u).kind) &&& faceBits l (second (row u).kind)

def points (l : Bool) (c : Context) : List Z4 := (vertexUses c).map (fun v=>atStage l v+atStage l v)

def live (l : Bool) (c : Context) (x : R4) : List Slot :=
  (activeSlots c).filter fun p=>hit l p (atom x)

private def census (l : Bool) (c : Context) := tally ((activeSlots c).map (sideMask l))
private def scopeMask (l : Bool) (c : Context) := sideMask l (18,sourceColour c)
private def Verified (l : Bool) (c : Context) : Prop :=
  (scopeMask l c &&& (census l c).two)=R148CubicalLabelClosure.unionBits ((faceUses c).map (faceBits l)) ∧
  (scopeMask l c &&& (census l c).three)=R148CubicalLabelClosure.unionBits ((edgeUses c).map (edgeBits l)) ∧
  (scopeMask l c &&& (census l c).four)=bits (points l c) ∧
  (points l c).all (fun d=>decide (wideBox d))=true
private instance (l : Bool) (c : Context) : Decidable (Verified l c) := by unfold Verified; infer_instance
private def oldCensusBlock (b : ℕ) : Bool := ((List.finRange 32).drop (8*b) |>.take 8).all fun t => decide (Verified false t)
private theorem oldCensus_0 : oldCensusBlock 0=true := by decide
private theorem oldCensus_1 : oldCensusBlock 1=true := by decide
private theorem oldCensus_2 : oldCensusBlock 2=true := by decide
private theorem oldCensus_3 : oldCensusBlock 3=true := by decide
private theorem oldCensusBlocks (b : Fin 4) : oldCensusBlock b.val=true := by
  fin_cases b
  · exact oldCensus_0
  · exact oldCensus_1
  · exact oldCensus_2
  · exact oldCensus_3
private theorem oldCensusCover (t : Fin 32) : t∈(((List.finRange 32).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem oldCensus_ok (t : Fin 32) : Verified false t :=
  of_decide_eq_true (List.all_eq_true.mp (oldCensusBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (oldCensusCover t))

private def newCensusBlock (b : ℕ) : Bool := ((List.finRange 32).drop (8*b) |>.take 8).all fun t => decide (Verified true t)
private theorem newCensus_0 : newCensusBlock 0=true := by decide
private theorem newCensus_1 : newCensusBlock 1=true := by decide
private theorem newCensus_2 : newCensusBlock 2=true := by decide
private theorem newCensus_3 : newCensusBlock 3=true := by decide
private theorem newCensusBlocks (b : Fin 4) : newCensusBlock b.val=true := by
  fin_cases b
  · exact newCensus_0
  · exact newCensus_1
  · exact newCensus_2
  · exact newCensus_3
private theorem newCensusCover (t : Fin 32) : t∈(((List.finRange 32).drop (8*(t.val/8))).take 8) := by
  revert t; decide
theorem newCensus_ok (t : Fin 32) : Verified true t :=
  of_decide_eq_true (List.all_eq_true.mp (newCensusBlocks ⟨t.val/8,by have h:=t.isLt; omega⟩) t (newCensusCover t))

private theorem checked (l : Bool) (c : Context) : Verified l c := by cases l; exact oldCensus_ok c; exact newCensus_ok c
private theorem both (a b : Bool) : (a&&b)=true ↔ a=true ∧ b=true := by cases a <;> cases b <;> decide

private theorem same_count (l : Bool) (c : Context) (x : R4) (hg : wideBox (atom x)) :
    count ((activeSlots c).map (sideMask l)) (index (atom x))=(live l c x).length := by
  have h (p : Slot) : (sideMask l p).testBit (index (atom x))=hit l p (atom x) := by
    have eqn := (mask_at l p x hg).trans (body_iff_hit l p x)
    cases a : (sideMask l p).testBit (index (atom x)) <;> cases b : hit l p (atom x) <;>
      simp_all [sideMask]
  unfold live count
  induction activeSlots c with
  | nil => rfl
  | cons p L ih =>
    simp only [List.map_cons,List.filter_cons,h]
    cases he : hit l p (atom x) <;> simp [he,ih]

private theorem root_bit (l : Bool) (c : Context) {x : R4} (hx : x∈macroCarrier (0,sourceColour c) (stage l)) :
    (scopeMask l c).testBit (index (atom x))=true := by
  apply (mask_at l (18,sourceColour c) x (central_box hx)).mpr
  rwa [central_slot]

private theorem face_spec (l : Bool) (f : FaceId) (x : R4) (hg : wideBox (atom x)) :
    (faceBits l f).testBit (index (atom x))=true ↔ x∈pair l f := by
  rw [faceBits,Nat.testBit_land,both]
  change ((mask l 18 (faceState f).1).testBit _=true ∧ (mask l (side f).1 (side f).2).testBit _=true) ↔ _
  rw [mask_at l (18,(faceState f).1) x hg,mask_at l (side f) x hg,central_slot]
  cases l <;> rfl

private theorem edge_spec (l : Bool) (u : EdgeOccurrence) (x : R4) (hg : wideBox (atom x)) :
    (edgeBits l u).testBit (index (atom x))=true ↔ x∈carrier l u := by
  rw [edgeBits,Nat.testBit_land,both,face_spec l _ x hg,face_spec l _ x hg]
  rfl

theorem at_least_two_iff_registered_faces (l : Bool) (c : Context) {x : R4}
    (hx : x∈macroCarrier (0,sourceColour c) (stage l)) : 2≤(live l c x).length ↔
      ∃f∈faceUses c,x∈pair l f := by
  have hg:=central_box hx
  have h:= (sufficient ((activeSlots c).map (sideMask l)) (index (atom x))).2.1
  rw [same_count l c x hg] at h
  have hh : (scopeMask l c &&& (census l c).two).testBit (index (atom x))=true ↔ 2≤(live l c x).length := by
    rw [Nat.testBit_land,both]
    exact ⟨fun v=>h.mp v.2,fun v=>⟨root_bit l c hx,h.mpr v⟩⟩
  rw [(checked l c).1,R148CubicalLabelClosure.unionBits_spec] at hh
  rw [←hh]
  constructor
  · rintro ⟨m,hm,hb⟩
    obtain ⟨f,hf,rfl⟩:=List.mem_map.mp hm
    exact ⟨f,hf,(face_spec _ _ _ hg).mp hb⟩
  · rintro ⟨f,hf,hb⟩
    exact ⟨_,List.mem_map.mpr ⟨f,hf,rfl⟩,(face_spec _ _ _ hg).mpr hb⟩

theorem at_least_three_iff_registered_edges (l : Bool) (c : Context) {x : R4}
    (hx : x∈macroCarrier (0,sourceColour c) (stage l)) : 3≤(live l c x).length ↔
      ∃u∈edgeUses c,x∈carrier l u := by
  have hg:=central_box hx
  have h:= (sufficient ((activeSlots c).map (sideMask l)) (index (atom x))).2.2.1
  rw [same_count l c x hg] at h
  have hh : (scopeMask l c &&& (census l c).three).testBit (index (atom x))=true ↔ 3≤(live l c x).length := by
    rw [Nat.testBit_land,both]
    exact ⟨fun v=>h.mp v.2,fun v=>⟨root_bit l c hx,h.mpr v⟩⟩
  rw [(checked l c).2.1,R148CubicalLabelClosure.unionBits_spec] at hh
  rw [←hh]
  constructor
  · rintro ⟨m,hm,hb⟩
    obtain ⟨u,hu,rfl⟩:=List.mem_map.mp hm
    exact ⟨u,hu,(edge_spec _ _ _ hg).mp hb⟩
  · rintro ⟨u,hu,hb⟩
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,(edge_spec _ _ _ hg).mpr hb⟩

theorem at_least_four_iff_registered_vertices (l : Bool) (c : Context) {x : R4}
    (hx : x∈macroCarrier (0,sourceColour c) (stage l)) : 4≤(live l c x).length ↔
      ∃v∈vertexUses c,x=latticeVec (atStage l v) := by
  have hg:=central_box hx
  have h:= (sufficient ((activeSlots c).map (sideMask l)) (index (atom x))).2.2.2
  rw [same_count l c x hg] at h
  have hh : (scopeMask l c &&& (census l c).four).testBit (index (atom x))=true ↔ 4≤(live l c x).length := by
    rw [Nat.testBit_land,both]
    exact ⟨fun v=>h.mp v.2,fun v=>⟨root_bit l c hx,h.mpr v⟩⟩
  rw [(checked l c).2.2.1,bits_spec _ (fun d hd=>of_decide_eq_true (List.all_eq_true.mp (checked l c).2.2.2 d hd)) _ hg] at hh
  rw [←hh]
  constructor
  · intro hz
    obtain ⟨v,hv,e⟩:=List.mem_map.mp hz
    exact ⟨v,hv,R148EdgeCellGeometry.lattice_of_atom e.symm⟩
  · rintro ⟨v,hv,rfl⟩
    exact List.mem_map.mpr ⟨v,hv,(R148EdgeCellGeometry.atom_lattice _).symm⟩

/-- Four arbitrary distinct local colours and lattice offsets, all actually
valid in the chosen height interval and containing the real point. -/
theorem any_four_actual_slots (l : Bool) (c : Context) (r : Fin 4→Slot) (hi : Function.Injective r)
    {x : R4} (hx : x∈macroCarrier (0,sourceColour c) (stage l))
    (hm : ∀j, mark c (r j).1 (r j).2=true) (hb : ∀j,x∈body l (r j)) :
    ∃v∈vertexUses c,x=latticeVec (atStage l v) := by
  classical
  apply (at_least_four_iff_registered_vertices l c hx).mp
  have sub : (Finset.univ.image r)⊆(live l c x).toFinset := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hp
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(active_ok c _).mpr (hm j),(body_iff_hit l _ x).mp (hb j)⟩)
  have hc : (Finset.univ.image r).card=4 := by rw [Finset.card_image_of_injective _ hi]; decide
  rw [←hc]
  exact (Finset.card_le_card sub).trans (List.toFinset_card_le _)

end RauzyN4.R148FrameContactExhaustion
