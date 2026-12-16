import RauzyN4.OriginalCoverSlotMasks
import RauzyN4.MaximumNerveClosedCovers
import RauzyN4.OriginalJointExtensors
import RauzyN4.OriginalNerveContractionTable

/-! Native closed covers of the complete original carrier, with exact finite
nerves and genuine absolute extensors for all proper intersections. Slots
past a list's length denote the empty set, not an invented extra child. -/
noncomputable section
open Set Topology
namespace RauzyN4.Coloured.Common.Cofaces.NativeCovers
open Faces SlotMasks
set_option maxHeartbeats 7000000
universe u

def slotSet (L : Cells) (i : Slot) : Set R4 := if h : i.val<L.length then placed L[i.val] else ∅

theorem slot_closed (L : Cells) (i : Slot) : IsClosed (slotSet L i) := by
  unfold slotSet
  split_ifs
  · exact (placed_compact _).isClosed
  · exact isClosed_empty

theorem slot_plane (L : Cells) (i : Slot) : slotSet L i ⊆ stablePlane := by
  unfold slotSet
  split_ifs
  · exact placed_plane _
  · exact empty_subset _

theorem slot_active {L : Cells} {i : Slot} {x : R4} (hx : x∈slotSet L i) : i.val<L.length := by
  by_contra h
  simp only [slotSet,dif_neg h,notMem_empty] at hx

theorem slot_covers (L : Cells) (hL : L.length≤13) : carrier L=⋃ i : Slot,slotSet L i := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨n,hn,he⟩ := List.getElem_of_mem hc
    let i : Slot := ⟨n,hn.trans_le hL⟩
    refine mem_iUnion.mpr ⟨i,?_⟩
    change x∈(if h : n<L.length then placed L[n] else ∅)
    rw [dif_pos hn,he]
    exact hx
  · intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have ha := slot_active hi
    simp only [slotSet,dif_pos ha] at hi
    exact mem_iUnion₂.mpr ⟨L[i.val],List.getElem_mem ha,hi⟩

theorem positions_nonempty {L : Cells} (hL : L.length≤13) {m : ℕ}
    (hm0 : 0 < m) (hm : m < 2^L.length) : (Nerves.positions m).Nonempty := by
  obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt hm0)
  have hil := bit_index_lt hm hi
  exact ⟨⟨i,hil.trans_le hL⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem raw_joint_exact (L : Cells) (hL : L.length≤13) (m : ℕ)
    (hm0 : 0 < m) (hm : m < 2^L.length) :
    ClosedCarrier.joint (slotSet L) (Nerves.positions m)=joint (select L m) := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := positions_nonempty hL hm0 hm
    refine ⟨slot_plane L i (hx i hi),?_⟩
    intro c hc
    obtain ⟨n,hn,he,hbit⟩ := (mem_select_iff L m c).mp hc
    let i : Slot := ⟨n,hn.trans_le hL⟩
    have hi : i∈Nerves.positions m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hbit⟩
    have hh := hx i hi
    change x∈(if h : n<L.length then placed L[n] else ∅) at hh
    rwa [dif_pos hn,he] at hh
  · intro hx i hi
    have hb : m.testBit i.val=true := (Finset.mem_filter.mp hi).2
    have ha := bit_index_lt hm hb
    simp only [slotSet,dif_pos ha]
    exact hx.2 _ ((mem_select_iff L m _).mpr ⟨i.val,ha,rfl,hb⟩)

theorem exact_faces {L : Cells} (D : Nerves.Data L) (s : Finset Slot) :
    s∈D.complex ↔ s.Nonempty ∧ (ClosedCarrier.joint (slotSet L) s).Nonempty := by
  constructor
  · intro hs
    rw [D.complex_binding,List.mem_toFinset] at hs
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hs
    have hv := D.valid m hm
    refine ⟨positions_nonempty D.length_bound hv.1 hv.2,?_⟩
    rw [raw_joint_exact L D.length_bound m hv.1 hv.2]
    rw [D.mask_binding] at hm
    obtain ⟨g,hg,he⟩ := List.mem_map.mp hm
    have hp := D.classifier.positive_nonempty g hg
    rwa [he] at hp
  · rintro ⟨hs,⟨x,hx⟩⟩
    have ha : ∀ i∈s,i.val<L.length := fun i hi => slot_active (hx i hi)
    let m := encodePositions s
    have hm0 : 0 < m := encode_pos hs
    have hm : m < 2^L.length := SlotMasks.encode_bound s L.length ha
    have hpos : (joint (select L m)).Nonempty := by
      rw [← raw_joint_exact L D.length_bound m hm0 hm,positions_encode]
      exact ⟨x,hx⟩
    obtain ⟨g,hg,he,_⟩ := D.classifier.mask_classified hm (Nat.ne_of_gt hm0) hpos
    rw [D.complex_binding,List.mem_toFinset]
    refine List.mem_map.mpr ⟨m,?_,positions_encode s⟩
    rw [D.mask_binding]
    exact List.mem_map.mpr ⟨g,hg,he⟩

def rawCover {L : Cells} (D : Nerves.Data L) : ClosedCarrier.Cover (V := Slot) (carrier L) where
  sets := slotSet L
  closed := slot_closed L
  covers := slot_covers L D.length_bound
  faces := D.complex
  exact_faces := exact_faces D
  collapse := D.collapse

theorem H_joint (U : Slot → Set R4) (hp : ∀ i,U i ⊆ stablePlane)
    (s : Finset Slot) (hs : s.Nonempty) :
    ClosedCarrier.joint (fun i => H '' U i) s=H '' ClosedCarrier.joint U s := by
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi⟩ := hs
    obtain ⟨y,hy,he⟩ := hx i hi
    refine ⟨y,?_,he⟩
    intro j hj
    obtain ⟨z,hz,hze⟩ := hx j hj
    have heq : y=z := H_injective_on_plane (hp i hy) (hp j hz) (he.trans hze.symm)
    rwa [heq]
  · rintro ⟨y,hy,rfl⟩ i hi
    exact ⟨y,hy i hi,rfl⟩

def scaledCover {L : Cells} (D : Nerves.Data L) (K : Set R4) (hK : K=H '' carrier L) :
    ClosedCarrier.Cover (V := Slot) K where
  sets i := H '' slotSet L i
  closed i := by
    unfold slotSet
    split_ifs
    · exact ((placed_compact _).image continuous_H).isClosed
    · simp only [image_empty];exact isClosed_empty
  covers := by rw [hK,slot_covers L D.length_bound,image_iUnion]
  faces := D.complex
  exact_faces s := by
    rw [exact_faces D s]
    constructor
    · rintro ⟨hs,hp⟩
      rw [H_joint (slotSet L) (slot_plane L) s hs,image_nonempty]
      exact ⟨hs,hp⟩
    · rintro ⟨hs,hp⟩
      rw [H_joint (slotSet L) (slot_plane L) s hs,image_nonempty] at hp
      exact ⟨hs,hp⟩
  collapse := D.collapse

/-- Proper intersections are absolute extensors as ORIGINAL sets, not just
contractible model nerves. This statement retains arbitrary normal sources. -/
theorem proper_tietze {L : Cells} (D : Nerves.Data L) (J : ProperJoints.Data L)
    (s : Finset Slot) (hs : 2≤ s.card) (hpos : (ClosedCarrier.joint (slotSet L) s).Nonempty) :
    TietzeExtension.{u,0} (ClosedCarrier.joint (slotSet L) s) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := hpos
  have ha : ∀ i∈s,i.val<L.length := fun i hi => slot_active (hx i hi)
  let m := encodePositions s
  have hm0 : 0 < m := encode_pos hsne
  have hm : m < 2^L.length := SlotMasks.encode_bound s L.length ha
  have he : ClosedCarrier.joint (slotSet L) s=joint (select L m) := by
    rw [← raw_joint_exact L D.length_bound m hm0 hm,positions_encode]
  have hlen : 2≤(select L m).length := by
    rw [← positions_card L D.length_bound m hm,positions_encode]
    exact hs
  rw [he]
  exact ProperJoints.original_joint_tietze J m hm0 hm hlen (he ▸ ⟨x,hx⟩)

theorem scaled_proper_tietze {L : Cells} (D : Nerves.Data L) (J : ProperJoints.Data L)
    (s : Finset Slot) (hs : 2≤ s.card)
    (hpos : (ClosedCarrier.joint (fun i => H '' slotSet L i) s).Nonempty) :
    TietzeExtension.{u,0} (ClosedCarrier.joint (fun i => H '' slotSet L i) s) := by
  have hsne : s.Nonempty := Finset.card_pos.mp (by omega)
  rw [H_joint (slotSet L) (slot_plane L) s hsne,image_nonempty] at hpos
  rw [H_joint (slotSet L) (slot_plane L) s hsne]
  letI := proper_tietze D J s hs hpos
  have hp : ClosedCarrier.joint (slotSet L) s ⊆ stablePlane := by
    obtain ⟨i,hi⟩ := hsne
    exact fun x hx => slot_plane L i (hx i hi)
  have he : H '' ClosedCarrier.joint (slotSet L) s=branchAffine 0 '' ClosedCarrier.joint (slotSet L) s := by
    congr 1
    funext x
    simp only [branchAffine,proj_zero,zero_add]
  rw [he]
  exact ExtensorModels.homeomorph_transfer (ExtensorModels.affineImageHomeomorph _ hp 0).symm

end RauzyN4.Coloured.Common.Cofaces.NativeCovers
