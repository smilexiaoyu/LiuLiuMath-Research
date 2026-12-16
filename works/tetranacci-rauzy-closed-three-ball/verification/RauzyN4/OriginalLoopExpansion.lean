import RauzyN4.OriginalAllLoopData
import RauzyN4.UnionGraphCertificate
import RauzyN4.CofaceCover
import RauzyN4.ContinuousLoopSubdivision

/-! Exact child-carrier coordinates and positive open covers for arbitrary
original loops. The selected member at a point is a function of the point,
so cyclic endpoints use the same member, root, and spoke. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
open Cofaces Cofaces.Faces
set_option maxHeartbeats 5000000

structure Expanded (i : CoId) where
  certificate : UnionGraphs.Certificate
  binding : certificate.raw.members=(Cofaces.Table.row i).expanded

namespace Expanded
variable {i : CoId} (E : Expanded i)
abbrev Y := E.certificate.Carrier
abbrev Member := {c : Cell // c ∈ E.certificate.raw.members}

theorem expansion : K i=H '' carrier E.certificate.raw.members := by
  rw [E.binding]
  exact (Cofaces.Table.row i).original_complete_expansion

theorem up_mem (y : R4) (hy : y ∈ carrier E.certificate.raw.members) : H y ∈ K i := by
  rw [E.expansion]
  exact ⟨y,hy,rfl⟩

theorem down_mem (x : R4) (hx : x ∈ K i) : G x ∈ carrier E.certificate.raw.members := by
  rw [E.expansion] at hx
  obtain ⟨y,hy,hxy⟩ := hx
  have hg : G x=y := by rw [← hxy,G_H,P_eq_self (carrier_plane _ hy)]
  rwa [hg]

def up : C(E.Y,K i) where
  toFun x := ⟨H x.val,E.up_mem x.val x.property⟩
  continuous_toFun := (continuous_H.comp continuous_subtype_val).subtype_mk _

def down : C(K i,E.Y) where
  toFun x := ⟨G x.val,E.down_mem x.val x.property⟩
  continuous_toFun := (continuous_G.comp continuous_subtype_val).subtype_mk _

theorem up_down (x : K i) : E.up (E.down x)=x := by
  apply Subtype.ext
  exact (H_G x).trans (P_eq_self (carrier_plane _ x.property))

def toOriginal : C(E.Y,R4) := (⟨Subtype.val,continuous_subtype_val⟩ : C(K i,R4)).comp E.up

theorem toOriginal_mem (x : E.Y) : E.toOriginal x ∈ K i := (E.up x).property

def piece (c : E.Member) : Set E.Y := Subtype.val ⁻¹' placed c.val

theorem piece_closed (c : E.Member) : IsClosed (E.piece c) :=
  (placed_compact c.val).isClosed.preimage continuous_subtype_val

theorem piece_cover (x : E.Y) : ∃ c : E.Member,x ∈ E.piece c := by
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp x.property
  exact ⟨⟨c,hc⟩,hx⟩

abbrev Label := Coface.Label E.piece

def openLabel (B : E.Label) : Set E.Y := Coface.openSet E.piece B.val

theorem openLabel_isOpen (B : E.Label) : IsOpen (E.openLabel B) := Coface.openSet_isOpen E.piece E.piece_closed B.val

theorem openLabel_cover (x : E.Y) : ∃ B : E.Label,x ∈ E.openLabel B := Coface.labels_cover E.piece E.piece_cover x

def cells (B : E.Label) : Cells := B.val.toList.map Subtype.val

theorem cells_mem (B : E.Label) (c : Cell) : c ∈ E.cells B ↔ ∃ d : E.Member,d ∈ B.val ∧ d.val=c := by
  simp only [cells,List.mem_map,Finset.mem_toList]

theorem cells_subset (B : E.Label) : ∀ c ∈ E.cells B,c ∈ E.certificate.raw.members := by
  intro c hc
  obtain ⟨d,hd,rfl⟩ := (E.cells_mem B c).mp hc
  exact d.property

theorem cells_nonempty (B : E.Label) : E.cells B ≠ [] := by
  obtain ⟨c,hc⟩ := B.property.1
  have hm : c.val ∈ E.cells B := (E.cells_mem B c.val).mpr ⟨c,hc,rfl⟩
  intro hz
  rw [hz] at hm
  exact List.not_mem_nil hm

theorem cells_positive (B : E.Label) : (joint (E.cells B)).Nonempty := by
  obtain ⟨x,hx⟩ := B.property.2
  refine ⟨x.val,carrier_plane _ x.property,?_⟩
  intro c hc
  obtain ⟨d,hd,rfl⟩ := (E.cells_mem B c).mp hc
  exact hx d hd

theorem cells_recognized (B : E.Label) : Faces.Recognized (E.cells B) :=
  Faces.Finite.complete_original_child_faces i (E.cells B) (E.cells_nonempty B)
    (fun c hc => by rw [← E.binding]; exact E.cells_subset B c hc) (E.cells_positive B)

def normRow (B : E.Label) : CoId := Classical.choose (E.cells_recognized B)
def normShift (B : E.Label) : Z4 := Classical.choose (Classical.choose_spec (E.cells_recognized B))

theorem normBinding (B : E.Label) :
    sameCells (E.cells B) (shiftCells (E.normShift B) (Cofaces.Table.row (E.normRow B)).members) :=
  Classical.choose_spec (Classical.choose_spec (E.cells_recognized B))

theorem normCarrier (B : E.Label) :
    carrier (E.cells B)=vectorTranslate (proj (E.normShift B)) '' K (E.normRow B) := by
  rw [carrier_same (E.normBinding B),carrier_shift]

theorem normChild_subset (B : E.Label) :
    branchAffine (integerM (E.normShift B)) '' K (E.normRow B) ⊆ K i :=
  normalized_child_subset i (E.normRow B) (E.normShift B) (E.cells B)
    (fun c hc => by rw [← E.binding]; exact E.cells_subset B c hc) (E.normBinding B)

def hit (x : E.Y) : E.Member := Classical.choose (E.piece_cover x)
theorem hit_has (x : E.Y) : x.val ∈ placed (E.hit x).val := Classical.choose_spec (E.piece_cover x)

theorem hit_in_label (B : E.Label) {x : E.Y} (hx : x ∈ E.openLabel B) : (E.hit x).val ∈ E.cells B :=
  (E.cells_mem B _).mpr ⟨E.hit x,hx (E.hit x) (E.hit_has x),rfl⟩

theorem openLabel_in_carrier (B : E.Label) {x : E.Y} (hx : x ∈ E.openLabel B) : x.val ∈ carrier (E.cells B) :=
  mem_iUnion₂.mpr ⟨(E.hit x).val,E.hit_in_label B hx,E.hit_has x⟩

end Expanded
end RauzyN4.Coloured.Common.OriginalLC1
