import RauzyN4.OriginalNativeClosedCovers
import RauzyN4.RecursiveExtensorCarrier
import RauzyN4.OriginalAllLoopData

/-! The simultaneous extension atlas is populated from the ACTUAL 1220
original carriers and their complete certified child lists. Singleton
normalization identifies every nonempty child with one whole affine copy of
a canonical carrier. No new topological or extension assumptions remain. -/
noncomputable section
open Set Topology
namespace RauzyN4.OriginalExtensor
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
universe u
set_option maxHeartbeats 7000000
abbrev CoId := Fin 1220
abbrev Slot := Fin 13

def family : RecursiveExtensor.Family CoId where
  K := OriginalLC1.K
  compact := OriginalLC1.K_compact
  nonempty := OriginalLC1.K_nonempty
  plane := fun i => OriginalLC1.carrier_plane _
  bound := OriginalLC1.atlasBound
  bound_nonneg := OriginalLC1.atlasBound_pos.le
  norm_le := OriginalLC1.atlasBound_le

structure Normalization (L : Cells) (v : Slot) where
  state : CoId
  offset : Z4
  exact : (NativeCovers.slotSet L v).Nonempty →
    NativeCovers.slotSet L v=vectorTranslate (proj offset) '' family.K state

theorem normalization_exists (L : Cells) (C : Classifier L) (v : Slot) : Nonempty (Normalization L v) := by
  by_cases hv : v.val<L.length
  · let c := L[v.val]
    obtain ⟨x,hx⟩ := (placed_pathConnected c).nonempty
    have hj : (joint [c]).Nonempty := by
      refine ⟨x,placed_plane c hx,?_⟩
      intro d hd
      have he : d=c := List.mem_singleton.mp hd
      simpa only [he] using hx
    obtain ⟨j,b,he⟩ := C.subfamily_classified [c] (by simp)
      (by intro d hd;have hh : d=c := List.mem_singleton.mp hd;rw [hh];exact List.getElem_mem hv) hj
    refine ⟨⟨j,b,fun _ => ?_⟩⟩
    simp only [NativeCovers.slotSet,dif_pos hv]
    have hc : carrier [c]=placed c := by ext y;simp [carrier]
    rw [← hc,carrier_same he,OriginalLC1.carrier_shift]
    rfl
  · refine ⟨⟨0,0,?_⟩⟩
    intro h
    simp only [NativeCovers.slotSet,dif_neg hv,Set.not_nonempty_empty] at h

/-- This works for any certified original list, including each root's seed
cover, not just for the canonical one-step expansions. -/
def normalize (L : Cells) (C : Classifier L) (v : Slot) : Normalization L v :=
  Classical.choice (normalization_exists L C v)

def childNormalization (i : CoId) (v : Slot) : Normalization (Cofaces.Table.row i).expanded v :=
  normalize _ (Faces.Finite.allClassifiers i) v

def next (i : CoId) (v : Slot) : CoId := (childNormalization i v).state

def shift (i : CoId) (v : Slot) : Z4 := integerM (childNormalization i v).offset

def cover (i : CoId) : ClosedCarrier.Cover (V := Slot) (family.K i) :=
  NativeCovers.scaledCover (Nerves.Table.evidence i) (family.K i)
    (Cofaces.Table.row i).original_complete_expansion

theorem child_image (i : CoId) (v : Slot) (h : ((cover i).sets v).Nonempty) :
    (cover i).sets v=branchAffine (shift i v) '' family.K (next i v) := by
  change (H '' NativeCovers.slotSet (Cofaces.Table.row i).expanded v).Nonempty at h
  have hn := Set.image_nonempty.mp h
  change H '' NativeCovers.slotSet (Cofaces.Table.row i).expanded v=_
  rw [(childNormalization i v).exact hn,Set.image_image]
  congr 1
  funext x
  change H (proj (childNormalization i v).offset+x)=proj (integerM (childNormalization i v).offset)+H x
  rw [H_add,proj_integerM]

def shiftBound : ℝ := ∑ i : CoId,∑ v : Slot,‖proj (shift i v)‖

theorem shift_le (i : CoId) (v : Slot) : ‖proj (shift i v)‖≤ shiftBound := by
  calc
    _ ≤ ∑ j : Slot,‖proj (shift i j)‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (proj (shift i j))) (Finset.mem_univ v)
    _ ≤ shiftBound :=
      Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun k _ => norm_nonneg (proj (shift j k))))
        (Finset.mem_univ i)

def atlas : RecursiveExtensor.Atlas.{u,0} family where
  cover := cover
  next := next
  shift := shift
  image := child_image
  proper := fun i s hs hpos => NativeCovers.scaled_proper_tietze
    (Nerves.Table.evidence i) (ProperJoints.Table.evidence i) s hs hpos
  bound := shiftBound
  shift_bound := shift_le

/-- Every complete original canonical carrier is an absolute extensor for
arbitrary normal source spaces. No uninstantiated atlas or plan parameter. -/
theorem all_original_carriers_tietze (i : CoId) : TietzeExtension.{u,0} (family.K i) :=
  RecursiveExtensor.Atlas.family_tietze family atlas i

end RauzyN4.OriginalExtensor
