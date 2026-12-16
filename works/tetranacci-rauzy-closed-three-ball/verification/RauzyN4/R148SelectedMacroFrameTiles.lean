import RauzyN4.R148SelectedTripleRootNeighborhoods

/-! Every ambient tile used for the five connecting witnesses is inside a
literal selected complete cell. Arbitrary binary suffixes use the already
proved full binary-normalization inclusion, not selected addresses. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148SelectedMacroFrameTiles
open OriginalStopping AffineCylinderInteriors R148ActualRecursivePortAffine
open R148ActualRecursivePortRootIdentifications R148FullReturnContactNormalization
open R148ActualFirstMacroOpenRetention R148ActualNineDiskFrames
open R148ReturnColourSaturation R148SelectedTripleRootNeighborhoods
open R148ActualRecursiveOpenDiskPorts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem descendant_whole_tile (host : Fin 10) (suffix : PairWord) :
    wordHomeomorph (word (firstCutCell host) ++ suffix) '' planeTranslate 0 ⊆
      planeCell (firstCutCell host) := by
  rw [wordHomeomorph_append_image,planeCell_eq_homeomorph_image]
  apply image_mono
  rw [wordHomeomorph_image_tile]
  exact planeCylinder_subset_tile suffix

theorem shifted_whole_tile (w : PairWord) (r : Fin 12)
    (host : Fin 10) (suffix : PairWord)
    (hl : (word (firstCutCell host) ++ suffix).length = w.length)
    (hs : wordShift (word (firstCutCell host) ++ suffix) =
      wordShift w + (integerM^[w.length]) (rootAt r)) :
    wordHomeomorph w '' planeTranslate (rootAt r) ⊆ planeCell (firstCutCell host) := by
  rintro x ⟨y,hy,rfl⟩
  rw [←planeLatticeShift_tile (rootAt_a3 r)] at hy
  obtain ⟨z,hz,rfl⟩ := hy
  rw [←wordHomeomorph_comp_planeLatticeShift w _ (rootAt r) hl hs]
  exact descendant_whole_tile host suffix ⟨z,hz,rfl⟩

def shiftedColour (r : Fin 12) (j : Coloured.Colour) : Set stablePlane :=
  {x | (x:R4)-latticeVec (rootAt r) ∈ Coloured.tile j}

theorem shifted_return_tile (w : PairWord) (r : Fin 12) (j : Coloured.Colour)
    (host : Fin 10) (suffix : PairWord)
    (hl : (word (firstCutCell host) ++ suffix).length = w.length + (word [j]).length)
    (hs : wordShift (word (firstCutCell host) ++ suffix) =
      wordShift w + (integerM^[w.length]) (rootAt r + wordShift (word [j]))) :
    wordHomeomorph w '' shiftedColour r j ⊆ planeCell (firstCutCell host) := by
  rintro x ⟨y,hy,rfl⟩
  have hy' : y ∈ returnFrame (rootAt r) j '' planeTranslate 0 := by
    rw [returnFrame_tile]
    change (y:R4)-proj (rootAt r) ∈ Coloured.tile j
    simpa only [shiftedColour,Set.mem_ofPred_eq,proj_on_a3 (rootAt_a3 r)] using hy
  obtain ⟨z,hz,rfl⟩ := hy'
  rw [←word_return_frame w _ (rootAt r) j hl hs]
  exact descendant_whole_tile host suffix ⟨z,hz,rfl⟩

theorem image_retainedPair_subset (w : PairWord) (r : Fin 12)
    (S : Finset Coloured.Colour)
    (h0 : wordHomeomorph w '' planeTranslate 0 ⊆ firstCutUnion)
    (hS : ∀ j ∈ S, wordHomeomorph w '' shiftedColour r j ⊆ firstCutUnion) :
    wordHomeomorph w '' retainedPair r S ⊆ firstCutUnion := by
  rintro x ⟨y,hy,rfl⟩
  rcases hy with hy | ⟨j,hj,hy⟩
  · exact h0 ⟨y,hy,rfl⟩
  · exact hS j hj ⟨y,hy,rfl⟩

theorem root_zero_colour (r : Fin 12)
    (hex : ∀ a b : Coloured.Colour, b ∉ ({0} : Finset Coloured.Colour) →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b))
    (x : stablePlane) (hx : (x:R4) ∈ rootContact r) : x ∈ shiftedColour r 0 := by
  have h : x ∈ ⋃ j ∈ ({0} : Finset Coloured.Colour), rootColourPiece r j :=
    (whole_root_selected_colours r {0} hex).subset hx
  obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp h
  have he : j = 0 := Finset.mem_singleton.mp hj
  subst j
  exact hxj.2

end RauzyN4.R148SelectedMacroFrameTiles
