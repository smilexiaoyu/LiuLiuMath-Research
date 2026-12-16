import RauzyN4.R148ActualRegroupedTraceContraction
import RauzyN4.R148ActualRootArcExclusiveNeighborhoods

/-! Genuine open neighborhoods at actual strict root-arc points. The full
lattice complement excludes every unselected tile; all missing return
colours are separately excluded. No sample or nerve supplies openness. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148SelectedTripleRootNeighborhoods
open ReversingZipper R148ReturnColourSaturation
open R148ActualRootArcExclusiveNeighborhoods R148ActualRecursiveOpenDiskPorts
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def middle : Interval := ⟨1/2, by constructor <;> norm_num⟩

def arcMiddle (r : Fin 12) (k : Fin 4) : stablePlane :=
  ⟨(perimeterHomeomorph r k middle : R4), originalTile_subset_plane (by
    simpa only [translatedTile_zero] using
      (perimeterHomeomorph r k middle).property 0 (rootFamily_zero _))⟩

theorem arcMiddle_roots (r s : Fin 12) (k : Fin 4)
    (hf : rootArcFamily (perimeterArc r k) = {r,s}) :
    (arcMiddle r k : R4) ∈ rootContact r ∧
      (arcMiddle r k : R4) ∈ rootContact s := by
  have hx := (perimeterHomeomorph r k middle).property
  change (arcMiddle r k : R4) ∈ rootJointSet (rootArcFamily (perimeterArc r k)) at hx
  rw [hf,rootJoint_pair_mem] at hx
  exact ⟨⟨hx.1,hx.2.1⟩,⟨hx.1,hx.2.2⟩⟩

theorem arcMiddle_triple_exclusive (r s : Fin 12) (k : Fin 4)
    (hf : rootArcFamily (perimeterArc r k) = {r,s}) :
    arcMiddle r k ∈ tripleExclusiveRegion r s := by
  have hl : (arcMiddle r k : R4) ≠ perimeterVertex r k := by
    intro he
    have hh := (perimeterHomeomorph r k).injective
      (Subtype.ext (he.trans (perimeter_left r k).symm))
    have hval := congrArg (fun t : Interval => (t:ℝ)) hh
    norm_num [middle,leftEnd] at hval
  have hr : (arcMiddle r k : R4) ≠ perimeterVertex r (FourArcCircle.next k) := by
    intro he
    have hh := (perimeterHomeomorph r k).injective
      (Subtype.ext (he.trans (perimeter_right r k).symm))
    have hval := congrArg (fun t : Interval => (t:ℝ)) hh
    norm_num [middle,rightEnd] at hval
  intro hbad
  obtain ⟨q,hq,hq0,hqr,hqs,hxq⟩ :=
    (mem_tripleOtherCover_iff r s (arcMiddle r k : R4)).mp hbad
  apply no_other_tile_of_perimeter_interior r k
    (perimeterHomeomorph r k middle).property hl hr q hq hq0 _ hxq
  rw [hf]
  simpa only [rootFamily,Finset.image_insert,Finset.image_singleton,
    Finset.mem_insert,Finset.mem_singleton,not_or] using ⟨hq0,hqr,hqs⟩

def selectedTripleRegion (r s : Fin 12) (S T : Finset Coloured.Colour) : Set stablePlane :=
  tripleExclusiveRegion r s ∩
    ({x | (x:R4)-latticeVec (rootAt r) ∉ excludedColours S} ∩
     {x | (x:R4)-latticeVec (rootAt s) ∉ excludedColours T})

theorem selectedTripleRegion_isOpen (r s : Fin 12) (S T : Finset Coloured.Colour) :
    IsOpen (selectedTripleRegion r s S T) :=
  (tripleExclusiveRegion_isOpen r s).inter
    (((excludedColours_isClosed S).isOpen_compl.preimage
      (continuous_subtype_val.sub continuous_const)).inter
     ((excludedColours_isClosed T).isOpen_compl.preimage
      (continuous_subtype_val.sub continuous_const)))

theorem selectedTripleRegion_subset (r s : Fin 12) (S T : Finset Coloured.Colour) :
    selectedTripleRegion r s S T ⊆ retainedPair r S ∪ retainedPair s T := by
  rintro x ⟨ht,hr,hs⟩
  have selected (a : Fin 12) (C : Finset Coloured.Colour)
      (hx : x ∈ planeTranslate (rootAt a))
      (hc : (x:R4)-latticeVec (rootAt a) ∉ excludedColours C) :
      x ∈ retainedPair a C := by
    change (x:R4)-latticeVec (rootAt a) ∈ originalTile at hx
    rw [←Coloured.tiles_cover] at hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp hx
    have hjC : j ∈ C := by
      by_contra hn
      exact hc (mem_iUnion.mpr ⟨⟨j,hn⟩,hj⟩)
    exact Or.inr ⟨j,hjC,hj⟩
  rcases tripleExclusiveRegion_subset_three r s ht with h0 | h1 | h2
  · exact Or.inl (Or.inl h0)
  · exact Or.inl (selected r S h1 hr)
  · exact Or.inr (selected s T h2 hs)

theorem arcMiddle_selected (r s : Fin 12) (k : Fin 4)
    (hf : rootArcFamily (perimeterArc r k) = {r,s})
    (S T : Finset Coloured.Colour)
    (hS : ∀ a b : Coloured.Colour, b ∉ S →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b))
    (hT : ∀ a b : Coloured.Colour, b ∉ T →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId s a b)) :
    arcMiddle r k ∈ selectedTripleRegion r s S T := by
  obtain ⟨hr,hs⟩ := arcMiddle_roots r s k hf
  exact ⟨arcMiddle_triple_exclusive r s k hf,
    root_avoids_excluded r S hS ⟨_,hr⟩,root_avoids_excluded s T hT ⟨_,hs⟩⟩

theorem retainedPair_univ (r : Fin 12) :
    retainedPair r Finset.univ = planeTranslate 0 ∪ planeTranslate (rootAt r) := by
  ext x
  change (x ∈ planeTranslate 0 ∨ ∃ j ∈ Finset.univ,
    (x:R4)-latticeVec (rootAt r) ∈ Coloured.tile j) ↔ _
  simp only [Finset.mem_univ,true_and]
  rw [←mem_iUnion,Coloured.tiles_cover]
  rfl

end RauzyN4.R148SelectedTripleRootNeighborhoods
