import RauzyN4.R148ActualFullAttachmentDisconnected

/-! Full return-colour saturation. A finite list of retained colours is
legitimate only when the original all-tail root charts exclude EVERY other
colour. The same certificate constructs a genuine open two-tile region at
all intrinsic root-interior points; closed-set equality alone is not used
as an open-retention argument. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ReturnColourSaturation
open R148ActualRecursivePortRootIdentifications R148ActualRecursiveOpenDiskPorts
open R148FullReturnContactNormalization
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- All excluded colours, as a genuinely closed finite union. -/
def excludedColours (S : Finset Coloured.Colour) : Set R4 :=
  ⋃ j : {j : Coloured.Colour // j ∉ S}, Coloured.tile j.val

theorem excludedColours_isClosed (S : Finset Coloured.Colour) :
    IsClosed (excludedColours S) :=
  isClosed_iUnion_of_finite fun j => (Coloured.tile_compact j.val).isClosed

theorem root_avoids_excluded (r : Fin 12) (S : Finset Coloured.Colour)
    (hex : ∀ a b : Coloured.Colour, b ∉ S →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b))
    (x : rootContact r) : (x : R4) - latticeVec (rootAt r) ∉ excludedColours S := by
  intro hh
  obtain ⟨b,hb⟩ := mem_iUnion.mp hh
  have hfirst : (x : R4) ∈ ⋃ a : Coloured.Colour, Coloured.tile a := by
    rw [Coloured.tiles_cover]
    exact x.property.1
  obtain ⟨a,ha⟩ := mem_iUnion.mp hfirst
  have hc : (x : R4) ∈ Coloured.Kernel.rootChart r a b.val := by
    refine ⟨ha,?_⟩
    rwa [proj_on_a3 (rootAt_a3 r)]
  rw [(Coloured.Kernel.rootChart_empty_iff r a b.val).mpr (hex a b.val b.property)] at hc
  exact hc.elim

def rootColourPiece (r : Fin 12) (j : Coloured.Colour) : Set stablePlane :=
  {x | (x : R4) ∈ originalTile ∧
    (x : R4) - latticeVec (rootAt r) ∈ Coloured.tile j}

/-- Equality of complete original roots, with all infinite tails retained. -/
theorem whole_root_selected_colours (r : Fin 12) (S : Finset Coloured.Colour)
    (hex : ∀ a b : Coloured.Colour, b ∉ S →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b)) :
    planeRoot r = ⋃ j ∈ S, rootColourPiece r j := by
  ext x
  constructor
  · intro hx
    have hright : (x : R4) - latticeVec (rootAt r) ∈ ⋃ j, Coloured.tile j := by
      rw [Coloured.tiles_cover]
      exact hx.2
    obtain ⟨j,hj⟩ := mem_iUnion.mp hright
    have hjS : j ∈ S := by
      by_contra hn
      exact root_avoids_excluded r S hex ⟨(x : R4),hx⟩
        (mem_iUnion.mpr ⟨⟨j,hn⟩,hj⟩)
    exact mem_iUnion₂.mpr ⟨j,hjS,hx.1,hj⟩
  · intro hx
    obtain ⟨j,_,hleft,hright⟩ := mem_iUnion₂.mp hx
    exact ⟨hleft,Coloured.tile_subset j hright⟩

theorem rootColourPiece_eq_returnOverlap (r : Fin 12) (c : Fin 37)
    (hc : Coloured.Kernel.carryVector c = rootAt r) (j : Coloured.Colour) :
    rootColourPiece r j = returnOverlap c j := by
  ext x
  simp only [rootColourPiece,returnOverlap,mem_setOf_eq,hc,proj_on_a3 (rootAt_a3 r)]

def selectedPairRegion (r : Fin 12) (S : Finset Coloured.Colour) : Set stablePlane :=
  pairExclusiveRegion r ∩
    {x | (x : R4) - latticeVec (rootAt r) ∉ excludedColours S}

theorem selectedPairRegion_isOpen (r : Fin 12) (S : Finset Coloured.Colour) :
    IsOpen (selectedPairRegion r S) :=
  (pairExclusiveRegion_isOpen r).inter
    ((excludedColours_isClosed S).isOpen_compl.preimage
      (continuous_subtype_val.sub continuous_const))

def retainedPair (r : Fin 12) (S : Finset Coloured.Colour) : Set stablePlane :=
  planeTranslate 0 ∪ {x | ∃ j ∈ S,
    (x : R4) - latticeVec (rootAt r) ∈ Coloured.tile j}

theorem selectedPairRegion_subset (r : Fin 12) (S : Finset Coloured.Colour) :
    selectedPairRegion r S ⊆ retainedPair r S := by
  intro x hx
  rcases pairExclusiveRegion_subset_pair r hx.1 with h0 | hr
  · exact Or.inl h0
  · have hright : (x : R4) - latticeVec (rootAt r) ∈ ⋃ j, Coloured.tile j := by
      rw [Coloured.tiles_cover]
      exact hr
    obtain ⟨j,hj⟩ := mem_iUnion.mp hright
    have hS : j ∈ S := by
      by_contra hn
      exact hx.2 (mem_iUnion.mpr ⟨⟨j,hn⟩,hj⟩)
    exact Or.inr ⟨j,hS,hj⟩

/-- The entire intrinsic open root, not just selected coding witnesses. -/
theorem intrinsic_root_retainedPair_interior (r : Fin 12) (S : Finset Coloured.Colour)
    (hex : ∀ a b : Coloured.Colour, b ∉ S →
      0 < Coloured.Kernel.rank (Coloured.Kernel.rootPairId r a b))
    (x : rootContact r) (hx : x ∈ rootIntrinsicInterior r) :
    rootPointPlane r x ∈ interior (retainedPair r S) := by
  have hN : rootPointPlane r x ∈ selectedPairRegion r S :=
    ⟨intrinsic_root_mem_pairExclusiveRegion r x hx,root_avoids_excluded r S hex x⟩
  exact mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    ((selectedPairRegion_isOpen r S).mem_nhds hN) (selectedPairRegion_subset r S))

end RauzyN4.R148ReturnColourSaturation
