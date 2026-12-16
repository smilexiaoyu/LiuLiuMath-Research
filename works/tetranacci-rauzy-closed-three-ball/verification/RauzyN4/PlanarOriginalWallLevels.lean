import RauzyN4.R148ActualGenuineFaceReader
import RauzyN4.R148InstantiatedMacroCells
import RauzyN4.R148ActualFrameNames
import DifferentialGeometry.Topology.PiecewiseLinear.BallInterior

/-! Rank-two rows of the complete original tilings on the entire union
of first-stop walls, in the unaltered canonical parameter space. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalWallLevels
open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148GlobalFacetParents R148AmbientMacroCover R148AmbientMacroStages
open R148CompleteMacroContexts R148MarkedNeighbourParents R148OriginalStripTable
open R148WholeMacroFaces R148FaceBoundaryWitnessData R148ActualMarkedStopping
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open R148ActualStoppedHierarchy R148LiteralPhysicalStageTerminal R148MacroTilingFrontier
open BingPhysicalColouredTileTransport R148ActualRegisteredBodyTrace R148ReachableRootMarkings
open PlanarMesh

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 10000000

abbrev Addr := R148LiteralMacroVertexOracle.Address
abbrev Stop (d : ℕ) := ↥(cut colourThree.val d)

def walls (g : Ambient) (d : ℕ) : Set E3 :=
  ⋃ v : Stop d, frontier (cellAt g (d+v.val.1) v.val.2)

def coords (g : Ambient) (k : ℕ) : E3 ≃ₜ E3 :=
  (R148ActualStoppedHierarchy.level g k).trans planeEuclideanHomeomorph

def whole (g : Ambient) (k : ℕ) (i : Row 2) : Set E3 :=
  coords g k ⁻¹' physicalCommon 3 i.val

def openPart (g : Ambient) (k : ℕ) (i : Row 2) : Set E3 :=
  coords g k ⁻¹' (physicalCommon 3 i.val \ physicalSkeleton 3 2)

def WallFace (g : Ambient) (d n : ℕ) :=
  {i : Row 2 // whole g (d+8+n) i ⊆ walls g d}

/-- Exact ancestor image of the entire name of a point, including
arbitrary-valence vertices. All ancestors are the literal unique parents. -/
theorem name_ancestor_image {g : Ambient} (hg : Advances g) (k r : ℕ) (x : E3) :
    name 3 (R148ActualStoppedHierarchy.level g k x) =
      (fun t : Addr => ancestor t r) '' name 3 (R148ActualStoppedHierarchy.level g (k+r) x) := by
  ext s
  constructor
  · intro hs
    have hv := ((mem_body_iff 3 s _).mp hs).1
    obtain ⟨t,ht,hit⟩ := (R148ActualStoppedHierarchy.descendants hg k r s hv x).mp hs
    exact ⟨t,hit,ancestor_of_descendant hv ((mem_tiles_iff s t r).mp ht)⟩
  · rintro ⟨t,hit,rfl⟩
    have hv := ((mem_body_iff 3 t _).mp hit).1
    exact (R148ActualStoppedHierarchy.descendants hg k r (ancestor t r) (ancestor_valid t hv r) x).mpr
      ⟨t,(mem_tiles_iff (ancestor t r) t r).mpr (ancestor_reaches t hv r),hit⟩

theorem lower_nested {g : Ambient} (hg : Advances g) (m : ℕ) :
    Monotone (fun k => R148ActualStoppedHierarchy.level g k ⁻¹' skeleton 3 m) := by
  intro k k' le x hx
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le le
  change rank (name 3 (R148ActualStoppedHierarchy.level g k x)) < m at hx
  change rank (name 3 (R148ActualStoppedHierarchy.level g (k+r) x)) < m
  rw [name_ancestor_image hg k r x] at hx
  have h := Set.ncard_image_le (f := fun t : Addr => ancestor t r)
    (name_finite 3 (R148ActualStoppedHierarchy.level g (k+r) x))
  unfold rank at hx ⊢
  omega

theorem whole_iff (g : Ambient) (k : ℕ) (i : Row 2) (x : E3) :
    x ∈ whole g k i ↔ i.val ⊆ name 3 (R148ActualStoppedHierarchy.level g k x) := by
  change (i.val ⊆ name 3 (planeEuclideanHomeomorph.symm
    (planeEuclideanHomeomorph (R148ActualStoppedHierarchy.level g k x)))) ↔ _
  rw [Homeomorph.symm_apply_apply]

private theorem openPart_regular (g : Ambient) (k : ℕ) (i : Row 2) :
    closure (openPart g k i) = whole g k i ∧ IsConnected (openPart g k i) := by
  have cells : IndividualCells 3 := R148InstantiatedMacroCells.individual_cells false
  obtain ⟨q,chart,rim⟩ := chart_of_euclidean_cell (cells 2 (by decide) i)
  have eqn : physicalCommon 3 i.val \ physicalSkeleton 3 2 =
      physicalCommon 3 i.val \ q '' stdSimplexBoundary 2 := by
    rw [rim]
    ext y
    simp only [mem_diff,mem_inter_iff]
    tauto
  unfold openPart whole
  rw [eqn,← (coords g k).preimage_closure,chart.closure_sdiff_image_stdSimplexBoundary]
  exact ⟨rfl,(coords g k).isConnected_preimage.mpr chart.isConnected_sdiff_image_stdSimplexBoundary⟩

/-- The input (g) need only advance the original tiling. All the
closed faces and both increasing skeletons are built from actual names. -/
def levels (g : Ambient) (hg : Advances g) (d : ℕ) : SurfaceLevels E3 where
  carrier := walls g d
  skeleton n := walls g d ∩ (R148ActualStoppedHierarchy.level g (d+8+n) ⁻¹' skeleton 3 2)
  vertices n := walls g d ∩ (R148ActualStoppedHierarchy.level g (d+8+n) ⁻¹' skeleton 3 1)
  skel_mono := fun _ _ le _ h => ⟨h.1,lower_nested hg 2 (Nat.add_le_add_left le _) h.2⟩
  vert_mono := fun _ _ le _ h => ⟨h.1,lower_nested hg 1 (Nat.add_le_add_left le _) h.2⟩
  skel_in := fun _ => inter_subset_left
  face := WallFace g d
  closedFace n f := whole g (d+8+n) f.val
  openFace n f := openPart g (d+8+n) f.val
  closure_eq := fun n f => (openPart_regular g (d+8+n) f.val).1
  connected := fun n f => (openPart_regular g (d+8+n) f.val).2
  faces_in := fun _ f => f.property
  open_off := by
    intro n f
    apply disjoint_left.mpr
    intro x hx h
    apply hx.2
    change planeEuclideanHomeomorph.symm
      (planeEuclideanHomeomorph (R148ActualStoppedHierarchy.level g (d+8+n) x)) ∈ skeleton 3 2
    rw [Homeomorph.symm_apply_apply]
    exact h.2

private def hasPair (c : Context) (f : FaceId) : Bool :=
  (R148CompleteLocalNames.rows c).any (fun r => decide
    (r.label.toFinset = {(18,(faceState f).1), (faceState f).2}))

private theorem pairTable (c : Context) :
    (List.finRange 76).all (fun f => !(decide (IsFaceAt c f)) || hasPair c f) = true := by
  fin_cases c <;> decide

private theorem pair_seen (c : Context) (f : FaceId) (hf : IsFaceAt c f) :
    ∃ r ∈ R148CompleteLocalNames.rows c,
      r.label.toFinset = {(18,(faceState f).1), (faceState f).2} := by
  have h := List.all_eq_true.mp (pairTable c) f (List.mem_finRange f)
  have b : hasPair c f = true := by simpa only [decide_eq_true hf,Bool.not_true,Bool.false_or] using h
  obtain ⟨r,hr,ok⟩ := List.any_eq_true.mp b
  exact ⟨r,hr,of_decide_eq_true ok⟩

private theorem zeroCarry : Kernel.carryVector 18 = 0 := by decide

theorem genuine_row (a b : Addr) (f : FaceId) (ab : a ≠ b)
    (af : a.2 = (faceState f).1) (bf : b.2 = (faceState f).2.2)
    (offset : a.1+Kernel.carryVector (faceState f).2.1=b.1)
    (hit : (body 3 a ∩ body 3 b).Nonempty) : ∃ i : Row 2, i.val = {a,b} := by
  obtain ⟨x,ha,hb⟩ := hit
  have va := ((mem_body_iff 3 a x).mp ha).1
  obtain ⟨c,ec,ht⟩ := intervals_cover a.2 (height a.1) va
  have ac : (a.1,sourceColour c) = a := Prod.ext rfl ec
  obtain ⟨u,on,eq⟩ := all_neighbours c a.1 ht b (ac.symm ▸ ha) hb
  have fb : R148ActualFrameNames.address a (faceState f).2 = b := Prod.ext offset bf.symm
  have es : u = (faceState f).2 := R148ActualFrameNames.address_inj a (eq.trans fb.symm)
  have faceAt : IsFaceAt c f := ⟨ec.trans af,es ▸ on⟩
  obtain ⟨r,hr,pair⟩ := pair_seen c f faceAt
  obtain ⟨inBody,localEq⟩ := R148CompleteLocalNames.actual_name_witness false c r hr
  let z := R148CubicalAtomPaths.centre (R148CompleteLocalNames.site false r)
  have world := R148ActualFrameNames.world_name false a va c ec ht z inBody
  have self : R148ActualFrameNames.address a (18,(faceState f).1) = a :=
    Prod.ext (by change a.1+Kernel.carryVector 18 = _; rw [zeroCarry,add_zero]) af.symm
  have exactName : name 3 (R148ActualFrameNames.project (R148ActualFrameNames.point false a z)) = {a,b} := by
    change name (R148ActualWholeMacroEdges.stage false)
      (R148ActualFrameNames.project (R148ActualFrameNames.point false a z)) = {a,b}
    change R148CompleteLocalNames.localName false c z =
      (r.label.toFinset : Set R148ActualWholeMacroEdges.Slot) at localEq
    rw [world,localEq,pair]
    simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,self,fb]
  exact ⟨⟨{a,b},⟨_,exactName⟩,by rw [rank,Set.ncard_pair ab]⟩,rfl⟩

theorem pair_on_wall {g : Ambient} (hg : Advances g) (k n : ℕ) (s a b : Addr)
    (hs : ValidFacet s.1 s.2) (ha : a ∈ tiles s n) (hb : b ∉ tiles s n) :
    cellAt g (k+n) a ∩ cellAt g (k+n) b ⊆ frontier (cellAt g k s) := by
  rw [old_image hg k n s hs,← (R148ActualStoppedHierarchy.level g (k+n)).preimage_frontier,
    body_group s hs n,frontier_group]
  exact fun x h => ⟨⟨a,ha,h.1⟩,⟨b,hb,h.2⟩⟩

/-- The closed pair is exactly a face of the calendar-indexed wall
drawing. In particular it includes every endpoint and all third contacts. -/
theorem genuine_at {g : Ambient} (hg : Advances g) (d : ℕ) (v : Stop d) (n l : ℕ)
    (calendar : d+8+l = d+v.val.1+n) (a b : Addr) (f : FaceId)
    (ha : a ∈ tiles v.val.2 n) (hb : b ∉ tiles v.val.2 n)
    (af : a.2 = (faceState f).1) (bf : b.2 = (faceState f).2.2)
    (offset : a.1+Kernel.carryVector (faceState f).2.1=b.1)
    (hit : (cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b).Nonempty) :
    ∃ w : (levels g hg d).face l, (levels g hg d).closedFace l w =
      cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b := by
  obtain ⟨x,xa,xb⟩ := hit
  obtain ⟨i,ei⟩ := genuine_row a b f (fun e => hb (e ▸ ha)) af bf offset
    ⟨R148ActualStoppedHierarchy.level g (d+v.val.1+n) x,xa,xb⟩
  have eqn : whole g (d+8+l) i = cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b := by
    rw [calendar]
    ext y
    rw [whole_iff,ei]
    change ({a,b} : Set Addr) ⊆ name 3 _ ↔ a ∈ name 3 _ ∧ b ∈ name 3 _
    simp only [Set.insert_subset_iff,Set.singleton_subset_iff]
  have stop := (mem_cut_iff colourThree.val d v.val.1 v.val.2).mp v.property
  have valid := descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp stop.2.2.1)
  have sub := (pair_on_wall hg (d+v.val.1) n v.val.2 a b valid ha hb).trans
    (subset_iUnion (fun v : Stop d => frontier (cellAt g (d+v.val.1) v.val.2)) v)
  exact ⟨⟨i,eqn.subset.trans sub⟩,eqn⟩

/-- No Reference, chart or reader is an input. The output is equality
in the unchanged parameter space at one common absolute calendar level. -/
theorem actual_genuine_wall_faces {g : Ambient} (hg : Advances g) (d N : ℕ) :
    ∃ M ≥ d+8, ∀ (v : Stop d) (n : ℕ), M ≤ d+v.val.1+n → ∀ (a b : Addr) (f : FaceId),
      a ∈ tiles v.val.2 n → b ∉ tiles v.val.2 n → a.2 = (faceState f).1 →
      b.2 = (faceState f).2.2 → a.1+Kernel.carryVector (faceState f).2.1=b.1 →
      (cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b).Nonempty →
      ∃ j ≥ N, ∃ w : (levels g hg d).face j,
        (levels g hg d).closedFace j w = cellAt g (d+v.val.1+n) a ∩ cellAt g (d+v.val.1+n) b := by
  refine ⟨d+8+N,by omega,?_⟩
  intro v n hn a b f ha hb af bf eqn hit
  let j := (d+v.val.1+n)-(d+8)
  have hj : N ≤ j := by dsimp [j]; omega
  exact ⟨j,hj,genuine_at hg d v n j (by dsimp [j]; omega) a b f ha hb af bf eqn hit⟩

end RauzyN4.PlanarOriginalWallLevels
