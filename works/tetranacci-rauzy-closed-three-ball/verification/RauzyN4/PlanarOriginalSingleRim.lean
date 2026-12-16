import RauzyN4.PlanarOriginalSubdiskRim
import RauzyN4.PlanarOriginalCofaceMultiplicity

/-! The single-occurrence criterion at every open fine edge sample,
including where the target rim runs along a branching original wall. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalSingleRim
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalRegionalRim
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open BingPhysicalColouredTileTransport R148SteppedSurfaceProjection R148GlobalFacetParents
open R148RegionalWallDrawing (Region region_cover)
open BingActualInitialPLRealization
open PlanarOriginalSideGate (nameAt)
set_option autoImplicit false
set_option maxHeartbeats 6000000

def present (d j : ℕ) (P : MeshPatch E3) (H : E3 → E3) (c : P.C) (x : E3) : Set (Set Addr) :=
  {L | ∃ f : Region d j P H c, x∈(A d).closedFace j f.val ∧ f.val.val.val=L}

private theorem old_in_world (d j : ℕ) (o : WallFace g d 0) (f : OldFine d j o) :
    whole g (d+8+j) f.val.val ⊆ whole g (d+8) o.val := by
  intro y hy
  obtain ⟨x,rfl⟩ := (position d).surjective y
  have sub : (A d).closedFace j f.val ⊆ (A d).closedFace 0 o := f.property
  exact @sub x hy

private theorem full_names (d j : ℕ) (o : WallFace g d 0) (e : Row 1) (x : E3) (sample : nameAt d j x=e.val) :
    PlanarOriginalEdgeCofaces.cofaces g (d+8) j o.val e =
      {L | ∃ f : OldFine d j o, x∈(A d).closedFace j f.val ∧ f.val.val.val=L} := by
  ext L
  constructor
  · rintro ⟨f,key,sub,within⟩
    let w : WallFace g d j := ⟨f,within.trans o.property⟩
    exact ⟨⟨w,preimage_mono within⟩,(whole_iff g (d+8+j) f (position d x)).mpr (sub.trans sample.symm.subset),key⟩
  · rintro ⟨f,here,eq⟩
    exact ⟨f.val.val,eq,((whole_iff g (d+8+j) _ (position d x)).mp here).trans sample.subset,old_in_world d j o f⟩

private theorem trans_symm_cancel {X Y Z : Type}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (e : X ≃ₜ Y) (f : Y ≃ₜ Z) (z : Z) :
    e ((e.trans f).symm z) = f.symm z := by
  exact e.apply_symm_apply (f.symm z)

private theorem lower_at_zero (d : ℕ) (x : E3) :
    nameAt d 0 x=physicalName 3 x := by
  have eq : R148ActualStoppedHierarchy.level g (d+8) (position d x)=planeEuclideanHomeomorph.symm x := by
    unfold position coords
    exact @trans_symm_cancel E3 stablePlane E3 _ _ _
      (R148ActualStoppedHierarchy.level g (d+8)) planeEuclideanHomeomorph x
  exact congrArg (name 3) eq

theorem old_rim_name (d : ℕ) (o : WallFace g d 0) {x : E3} (xo : x∈(A d).closedFace 0 o) :
    x∈(T d).rim o ↔ nameAt d 0 x≠o.val.val := by
  obtain ⟨p,pl,rim⟩ := PlanarOriginalGlobalPatch.disk_data o.val
  have eq := ((T d).X.chart_pl o).image_stdSimplexBoundary_congr pl
  have here : o.val.val⊆physicalName 3 x := (first_region d o).subset xo
  have le := common_rank_le 3 2 o.val here
  have src : (T d).rim o = PlanarOriginalGlobalPatch.skel 2 ∩ PlanarOriginalGlobalPatch.body o.val := eq.trans rim
  rw [src,lower_at_zero]
  constructor
  · rintro ⟨low,_⟩ same
    change rank (physicalName 3 x)<2 at low
    rw [same,o.val.property.2] at low
    omega
  · intro diff
    have low : rank (physicalName 3 x)<2 := by
      by_contra h
      have two : rank (physicalName 3 x)=2 := by omega
      exact diff (sourceGeometry.sameRank 2 o.val (planeEuclideanHomeomorph.symm x) two here)
    exact ⟨low,here⟩

/-- The number of complete assigned fine face names through an open edge
sample is one exactly on the rim of the specified target disk. The data
about H are exactly the usual induction hypotheses and the held old disk. -/
theorem single_iff_rim (d j N : ℕ) (hn : N≤j) (P : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (hold : ∀ B∈kept d,H '' B=B)
    (graph : P.graph ⊆ H '' (A d).skeleton N) (c : P.C) (o : WallFace g d 0)
    (within : P.X.disk c⊆(A d).closedFace 0 o) (e : Row 1) (x : E3)
    (sample : nameAt d j x=e.val) (xo : x∈(A d).closedFace 0 o) (hc : H x∈P.X.disk c) :
    (present d j P H c x).Nonempty ∧ ((present d j P H c x).Subsingleton ↔ H x∈P.rim c) := by
  classical
  let J := present d j P H c x
  let U := PlanarOriginalEdgeCofaces.cofaces g (d+8) j o.val e
  have eqU := full_names d j o e x sample
  have inK := (A d).faces_in 0 o xo
  have existsJ : J.Nonempty := by
    obtain ⟨f,z,hz,eq⟩ := mem_iUnion.mp ((region_cover d j N hn P H home graph c).subset hc)
    have same := home.bijOn.injOn ((A d).faces_in j f.val hz) inK eq
    exact ⟨f.val.val.val,f,same ▸ hz,rfl⟩
  have sub : J⊆U := by
    rintro L ⟨f,hf,eq⟩
    exact eqU.symm.subset ⟨⟨f.val,region_in_initial d j o f.val H home.bijOn.injOn hold within f.property⟩,hf,eq⟩
  have count := PlanarOriginalCofaceMultiplicity.classification ambientInitial_advances (d+8) j o.val e (existsJ.mono sub)
  have key : nameAt d 0 x = (fun t : Addr => ancestor t j) '' e.val := by
    change name 3 (R148ActualStoppedHierarchy.level g (d+8) (position d x))=_
    rw [name_ancestor_image ambientInitial_advances (d+8) j (position d x)]
    exact congrArg (fun L : Set Addr => (fun t : Addr => ancestor t j) '' L) sample
  have fixes := PlanarOriginalSubdiskRim.restrict_old_rim d o P H home hold
  have oldRank : U.Subsingleton ↔ H x∈(T d).rim o := by
    rw [count.1,←key,←old_rim_name d o xo]
    constructor
    · intro hx
      exact fixes.subset (mem_image_of_mem H hx)
    · intro hx
      obtain ⟨z,hz,eq⟩ := fixes.symm.subset hx
      have zc := (first_carrier d).subset (subset_iUnion (T d).X.disk o ((T d).rim_disk o hz))
      exact (home.bijOn.injOn zc inK eq) ▸ hz
  have geo := PlanarOriginalSubdiskRim.original_subdisk d P c o within
  refine ⟨existsJ,?_,?_⟩
  · intro single
    by_contra outside
    have eq : J=U := Subset.antisymm sub (by
      intro L hL
      obtain ⟨w,wx,key'⟩ := eqU.subset hL
      exact ⟨⟨w.val,all_on_interior d j N hn P H home graph c ⟨hc,outside⟩ w.val wx⟩,wx,key'⟩)
    exact disjoint_left.mp geo.1 ⟨hc,outside⟩ (oldRank.mp (eq ▸ single))
  · intro rim
    rcases geo.2 _ rim with old | near
    · have small : U.Subsingleton := oldRank.mpr old
      intro a ha b hb
      exact small (sub ha) (sub hb)
    obtain ⟨w,wx,excluded⟩ := missing_on_border d j P H home hold o c xo near
    let L := w.val.val.val
    have inU : L∈U := eqU.symm.subset ⟨w,wx,rfl⟩
    have outJ : L∉J := by
      rintro ⟨f,_,eq⟩
      have same : f.val=w.val := Subtype.ext (Subtype.ext eq)
      exact excluded (same ▸ f.property)
    intro a ha b hb
    by_contra ab
    exact outJ ((count.2 a (sub ha) b (sub hb) ab L inU).elim (fun z => z.symm ▸ ha) (fun z => z.symm ▸ hb))

end RauzyN4.PlanarOriginalSingleRim
