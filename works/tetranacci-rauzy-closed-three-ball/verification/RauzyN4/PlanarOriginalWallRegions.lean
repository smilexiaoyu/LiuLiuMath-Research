import RauzyN4.PlanarOriginalWallLevels

/-! Finite global wall-face census, including every closed boundary
point of each region in an arbitrary target state. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalWallRegions
open PlanarOriginalWallLevels PlanarMesh R148AmbientMacroStages R148AmbientMacroCover
open R148LiteralMacroVertexOracle R148SteppedSurfaceProjection R148GlobalFacetParents
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open BingPhysicalColouredTileTransport R148ActualStoppedHierarchy R148ActualRegisteredBodyTrace
open R148ActualMarkedStopping R148LiteralPhysicalStageTerminal R148MacroTilingFrontier
open R148CompleteMacroContexts R148ReachableRootMarkings R148MarkedNeighbourParents R148MarkedFaceHosts

set_option autoImplicit false

private theorem stop_info {d : ℕ} (v : Stop d) :
    v.val.1 ≤ 8 ∧ ValidFacet v.val.2.1 v.val.2.2 := by
  have dat := (mem_cut_iff colourThree.val d v.val.1 v.val.2).mp v.property
  exact ⟨dat.2.1,descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp dat.2.2.1)⟩

theorem walls_compact (g : Ambient) (d : ℕ) : IsCompact (walls g d) := by
  apply isCompact_iUnion
  intro v
  have ball := R148ActualFirstStops.physical_ball
    (show IndividualCells 3 from R148InstantiatedMacroCells.individual_cells false) v.val.2 (stop_info v).2
  have eqn : cellAt g (d+v.val.1) v.val.2 = coords g (d+v.val.1) ⁻¹' physicalBody 3 v.val.2 := by
    ext x
    change R148ActualStoppedHierarchy.level g (d+v.val.1) x ∈ R148AmbientMacroCover.body 3 v.val.2 ↔
      planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph (R148ActualStoppedHierarchy.level g (d+v.val.1) x)) ∈ R148AmbientMacroCover.body 3 v.val.2
    simp only [Homeomorph.symm_apply_apply]

  have cp : IsCompact (cellAt g (d+v.val.1) v.val.2) :=
    eqn.symm ▸ (coords g (d+v.val.1)).isCompact_preimage.mpr ball.isPolyhedron.isCompact
  exact cp.of_isClosed_subset isClosed_frontier (cp.isClosed.frontier_subset)

theorem finite_wall_faces (g : Ambient) (d n : ℕ) : Finite (WallFace g d n) := by
  let k := d+8+n
  have locally : LocallyFinite (whole g k) :=
    (physicalCommon_locallyFinite 3 2).preimage_continuous (coords g k).continuous
  have fin := locally.finite_nonempty_inter_compact (walls_compact g d)
  have support : {i : Row 2 | whole g k i ⊆ walls g d}.Finite := by
    apply fin.subset
    intro i hi
    obtain ⟨y,hx⟩ := i.property.1
    -- A witness to the row in the macro-three cover gives a point in its pullback.
    let z := (R148ActualStoppedHierarchy.level g k).symm y
    have hz : z ∈ whole g k i := by
      rw [whole_iff]
      change i.val ⊆ name 3 (R148ActualStoppedHierarchy.level g k ((R148ActualStoppedHierarchy.level g k).symm y))
      rw [Homeomorph.apply_symm_apply]
      exact hx.symm.subset
    exact ⟨z,hz,hi hz⟩
  exact support.to_subtype

/-- The lower-dimensional exceptional pairs are covered pointwise by
the union because each entire such pair has a registered two-face host. -/
theorem wall_cover {g : Ambient} (hg : Advances g) (d l : ℕ) :
    (⋃ w : (levels g hg d).face l, (levels g hg d).closedFace l w) = walls g d := by
  apply Subset.antisymm (iUnion_subset fun w => (levels g hg d).faces_in l w)
  intro y hy
  obtain ⟨v,yw⟩ := mem_iUnion.mp hy
  let n := 8-v.val.1+l
  let k := d+v.val.1
  have vi := stop_info v
  have cal : d+8+l = k+n := by dsimp [k,n]; omega
  have hworld : R148ActualStoppedHierarchy.level g (k+n) y ∈
      group 3 (↑(tiles v.val.2 n) : Set PlanarOriginalWallLevels.Addr) ∩ group 3 (↑(tiles v.val.2 n) : Set PlanarOriginalWallLevels.Addr)ᶜ := by
    change y ∈ frontier (cellAt g k v.val.2) at yw
    rwa [old_image hg k n v.val.2 vi.2,← (R148ActualStoppedHierarchy.level g (k+n)).preimage_frontier,
      body_group v.val.2 vi.2 n,frontier_group] at yw
  obtain ⟨⟨a,ha,ya⟩,b,hb,yb⟩ := hworld
  obtain ⟨s,reg⟩ := registered_descendant v.val.2 vi.2 n a ha
  have ec : (a.1,sourceColour (context s)) = a := Prod.ext rfl reg.colour.symm
  obtain ⟨u,on,eq⟩ := all_neighbours (context s) a.1 reg.height_mem b (ec.symm ▸ ya) yb
  have out : flag s u = true := (reg.outside u on).mpr (eq.symm ▸ hb)
  obtain ⟨i,j,f,hin,hout,af,bf,off,sub⟩ := actual_host reg u on out
  have pair := sub ⟨ya,eq.symm ▸ yb⟩
  obtain ⟨w,ew⟩ := genuine_at hg d v n l cal _ _ f hin hout af bf off ⟨y,pair⟩
  exact mem_iUnion.mpr ⟨w,ew.symm.subset pair⟩

/-- Gives the complete closed-face coverage field of the reader at
every restart. A target graph inclusion is the existing induction invariant. -/
theorem whole_region {g : Ambient} (hg : Advances g) (d l N : ℕ) (hn : N ≤ l)
    (T : MeshPatch E3) (H : E3 → E3)
    (hH : IsPLHomeomorphOn H (walls g d) T.carrier)
    (graph : T.graph ⊆ H '' (levels g hg d).skeleton N) (c : T.C) :
    T.X.disk c = ⋃ f : {f : (levels g hg d).face l // H '' (levels g hg d).closedFace l f ⊆ T.X.disk c},
      H '' (levels g hg d).closedFace l f.val := by
  let A := levels g hg d
  letI : Finite (A.face l) := finite_wall_faces g d l
  let J := {f : A.face l // H '' A.closedFace l f ⊆ T.X.disk c}
  let S := ⋃ f : J, H '' A.closedFace l f.val
  have clF (f : A.face l) : IsClosed (A.closedFace l f) := by rw [← A.closure_eq]; exact isClosed_closure
  have sc : IsClosed S := isClosed_iUnion_of_finite fun (f : J) =>
    (((walls_compact g d).of_isClosed_subset (clF f.val) (A.faces_in l f.val)).image_of_continuousOn
      (hH.isPiecewiseAffineOn.continuousOn.mono (A.faces_in l f.val))).isClosed
  have inside : T.X.disk c \ T.rim c ⊆ S := by
    intro y hy
    obtain ⟨x,xw,ex⟩ := hH.bijOn.surjOn (subset_iUnion T.X.disk c hy.1)
    obtain ⟨f,hf⟩ := mem_iUnion.mp ((wall_cover hg d l).symm.subset xw)
    obtain ⟨b,hb⟩ := later_face_in_one_region A T hn f hH graph
    have hit : y ∈ H '' A.closedFace l f := ⟨x,hf,ex⟩
    have bc : c = b := by
      by_contra ne
      exact hy.2 (T.X.disk_inter c b ne ⟨hy.1,hb hit⟩)
    exact mem_iUnion.mpr ⟨⟨f,bc.symm ▸ hb⟩,hit⟩
  change T.X.disk c = S
  refine Subset.antisymm ?_ (iUnion_subset fun f : J => f.property)
  have dense : closure (T.X.disk c \ T.rim c) = T.X.disk c :=
    (T.X.chart_pl c).closure_sdiff_image_stdSimplexBoundary
  exact dense.symm.subset.trans (closure_minimal inside sc)

end RauzyN4.PlanarOriginalWallRegions
