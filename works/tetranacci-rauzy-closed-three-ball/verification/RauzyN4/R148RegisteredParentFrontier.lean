import RauzyN4.R148RegisteredFrontierData
import RauzyN4.R148MacroTilingFrontier
import RauzyN4.BingActualCubicalCells

/-! Actual parent-sphere cover by the registered whole two-dimensional faces,
at every context at both stages. The proof uses all exterior elementary
facets, so isolated pair contacts are included. -/
noncomputable section
open Set
namespace RauzyN4.R148RegisteredParentFrontier
open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148GlobalFacetParents
open R148SteppedSurfaceHomeomorph R148SteppedSurfaceLocallyFinite R148AmbientMacroCover
open R148MacroTilingFrontier R148LiteralMaskSemantics R148RegisteredFrontierMasks
open R148RegisteredFrontierData R148CompleteMacroContexts R148WholeMacroFaces R148FaceBoundaryWitnessData
open BingActualCubicalCells R148ActualSphereCompactification
set_option autoImplicit false

def liftPoint (x : R4) : stablePlane := ⟨P x,total_P x⟩

theorem body_at_surface (s : MacroAddress) (k : ℕ) (x : R4) (hx : x ∈ surface) :
    liftPoint x ∈ body k s ↔ ValidFacet s.1 s.2 ∧ x ∈ macroCarrier s k := by
  rw [mem_body_iff]
  constructor
  · rintro ⟨hv,w,hw,he⟩
    have h : w = x := projection_injOn_surface (macroCarrier_subset_surface hv k hw) hx he
    exact ⟨hv,h ▸ hw⟩
  · rintro ⟨hv,he⟩
    exact ⟨hv,x,he,rfl⟩

theorem frontier_body_iff (s : MacroAddress) (k : ℕ) (y : stablePlane) :
    y ∈ frontier (body k s) ↔ y ∈ body k s ∧ ∃ u : MacroAddress, u ≠ s ∧ y ∈ body k u := by
  have h : group k ({s} : Set MacroAddress) = body k s := by ext x; simp [group]
  rw [← h, frontier_group,h]
  rfl

theorem zeroValid (i : Fin 4) : ValidFacet 0 i := by
  exact ⟨by rw [height_zero],by simpa only [height_zero] using weight_pos i⟩

theorem frontier_at_surface (b : Bool) (i : Fin 4) (x : R4) (hx : x ∈ surface) :
    liftPoint x ∈ frontier (body (depth b) (0,i)) ↔ x ∈ literalBoundary b i := by
  rw [frontier_body_iff]
  constructor
  · rintro ⟨hc,u,hne,hu⟩
    have hcentral := ((body_at_surface _ _ x hx).mp hc).2
    obtain ⟨hv,t,ht,hxt⟩ := (body_at_surface _ _ x hx).mp hu
    have hdesc := (mem_tiles_iff _ _ _).mp ht
    have htv := descendant_valid hv hdesc
    have hp := pool_of_intersection b i x hcentral t htv hxt
    have ho : t ∉ proto b i := by
      intro h
      have he : t ∈ tiles (0,i) (depth b) := by rw [proto_spec]; exact List.mem_toFinset.mpr h
      have ac := ancestor_of_descendant (zeroValid i) ((mem_tiles_iff _ _ _).mp he)
      exact hne ((ancestor_of_descendant hv hdesc).symm.trans ac)
    exact ⟨hcentral,t,List.mem_filter.mpr ⟨hp,decide_eq_true ho⟩,hxt⟩
  · rintro ⟨hc,t,ht,hxt⟩
    have ht' := List.mem_filter.mp ht
    have hv := pool_sound ht'.1
    have nd : t ∉ proto b i := of_decide_eq_true ht'.2
    have had := ancestor_reaches t hv (depth b)
    have hat := (mem_tiles_iff _ _ _).mpr had
    refine ⟨(body_at_surface _ _ x hx).mpr ⟨zeroValid i,hc⟩,ancestor t (depth b),?_,
      (body_at_surface _ _ x hx).mpr ⟨ancestor_valid t hv _,t,hat,hxt⟩⟩
    intro he
    rw [he,proto_spec] at hat
    exact nd (List.mem_toFinset.mp hat)

theorem lifted_body (k : ℕ) (s : MacroAddress) (hs : ValidFacet s.1 s.2) :
    body k s = liftPoint '' macroCarrier s k := by
  ext y
  constructor
  · intro hy
    obtain ⟨_,x,hx,he⟩ := (mem_body_iff _ _ _).mp hy
    exact ⟨x,hx,Subtype.ext he⟩
  · rintro ⟨x,hx,rfl⟩
    exact (body_at_surface _ _ _ (macroCarrier_subset_surface hs k hx)).mpr ⟨hs,hx⟩

theorem lifted_frontier (b : Bool) (i : Fin 4) :
    frontier (body (depth b) (0,i)) = liftPoint '' literalBoundary b i := by
  ext y
  constructor
  · intro hy
    let w := projectionHomeomorph.symm y
    have he : liftPoint w.val = y := projectionHomeomorph.apply_symm_apply y
    exact ⟨w.val,(frontier_at_surface _ _ _ w.property).mp (he.symm ▸ hy),he⟩
  · rintro ⟨x,hx,rfl⟩
    exact (frontier_at_surface b i x (macroCarrier_subset_surface (zeroValid i) _ hx.1)).mpr hx

theorem physical_frontier (b : Bool) (i : Fin 4) :
    frontier (physicalProjection '' macroCarrier (0,i) (depth b)) =
      physicalProjection '' literalBoundary b i := by
  have proj (K : Set R4) :
      planeEuclideanHomeomorph '' (liftPoint '' K) = physicalProjection '' K := by
    rw [image_image]
    rfl
  rw [← proj, ← lifted_body _ _ (zeroValid i), ← Homeomorph.image_frontier, lifted_frontier, proj]

/-- Exact requested face union; literalFace is the whole intersection of the
two raw macro-carriers at the official face-state roots. -/
theorem physical_registered_frontier (b : Bool) (c : Context) :
    frontier (physicalProjection '' macroCarrier (0,sourceColour c) (depth b)) =
      ⋃ f : {f // IsFaceAt c f}, physicalProjection '' literalFace b f.val := by
  rw [physical_frontier,literal_registered_cover,image_iUnion]

end RauzyN4.R148RegisteredParentFrontier
