import RauzyN4.R148FrameContactExhaustion
import RauzyN4.R148UnrestrictedMacroFourPairs

/-! Four unrestricted, actually valid integral roots meeting a chosen global
macro tile at a common physical point force one of the registered frame
vertices. All the quantifiers are over actual root placements and points. -/
noncomputable section
open Set
namespace RauzyN4.R148AnyFrameFourContacts
open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148EqualDepthMacroTranslation
open R148CompleteMacroContexts R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints R148EdgeLabelRegistration
open R148FrameContactExhaustion R148OriginalStripTable BingActualCubicalCells
set_option autoImplicit false
set_option Elab.async false

abbrev MacroRoot := R148LiteralMacroVertexOracle.Address

theorem any_stage_shift_marked (l : Bool) (c : Context) (h : ℝ) (hc : InInterval c h)
    (q : Z4) (j : Fin 4) (hj : 0≤h+height q ∧ h+height q < R148SteppedSurfaceProjection.weight j)
    {x : R4} (hl : x∈macroCarrier (0,sourceColour c) (stage l)) (hr : x∈macroCarrier (q,j) (stage l)) :
    ∃k : Fin 37, Kernel.carryVector k=q ∧ mark c k j=true := by
  cases l
  · exact (entire_projected_context c h hc q j).mp ⟨hj,P x,⟨x,hl,rfl⟩,⟨x,hr,rfl⟩⟩
  · exact R148UnrestrictedMacroFourPairs.any_displacement_marked c h hc q j hj hl hr

theorem any_four_unrestricted (l : Bool) (c : Context) (h : ℝ) (hc : InInterval c h)
    (r : Fin 4→MacroRoot) (inj : Function.Injective r)
    (hv : ∀j, 0≤h+height (r j).1 ∧ h+height (r j).1 < R148SteppedSurfaceProjection.weight (r j).2)
    {x : R4} (hr : x∈macroCarrier (0,sourceColour c) (stage l))
    (hb : ∀j,x∈macroCarrier (r j) (stage l)) : ∃v∈vertexUses c,x=latticeVec (atStage l v) := by
  classical
  choose k he hm using fun j=>any_stage_shift_marked l c h hc (r j).1 (r j).2 (hv j) hr (hb j)
  let z : Fin 4→Slot := fun j=>(k j,(r j).2)
  have bind (j : Fin 4) : (Kernel.carryVector (z j).1,(z j).2)=r j := Prod.ext (he j) rfl
  have zi : Function.Injective z := by
    intro i j hij
    apply inj
    exact ((bind i).symm.trans (congrArg (fun u:Slot=>(Kernel.carryVector u.1,u.2)) hij)).trans (bind j)
  apply any_four_actual_slots l c z zi hr (fun j=>hm j)
  intro j
  change x∈macroCarrier (Kernel.carryVector (z j).1,(z j).2) (stage l)
  rw [bind]
  exact hb j

theorem whole_world_four (l : Bool) (a : MacroRoot) (ha : ValidFacet a.1 a.2)
    (r : Fin 4→MacroRoot) (inj : Function.Injective r) (hv : ∀j, ValidFacet (r j).1 (r j).2)
    {x : R4} (hx : x∈macroCarrier a (stage l)) (hb : ∀j,x∈macroCarrier (r j) (stage l)) :
    ∃c : Context, sourceColour c=a.2 ∧ InInterval c (height a.1) ∧ ∃v∈vertexUses c,
      x=latticeVec (linearIter a.1 (stage l))+latticeVec (atStage l v) := by
  obtain ⟨c,hc,hch⟩:=intervals_cover a.2 (height a.1) ha
  let rel : Fin 4→MacroRoot := fun j=>((r j).1-a.1,(r j).2)
  have back (j : Fin 4) : translateRoot a.1 (rel j)=r j := by
    apply Prod.ext
    · change a.1+((r j).1-a.1)=(r j).1
      abel
    · rfl
  have hr : Function.Injective rel := by
    intro i j hij
    apply inj
    exact ((back i).symm.trans (congrArg (translateRoot a.1) hij)).trans (back j)
  have hi (j : Fin 4) : 0≤height a.1+height (rel j).1 ∧
      height a.1+height (rel j).1<R148SteppedSurfaceProjection.weight (rel j).2 := by
    have eqn : height a.1+height (rel j).1=height (r j).1 := by
      change height a.1+height ((r j).1-a.1)=height (r j).1
      rw [height_subtraction]
      ring
    rw [eqn]
    exact hv j
  have h0 : translateRoot a.1 ((0:Z4),sourceColour c)=a := by simpa [translateRoot,hc]
  have hlocal := (macroCarrier_translate_mem a.1 ((0:Z4),sourceColour c) (stage l) x).mp (by simpa only [h0] using hx)
  have other (j : Fin 4) : x-latticeVec (linearIter a.1 (stage l))∈macroCarrier (rel j) (stage l) := by
    apply (macroCarrier_translate_mem a.1 (rel j) (stage l) x).mp
    rw [back]
    exact hb j
  obtain ⟨v,hit,place⟩:=any_four_unrestricted l c (height a.1) hch rel hr hi hlocal other
  exact ⟨c,hc,hch,v,hit,by rw [←place]; abel⟩

theorem whole_physical_four (l : Bool) (a : MacroRoot) (ha : ValidFacet a.1 a.2)
    (r : Fin 4→MacroRoot) (inj : Function.Injective r) (hv : ∀j, ValidFacet (r j).1 (r j).2)
    {y : BingActualCubicalCells.E3} (hy : y∈physicalProjection '' macroCarrier a (stage l))
    (hb : ∀j,y∈physicalProjection '' macroCarrier (r j) (stage l)) :
    ∃c : Context, sourceColour c=a.2 ∧ InInterval c (height a.1) ∧ ∃v∈vertexUses c,
      y=physicalProjection (latticeVec (linearIter a.1 (stage l))+latticeVec (atStage l v)) := by
  obtain ⟨x,hx,rfl⟩:=hy
  have hits (j : Fin 4) : x∈macroCarrier (r j) (stage l) := by
    obtain ⟨z,hz,e⟩:=hb j
    have zx:=physicalProjection_injOn_surface (macroCarrier_subset_surface (hv j) _ hz)
      (macroCarrier_subset_surface ha _ hx) e
    exact zx ▸ hz
  obtain ⟨c,hc,hch,v,hv',p⟩:=whole_world_four l a ha r inj hv hx hits
  exact ⟨c,hc,hch,v,hv',congrArg physicalProjection p⟩

end RauzyN4.R148AnyFrameFourContacts
