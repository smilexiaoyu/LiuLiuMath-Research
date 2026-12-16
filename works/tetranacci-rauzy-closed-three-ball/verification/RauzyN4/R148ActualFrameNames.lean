import RauzyN4.R148CompleteLocalNames
import RauzyN4.R148AnyFrameFourContacts
import RauzyN4.R148LiteralFrameRealization

/-! Full, unrestricted names of world points in the two actual global covers.
These give the literal occurs and sameRank fields of FrameGeometry. -/
noncomputable section
open Set
namespace RauzyN4.R148ActualFrameNames
open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148EqualDepthMacroTranslation
open R148OriginalStripTable R148CompleteMacroContexts R148ActualWholeMacroEdges R148RegisteredEdgeEndpoints
open R148CompleteLocalNames R148LiteralFrameRealization R148CubicalAtomPaths
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev MacroRoot := R148LiteralMacroVertexOracle.Address

def address (a : MacroRoot) (p : Slot) : MacroRoot := (a.1+Kernel.carryVector p.1,p.2)
def point (l : Bool) (a : MacroRoot) (z : R4) : R4 := latticeVec (linearIter a.1 (stage l))+z
def project (x : R4) : stablePlane := ⟨P x,total_P x⟩

private theorem carry_inj : Function.Injective Kernel.carryVector := by decide

theorem address_inj (a : MacroRoot) : Function.Injective (address a) := by
  intro p q h
  apply Prod.ext
  · apply carry_inj
    have eqn : a.1+Kernel.carryVector p.1=a.1+Kernel.carryVector q.1 := congrArg Prod.fst h
    exact add_left_cancel eqn
  · have hsnd := congrArg (fun b : MacroRoot => b.2) h
    exact hsnd

private theorem translated_mem (l : Bool) (a : MacroRoot) (s : MacroRoot) (z : R4) :
    point l a z∈macroCarrier (translateRoot a.1 s) (stage l) ↔ z∈macroCarrier s (stage l) := by
  rw [macroCarrier_translate_mem]
  have e : point l a z-latticeVec (linearIter a.1 (stage l))=z := by unfold point; abel
  rw [e]

private theorem translated_root (a : MacroRoot) (c : Context) (hc : sourceColour c=a.2) :
    translateRoot a.1 ((0:Z4),sourceColour c)=a := by simp [translateRoot,hc]

private theorem name_mem (l : Bool) (s : MacroRoot) (y : stablePlane) : s∈name (stage l) y ↔
    ValidFacet s.1 s.2 ∧ y.val∈P '' macroCarrier s (stage l) := R148AmbientMacroCover.mem_body_iff _ _ _

/-- The complete global name equals an injective image of the complete
local name. The common-height registration theorem eliminates arbitrary
crossing addresses outside the original carry catalogue. -/
theorem world_name (l : Bool) (a : MacroRoot) (ha : ValidFacet a.1 a.2) (c : Context)
    (hc : sourceColour c=a.2) (ht : InInterval c (height a.1)) (z : R4)
    (hz : z∈macroCarrier (0,sourceColour c) (stage l)) :
    name (stage l) (project (point l a z))=address a '' localName l c z := by
  have hroot : point l a z∈macroCarrier a (stage l) := by
    have hh:=(translated_mem l a ((0:Z4),sourceColour c) z).mpr hz
    simpa only [translated_root a c hc] using hh
  ext s
  constructor
  · intro hs
    obtain ⟨hvs,x,hx,hpr⟩:=(name_mem l s _).mp hs
    have hxx : x=point l a z := projection_injOn_surface (macroCarrier_subset_surface hvs _ hx)
      (macroCarrier_subset_surface ha _ hroot) hpr
    have hworld : point l a z∈macroCarrier s (stage l) := hxx ▸ hx
    let q:=s.1-a.1
    have hq : translateRoot a.1 (q,s.2)=s := by
      apply Prod.ext
      · change a.1+(s.1-a.1)=s.1; abel
      · rfl
    have inside : z∈macroCarrier (q,s.2) (stage l) := (translated_mem l a _ z).mp (by rwa [hq])
    have hgt : height a.1+height q=height s.1 := by change height a.1+height (s.1-a.1)=height s.1; rw [height_subtraction]; ring
    have hv : 0≤height a.1+height q ∧ height a.1+height q<R148SteppedSurfaceProjection.weight s.2 := by rwa [hgt]
    obtain ⟨k,eqn,hm⟩:=R148AnyFrameFourContacts.any_stage_shift_marked l c (height a.1) ht q s.2 hv hz inside
    have al : (k,s.2)∈activeSlots c := (active_ok c _).mpr hm
    refine ⟨(k,s.2),⟨al,?_⟩,?_⟩
    · change z∈macroCarrier (Kernel.carryVector k,s.2) (stage l)
      rwa [eqn]
    · change translateRoot a.1 (Kernel.carryVector k,s.2)=s
      rwa [eqn]
  · rintro ⟨p,⟨hp,hz'⟩,rfl⟩
    obtain ⟨_,hv⟩:=(mark_iff c p.1 p.2 (height a.1) ht).mp ((active_ok c p).mp hp)
    apply (name_mem l _ _).mpr
    constructor
    · change 0≤height (a.1+Kernel.carryVector p.1) ∧ height (a.1+Kernel.carryVector p.1)<R148SteppedSurfaceProjection.weight p.2
      rwa [height_addition]
    · exact ⟨point l a z,(translated_mem l a (Kernel.carryVector p.1,p.2) z).mpr hz',rfl⟩

/-- Recover the same normalized body coordinate around any named global root. -/
theorem inside_chart (l : Bool) (a : MacroRoot) (c : Context) (hc : sourceColour c=a.2)
    (ht : InInterval c (height a.1)) (y : stablePlane) (hy : a∈name (stage l) y) :
    ∃z∈macroCarrier (0,sourceColour c) (stage l), name (stage l) y=address a '' localName l c z := by
  obtain ⟨ha,x,hx,he⟩:=(name_mem l a y).mp hy
  let z:=x-latticeVec (linearIter a.1 (stage l))
  have ex : point l a z=x := by dsimp [point,z]; abel
  have hz : z∈macroCarrier (0,sourceColour c) (stage l) := (translated_mem l a _ z).mp (by rwa [translated_root a c hc,ex])
  have ey : project (point l a z)=y := Subtype.ext (by change P (point l a z)=y.val; rwa [ex])
  exact ⟨z,hz,ey ▸ world_name l a ha c hc ht z hz⟩

private theorem some_root (k : ℕ) (y : stablePlane) : ∃a, a∈name k y := by
  have h : y∈⋃s,R148AmbientMacroCover.body k s := by rw [R148AmbientMacroCover.iUnion_body]; trivial
  exact mem_iUnion.mp h

theorem actual_occurs (l : Bool) (x : stablePlane) : ∃z,name 3 z=name (stage l) x := by
  obtain ⟨a,ha⟩:=some_root (stage l) x
  have hv:=(name_mem l a x).mp ha |>.1
  obtain ⟨c,hc,ht⟩:=intervals_cover a.2 (height a.1) hv
  obtain ⟨z,hz,world⟩:=inside_chart l a c hc ht x ha
  obtain ⟨r,hr,hname⟩:=every_local_point l c hz
  obtain ⟨seen,old⟩:=actual_name_witness false c r hr
  refine ⟨project (point false a (centre (site false r))),?_⟩
  change name (stage false) _=name (stage l) x
  rw [world_name false a hv c hc ht _ seen,old,world,hname]

theorem actual_sameRank (l : Bool) (d : ℕ) (i : Row d) (x : stablePlane)
    (he : rank (name (stage l) x)=d) (hs : i.val⊆name (stage l) x) : name (stage l) x=i.val := by
  classical
  have ir:=i.property.2
  change 4-i.val.ncard=d at ir
  change 4-(name (stage l) x).ncard=d at he
  by_cases saturated : 4 ≤ i.val.ncard
  · obtain ⟨y,ey⟩:=i.property.1
    obtain ⟨a,ha⟩:=some_root 3 y
    have ha' : a∈name (stage false) y := ha
    have hv:=(name_mem false a y).mp ha' |>.1
    have haL : a∈i.val := ey ▸ ha
    obtain ⟨c,hc,ht⟩:=intervals_cover a.2 (height a.1) hv
    obtain ⟨z,hz,wold⟩:=inside_chart false a c hc ht y ha'
    obtain ⟨r,hr,rname⟩:=every_local_point false c hz
    have wL : i.val=address a '' (r.label.toFinset:Set Slot) := ey.symm.trans (wold.trans (congrArg (fun S=>address a '' S) rname))
    have high : 4≤r.label.toFinset.card := by
      rw [wL,Set.ncard_image_of_injective _ (address_inj a),Set.ncard_coe_finset] at saturated
      exact saturated
    obtain ⟨z',hz',wn⟩:=inside_chart l a c hc ht x (hs haL)
    have localSub : (r.label.toFinset:Set Slot)⊆localName l c z' := by
      intro p hp
      have oldm : address a p∈i.val := wL.symm.subset (mem_image_of_mem _ hp)
      have newm:=wn.subset (hs oldm)
      obtain ⟨q,hq,eqn⟩:=newm
      exact (address_inj a eqn) ▸ hq
    exact (wn.trans (congrArg (fun S=>address a '' S) (saturated_complete_label l c r hr high hz' localSub))).trans wL.symm
  · exact (Set.eq_of_subset_of_ncard_le hs (by omega) (name_finite _ _)).symm

end RauzyN4.R148ActualFrameNames
