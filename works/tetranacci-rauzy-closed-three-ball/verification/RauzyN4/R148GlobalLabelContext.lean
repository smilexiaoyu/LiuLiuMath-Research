import RauzyN4.R148AmbientMacroStages
import RauzyN4.R148LiteralFrameRealization
import RauzyN4.R148MarkedNeighbourParents
import RauzyN4.R148SteppedGlobalGeometry

/-! The finite indexed neighbours give the *entire set of global labels*
of every point. A depth-four label is traced through its actual depth-three
child, the complete child context and the unique valid parent. -/
noncomputable section
open Set
namespace RauzyN4.R148GlobalLabelContext
open Coloured R148SteppedSurfaceProjection R148SteppedSurfaceHomeomorph R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148GlobalFacetParents R148AmbientMacroCover R148AmbientMacroStages
open R148OriginalStripTable R148CompleteMacroContexts R148MarkedNeighbourParents R148LiteralFrameRealization
set_option autoImplicit false

abbrev RawAddr := R148LiteralMacroVertexOracle.Address

def relativeLift (k : ℕ) (z : Z4) (y : stablePlane) : R4 :=
  (projectionHomeomorph.symm y).val - latticeVec (linearIter z k)

private theorem lift_body (k : ℕ) (s : RawAddr) (y : stablePlane) :
    y ∈ body k s ↔ ValidFacet s.1 s.2 ∧ (projectionHomeomorph.symm y).val ∈ macroCarrier s k := by
  rw [mem_body_iff]
  have hp : P (projectionHomeomorph.symm y).val = y.val :=
    congrArg Subtype.val (projectionHomeomorph.apply_symm_apply y)
  constructor
  · rintro ⟨hv,x,hx,he⟩
    have ex := projection_injOn_surface (macroCarrier_subset_surface hv k hx)
      (projectionHomeomorph.symm y).property (he.trans hp.symm)
    exact ⟨hv,ex ▸ hx⟩
  · rintro ⟨hv,hx⟩
    exact ⟨hv,_,hx,hp⟩

theorem rebased_body (k : ℕ) (z : Z4) (u : RawAddr) (y : stablePlane) :
    y ∈ body k (translateRoot z u) ↔ ValidFacet (z+u.1) u.2 ∧
      relativeLift k z y ∈ macroCarrier u k := by
  rw [lift_body,macroCarrier_translate_mem]
  rfl

theorem represented_three (c : Context) (z : Z4) (hz : InInterval c (height z))
    (y : stablePlane) (hy : y ∈ body 3 (z,sourceColour c)) (s : RawAddr) (hs : y ∈ body 3 s) :
    ∃ p : Neighbour, active c p = true ∧ wPlacement z p = s := by
  obtain ⟨q,j⟩ := s
  have zero : translateRoot z ((0 : Z4),sourceColour c) = (z,sourceColour c) := by simp [translateRoot]
  have eqn : z+(q-z)=q := by abel
  have et : translateRoot z (q-z,j) = (q,j) := Prod.ext eqn rfl
  obtain ⟨_,hroot⟩ := (rebased_body 3 z (0,sourceColour c) y).mp (zero.symm ▸ hy)
  obtain ⟨valid,other⟩ := (rebased_body 3 z (q-z,j) y).mp (et.symm ▸ hs)
  have hh : 0 ≤ height z + height (q-z) ∧
      height z + height (q-z) < R148SteppedSurfaceProjection.weight j := by
    rw [← height_addition]
    exact valid
  obtain ⟨a,ha,hact⟩ := (entire_projected_context c _ hz (q-z) j).mp
    ⟨hh, P (relativeLift 3 z y), ⟨_,hroot,rfl⟩, ⟨_,other,rfl⟩⟩
  exact ⟨(a,j),hact,Prod.ext ((congrArg (z+·) ha).trans eqn) rfl⟩

private theorem firstChild (s : RawAddr) (y : stablePlane) (hy : y ∈ body 4 s) :
    ∃ e : Fin 7, edgeSource e = s.2 ∧ y ∈ body 3 (step s.1 e,edgeTarget e) := by
  obtain ⟨t,ht,hyt⟩ := (body_split s ((mem_body_iff _ _ _).mp hy).1 1 3 y).mp hy
  have ho : t ∈ outgoing s := by simpa [tiles] using ht
  obtain ⟨e,he,et⟩ := (mem_outgoing_iff _ _).mp ho
  exact ⟨e,he,et.symm ▸ hyt⟩

theorem represented_four (c : Context) (z : Z4) (hz : InInterval c (height z))
    (y : stablePlane) (hy : y ∈ body 4 (z,sourceColour c)) (s : RawAddr) (hs : y ∈ body 4 s) :
    ∃ p : Neighbour, active c p = true ∧ wPlacement z p = s := by
  obtain ⟨e,he,hchild⟩ := firstChild _ _ hy
  obtain ⟨f,hf,hother⟩ := firstChild _ _ hs
  let r := ruleIndex c e
  have hr : source r = c ∧ edge r = e := rule_binds c e he
  have hc : InInterval (source r) (height z) := hr.1.symm ▸ hz
  have hc' : InInterval (target r) (height (step z e)) := by
    rw [height_step,← hr.2]
    exact next_height r _ hc
  have ec : edgeTarget e = sourceColour (target r) := hr.2 ▸ (colours r).2
  obtain ⟨p,hp,ep⟩ := represented_three (target r) (step z e) hc' y (ec ▸ hchild)
    (step s.1 f,edgeTarget f) hother
  obtain ⟨w,hw,ew⟩ := every_neighbour r p hp
  have er : wPlacement (step z (edge r)) w.1 = (step s.1 f,edgeTarget f) := by
    rw [hr.2,ew,ep]
  have hv : ValidFacet s.1 (edgeSource f) := hf.symm ▸ ((mem_body_iff _ _ _).mp hs).1
  have ps : parent (step s.1 f,edgeTarget f) = s := by
    rw [parent_of_step _ _ hv]
    exact Prod.ext rfl hf
  refine ⟨w.2.1,hr.1 ▸ (witness_sound r w hw).2.1,?_⟩
  exact (actual_parent r w hw z hc).symm.trans ((congrArg parent er).trans ps)

def level (later : Bool) : ℕ := if later then 4 else 3

def slotRoot (p : Neighbour) : RawAddr := (Kernel.carryVector p.1,p.2)

def localLabel (later : Bool) (c : Context) (x : R4) : Set Neighbour :=
  {p | active c p = true ∧ x ∈ macroCarrier (slotRoot p) (level later)}

theorem global_label (later : Bool) (c : Context) (z : Z4) (hz : InInterval c (height z))
    (y : stablePlane) (hy : y ∈ body (level later) (z,sourceColour c)) :
    name (level later) y = wPlacement z '' localLabel later c (relativeLift (level later) z y) := by
  ext s
  constructor
  · intro hs
    have existsSlot : ∃ p : Neighbour, active c p = true ∧ wPlacement z p = s := by
      cases later
      · exact represented_three c z hz y hy s hs
      · exact represented_four c z hz y hy s hs
    obtain ⟨p,hp,rfl⟩ := existsSlot
    exact ⟨p,⟨hp,((rebased_body (level later) z (slotRoot p) y).mp hs).2⟩,rfl⟩
  · rintro ⟨p,⟨hp,hm⟩,rfl⟩
    have hv := ((mark_iff c p.1 p.2 (height z) hz).mp hp).2
    apply (rebased_body (level later) z (slotRoot p) y).mpr
    refine ⟨?_,hm⟩
    change 0 ≤ height (z + Kernel.carryVector p.1) ∧
      height (z + Kernel.carryVector p.1) < R148SteppedSurfaceProjection.weight p.2
    simpa only [height_addition] using hv

end RauzyN4.R148GlobalLabelContext
