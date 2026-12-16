import RauzyN4.PlanarOriginalWallLevels
import RauzyN4.PlanarOriginalGlobalFlags

/-! Orienting the actual whole fine rows in one preserved old face.
Every two-slot local row is checked against the occurrence catalogue;
orientation is chosen by the ancestor of the inside address. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalRegionalFaces
open Coloured PlanarMesh PlanarOriginalGlobalFlags R148SteppedSurfaceProjection
open R148CompleteMacroContexts R148FaceBoundaryWitnessData R148WholeMacroFaces
open R148MarkedNeighbourParents R148EqualDepthMacroTranslation
open R148LiteralFrameRealization R148AmbientMacroStages R148AmbientMacroCover
open R148GlobalFacetParents R148ActualSphereCompactification BingPhysicalColouredTileTransport
open BingLiteralPLFrameRealization

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 64000

private def matchesPair (c : Context) (r : R148CompleteLocalNames.Entry) (f : FaceId) : Bool :=
  decide (IsFaceAt c f ∧ r.label.toFinset = {(18,sourceColour c),(faceState f).2})

private theorem reverse_table (c : Context) : (R148CompleteLocalNames.rows c).all
    (fun r => !(decide (r.label.toFinset.card=2)) || (List.finRange 76).any (matchesPair c r)) = true := by
  fin_cases c <;> decide

private theorem registered_pair (c : Context) (r : R148CompleteLocalNames.Entry)
    (hr : r∈R148CompleteLocalNames.rows c) (card : r.label.toFinset.card=2) :
    ∃ f : FaceId, IsFaceAt c f ∧ r.label.toFinset = {(18,sourceColour c),(faceState f).2} := by
  have t := List.all_eq_true.mp (reverse_table c) r hr
  have actual : (List.finRange 76).any (matchesPair c r)=true := by
    simpa only [decide_eq_true card,Bool.not_true,Bool.false_or] using t
  obtain ⟨f,_,h⟩ := List.any_eq_true.mp actual
  exact ⟨f,of_decide_eq_true h⟩

/-- Any occurring two-address row can be registered from the chosen first
address. This direction is needed to index the regional words. -/
theorem occurrence_of_pair {a b : Addr} (ne : a≠b) (i : Row 2) (eq : i.val={a,b}) :
    ∃ o : OccId, InInterval (occurrence o).1 (height a.1) ∧
      sourceColour (occurrence o).1=a.2 ∧ translateRoot a.1 (rel (occurrence o).2)=b := by
  obtain ⟨y,hy⟩ := i.property.1
  have nameEq := hy.trans eq
  have inA : a∈name 3 y := nameEq.symm ▸ (by simp : a∈({a,b} : Set Addr))
  have valid := ((mem_body_iff 3 a y).mp inA).1
  obtain ⟨c,ec,ht⟩ := intervals_cover a.2 (height a.1) valid
  obtain ⟨z,hz,localEq⟩ := R148ActualFrameNames.inside_chart false a c ec ht y inA
  obtain ⟨r,hr,er⟩ := R148CompleteLocalNames.every_local_point false c hz
  rw [er] at localEq
  change name 3 y =
    R148ActualFrameNames.address a '' (r.label.toFinset : Set R148ActualWholeMacroEdges.Slot) at localEq
  have count := congrArg Set.ncard localEq
  rw [nameEq,Set.ncard_pair ne,Set.ncard_image_of_injective _ (R148ActualFrameNames.address_inj a),
    Set.ncard_coe_finset] at count
  obtain ⟨f,active,pair⟩ := registered_pair c r hr count.symm
  have self : R148ActualFrameNames.address a (18,sourceColour c)=a :=
    Prod.ext (by change a.1+Kernel.carryVector 18=a.1; rw [show Kernel.carryVector 18=0 by decide,add_zero]) ec
  rw [pair] at localEq
  simp only [Finset.coe_insert,Finset.coe_singleton,Set.image_pair,self] at localEq
  have hb : b∈({a,R148ActualFrameNames.address a (faceState f).2}:Set Addr) :=
    (nameEq.symm.trans localEq).subset (by simp)
  have second : R148ActualFrameNames.address a (faceState f).2=b :=
    (mem_singleton_iff.mp ((mem_insert_iff.mp hb).resolve_left ne.symm)).symm
  have reg := (registered_iff c f).mp active
  refine ⟨registered c f,?_,?_,?_⟩ <;> rw [reg]
  · exact ht
  · exact ec
  · exact second

private theorem row_card (i : Row 2) : i.val.ncard=2 := by
  have eq := i.property.2
  unfold rank at eq
  omega

private theorem row_finite (i : Row 2) : i.val.Finite := by
  obtain ⟨x,h⟩ := i.property.1
  exact h ▸ name_finite 3 x

/-- Containment of the full fine face in the old face forces equality of
the two old parents even at a contact shared with other stopping walls. -/
theorem parent_name {g : Ambient} (hg : Advances g) (k r : ℕ) (old fine : Row 2)
    (inOld : PlanarOriginalWallLevels.whole g (k+r) fine ⊆ PlanarOriginalWallLevels.whole g k old) :
    (fun t : Addr => ancestor t r) '' fine.val = old.val := by
  obtain ⟨z,ez⟩ := fine.property.1
  let y := (R148ActualStoppedHierarchy.level g (k+r)).symm z
  have atFine : name 3 (R148ActualStoppedHierarchy.level g (k+r) y)=fine.val :=
    ((congrArg (name 3) ((R148ActualStoppedHierarchy.level g (k+r)).apply_symm_apply z))).trans ez
  have atOld := (PlanarOriginalWallLevels.whole_iff g k old y).mp (inOld
    ((PlanarOriginalWallLevels.whole_iff g (k+r) fine y).mpr atFine.symm.subset))
  rw [PlanarOriginalWallLevels.name_ancestor_image hg k r y,atFine] at atOld
  have le : ((fun t : Addr => ancestor t r) '' fine.val).ncard ≤ fine.val.ncard :=
    Set.ncard_image_le (row_finite fine)
  exact (Set.eq_of_subset_of_ncard_le atOld (le.trans ((row_card fine).trans (row_card old).symm).le)
    ((row_finite fine).image _)).symm

def inside (s : Addr) (r : ℕ) : Set Addr := {t | ancestor t r=s}

theorem orient_row {g : Ambient} (hg : Advances g) (k r : ℕ) (old fine : Row 2)
    (s : Addr) (hs : s ∈ old.val)
    (inOld : PlanarOriginalWallLevels.whole g (k+r) fine ⊆ PlanarOriginalWallLevels.whole g k old) :
    ∃ f : Face (inside s r), {f.val.1,f.val.2}=fine.val := by
  obtain ⟨a,b,ne,pair⟩ := Set.ncard_eq_two.mp (row_card fine)
  have parents := parent_name hg k r old fine inOld
  rw [pair,Set.image_pair] at parents
  have diff : ancestor a r ≠ ancestor b r := by
    intro h
    have cnt := row_card old
    rw [←parents,h,Set.pair_eq_singleton,Set.ncard_singleton] at cnt
    omega
  have which := mem_insert_iff.mp (parents.symm.subset hs)
  rcases which with sa | sb
  · have ai : a ∈ inside s r := sa.symm
    have bo : b ∉ inside s r := fun h => diff (ai.trans h.symm)
    exact ⟨⟨(a,b),ai,bo,occurrence_of_pair ne fine pair⟩,pair.symm⟩
  · have bi : b ∈ inside s r := (mem_singleton_iff.mp sb).symm
    have ao : a ∉ inside s r := fun h => diff (h.trans bi.symm)
    have rev : fine.val={b,a} := pair.trans (Set.pair_comm a b)
    exact ⟨⟨(b,a),bi,ao,occurrence_of_pair ne.symm fine rev⟩,rev.symm⟩

/-- The words of all selected actual regional tiles, with their exact
absolute pair names. The caller only supplies the region's actual subset
of old-face descendants. -/
theorem regional_words {F : Type} {g : Ambient} (hg : Advances g) (k r : ℕ)
    (old : Row 2) (s : Addr) (hs : s∈old.val) (fine : F → Row 2) (distinct : Function.Injective fine)
    (inOld : ∀ f, PlanarOriginalWallLevels.whole g (k+r) (fine f) ⊆ PlanarOriginalWallLevels.whole g k old) :
    ∃ (J : Set (Face (inside s r))) (idx : F ≃ J),
      (∀ f, {((idx f).val).val.1,((idx f).val).val.2}=(fine f).val) ∧
      Nonempty (PolygonWords Z4 J (Set Addr)) := by
  classical
  choose put nameEq using fun f : F => orient_row hg k r old (fine f) s hs (inOld f)
  have inj : Function.Injective put := by
    intro f h eq
    apply distinct
    apply Subtype.ext
    rw [←nameEq f,←nameEq h,eq]
  let idx := Equiv.ofInjective put inj
  exact ⟨range put,idx,nameEq,⟨(words false (inside s r)).select (range put)⟩⟩

end RauzyN4.PlanarOriginalRegionalFaces
