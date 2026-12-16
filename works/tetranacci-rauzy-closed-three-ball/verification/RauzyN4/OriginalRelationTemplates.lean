import RauzyN4.TemplateNormalSubgroup
import RauzyN4.OriginalChildRelations
import RauzyN4.OriginalGraphAlgebra

/-! Each actual original relation has a one-child recursive template, with
its original loop index retained. The child need not already be fillable. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.GraphFilling
open Data OccurrenceData FillingData FillingChecks ParentGraphs RecursiveFill
set_option maxHeartbeats 4000000

abbrev boundary : RecursiveFill.BoundaryData LoopId where
  base s := (ParentGraphs.base (loopParent s)).val
  base_plane s := Parents.K_plane _ (ParentGraphs.base (loopParent s)).property
  loop s := (libraryLoop s).map continuous_subtype_val
  loop_plane s t := Parents.K_plane _ (libraryLoop s t).property

abbrev carriers : RecursiveFill.Carriers LoopId where
  K s := Parents.K (loopParent s)
  compact s := Parents.K_compact _
  nonempty s := Parents.K_nonempty _
  plane s := Parents.K_plane _
  child s t l := ∃ r : RelationId,relationParent r=loopParent s ∧ relationChild r=t ∧ l=integerM (rowShift (relationRow r))
  child_subset s t l := by
    rintro ⟨r,hr,rfl,rfl⟩ x ⟨y,hy,rfl⟩
    change _ ∈ contact (parentId (loopParent s))
    rw [← hr,contact_graph]
    exact mem_iUnion₂.mpr ⟨relationRow r,(relation_checked r).1,y,
      by rwa [(relation_checked r).2.1],rfl⟩

/-- The relation's entire parametrized boundary is one child image. -/
def relationAtom (s : LoopId) (r : RelationId) (hr : relationParent r=loopParent s) :
    Template boundary carriers s ((childWordPath r).map continuous_subtype_val)
      (Path.refl ((point (relationParent r) true (relationStart r)).val)) := by
  let t := relationChild r
  let l := integerM (rowShift (relationRow r))
  have hchild : carriers.child s t l := ⟨r,hr,rfl,rfl⟩
  let T := Template.child (D:=boundary) (C:=carriers) s t l hchild
  have he : ((point (relationParent r) true (relationStart r)).val)=branchAffine l (boundary.base t) :=
    congrArg Subtype.val (child_base r)
  have hpath : (((boundary.loop t).map (continuous_branchAffine l)).cast he he)=
      (childWordPath r).map continuous_subtype_val := by
    apply Path.ext
    funext u
    exact (congrArg Subtype.val (relation_values r u)).symm
  have hrefl : (Path.refl (branchAffine l (boundary.base t))).cast he he=
      Path.refl ((point (relationParent r) true (relationStart r)).val) := by
    apply Path.ext
    funext u
    exact he.symm
  exact (T.pathCast he he).cast hpath hrefl

/-- A fixed skeleton homotopy in the actual parent supplies no child hole. -/
def fixedParentTemplate (s : LoopId) (p : ParentId) (hp : p=loopParent s)
    {a b : Carrier p} {u v : Path a b} (H : u.Homotopy v) :
    Template boundary carriers s (u.map continuous_subtype_val) (v.map continuous_subtype_val) :=
  Template.constant (H.map ⟨Subtype.val,continuous_subtype_val⟩) (fun x => by
    have hx : (H x).val ∈ Parents.K p := (H x).property
    exact (congrArg (fun q : ParentId => (H x).val ∈ Parents.K q) hp).mp hx)

def whiskeredAtom (s : LoopId) (r : RelationId) (hr : relationParent r=loopParent s) :
    Template boundary carriers s
      ((((stem (relationParent r) true (relationStart r)).trans (childWordPath r)).trans
         (stem (relationParent r) true (relationStart r)).symm).map continuous_subtype_val)
      (Path.refl (ParentGraphs.base (relationParent r)).val) := by
  let q := stem (relationParent r) true (relationStart r)
  let T := relationAtom s r hr
  let Q := fixedParentTemplate s (relationParent r) hr (Path.Homotopy.refl q)
  let R := fixedParentTemplate s (relationParent r) hr (Path.Homotopy.refl q.symm)
  let U := (Q.hcomp T).hcomp R
  have he : (Path.refl (point (relationParent r) true (relationStart r))).map continuous_subtype_val=
      Path.refl (point (relationParent r) true (relationStart r)).val := by apply Path.ext; funext u; rfl
  have hn : ((q.trans (Path.refl (point (relationParent r) true (relationStart r)))).trans q.symm).Homotopic
      (Path.refl (ParentGraphs.base (relationParent r))) :=
    ((Path.Homotopic.trans_refl q).hcomp (Path.Homotopic.refl _)).trans (Path.Homotopic.trans_symm q)
  let H := Classical.choice hn
  have U' : Template boundary carriers s
      (((q.trans (childWordPath r)).trans q.symm).map continuous_subtype_val)
      (((q.trans (Path.refl (point (relationParent r) true (relationStart r)))).trans q.symm).map continuous_subtype_val) := by
    simpa only [Path.map_trans,he] using U
  exact (U'.trans (fixedParentTemplate s (relationParent r) hr H)).cast rfl (by apply Path.ext; funext u; rfl)

end RauzyN4.Coloured.Common.GraphFilling
