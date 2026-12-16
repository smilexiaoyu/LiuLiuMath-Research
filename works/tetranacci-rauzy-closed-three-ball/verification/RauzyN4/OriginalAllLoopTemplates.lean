import RauzyN4.OriginalLoopSkeleton

/-! For every original continuous loop, a FINITE strict-child template is
constructed. Its boundary is the original path at every parameter, not a
homotopic graph approximation. The carrier is the complete original coface. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
open AllLoopFill
set_option maxHeartbeats 5000000

namespace Expanded
variable {i : CoId} (E : Expanded i) {a : E.Y} (p : Path a a) (D : E.Subdivision p)

def originalPrefix (n : ℕ) : Path (E.sample D 0) (E.sample D n) :=
  AllLoopFill.concatPaths (E.sample D) (D.piece) n

theorem originalPrefix_eq (n : ℕ) : E.originalPrefix p D n=
    (LoopSubdivision.concatenateTime D.time n).map p.continuous := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (E.originalPrefix p D n).trans (D.piece n)=_
    rw [LoopSubdivision.concatenateTime,Path.map_trans,ih]
    rfl

theorem sample_zero : E.sample D 0=a := by
  change p (D.time 0)=a
  rw [D.start,Path.source]

theorem sample_last : E.sample D D.length=a := (E.sample_terminal D).trans (E.sample_zero p D)

def closedOriginal : Path a a :=
  (E.originalPrefix p D D.length).cast (E.sample_zero p D).symm (E.sample_last p D).symm

def closedReplacement : Path a a :=
  (E.replacementPrefix D D.length).cast (E.sample_zero p D).symm (E.sample_last p D).symm

theorem closedOriginal_eq_reparam : E.closedOriginal p D=D.reparametrize := by
  unfold closedOriginal
  rw [E.originalPrefix_eq]
  apply Path.ext
  funext t
  rfl

theorem original_to_closed : p.Homotopic (E.closedOriginal p D) := by
  rw [E.closedOriginal_eq_reparam]
  exact ⟨D.original_homotopy⟩

theorem closedReplacement_null : (E.closedReplacement p D).Homotopic (Path.refl a) := by
  have hh := PathWords.homotopic_cast (E.replacementPrefix_null D)
    (E.sample_zero p D).symm (E.sample_zero p D).symm
  have hleft : ((E.replacementPrefix D D.length).cast rfl (E.sample_terminal D).symm).cast
      (E.sample_zero p D).symm (E.sample_zero p D).symm=E.closedReplacement p D := by
    apply Path.ext
    funext t
    rfl
  have hright : (Path.refl (E.sample D 0)).cast (E.sample_zero p D).symm (E.sample_zero p D).symm=
      Path.refl a := by
    apply Path.ext
    funext t
    exact E.sample_zero p D
  rwa [hleft,hright] at hh

variable (s : LoopIndex) (hi : i=s.row)

def finiteReplacementTemplate : AllLoopFill.Template boundary carriers s
    ((E.closedOriginal p D).map E.toOriginal.continuous)
    ((E.closedReplacement p D).map E.toOriginal.continuous) := by
  let T := AllLoopFill.concatTemplates boundary carriers s E.toOriginal
    (fun x => by change E.toOriginal x ∈ K s.row; rw [← hi]; exact E.toOriginal_mem x)
    (E.sample D) D.piece (E.replacement D) (E.segmentTemplate D s hi) D.length
  let T' := T.pathCast (congrArg E.toOriginal (E.sample_zero p D).symm)
    (congrArg E.toOriginal (E.sample_last p D).symm)
  refine T'.cast ?_ ?_
  · apply Path.ext
    funext t
    rfl
  · apply Path.ext
    funext t
    rfl

/-- This contains only fixed original-carrier values and one-level recursive
holes, whose complete original carriers were already bound by finite closure. -/
def wholeTemplate : AllLoopFill.Template boundary carriers s
    (p.map E.toOriginal.continuous) (Path.refl (E.toOriginal a)) := by
  have hf : ∀ x : E.Y,E.toOriginal x ∈ carriers.K s := by
    intro x
    change E.toOriginal x ∈ K s.row
    rw [← hi]
    exact E.toOriginal_mem x
  let first := AllLoopFill.fixedTemplate boundary carriers s E.toOriginal hf (E.original_to_closed p D)
  let middle := E.finiteReplacementTemplate p D s hi
  let last := AllLoopFill.fixedTemplate boundary carriers s E.toOriginal hf (E.closedReplacement_null p D)
  exact (first.trans middle).trans last

end Expanded

/-- All original loops, not merely the 84 graph generators. The only finite
input is an already checked complete child-union certificate for each row. -/
def originalTemplate (E : ∀ i : CoId,Expanded i) (s : LoopIndex) :
    AllLoopFill.Template boundary carriers s (boundary.loop s) (Path.refl (boundary.base s)) := by
  let p := s.loop.map (E s.row).down.continuous
  let D := (E s.row).subdivision p
  let T := (E s.row).wholeTemplate p D s rfl
  have hb : boundary.base s=(E s.row).toOriginal ((E s.row).down s.base) := by
    have h := congrArg Subtype.val ((E s.row).up_down s.base)
    exact h.symm
  refine (T.pathCast hb hb).cast ?_ ?_
  · apply Path.ext
    funext t
    exact congrArg Subtype.val ((E s.row).up_down (s.loop t))
  · apply Path.ext
    funext t
    exact hb.symm

/-- Unconditional apart from the explicitly supplied finite family of graph
certificates, which the following table module instantiates for all 1220 rows. -/
theorem all_original_coface_loops_fill (E : ∀ i : CoId,Expanded i) :
    ∀ s : LoopIndex,∃ H : (boundary.loop s).Homotopy (Path.refl (boundary.base s)),
      ∀ x : AllLoopFill.Square,H x ∈ K s.row :=
  AllLoopFill.fill_all_from_templates boundary carriers (originalTemplate E)

end RauzyN4.Coloured.Common.OriginalLC1
