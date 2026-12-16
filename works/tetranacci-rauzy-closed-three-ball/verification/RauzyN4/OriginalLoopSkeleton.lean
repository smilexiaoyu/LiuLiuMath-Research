import RauzyN4.OriginalSegmentTemplates
import RauzyN4.CyclicFrameContraction
import RauzyN4.IntrinsicWordHomotopies

/-! The finite skeleton generated from an arbitrary original loop is an
actual checked loop in the COMPLETE child union graph. Its contraction is
inside that exact union carrier, so no lifting of the original loop is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1.Expanded
open Cofaces KeyWords PathWords AllLoopFill
set_option maxHeartbeats 5000000
variable {i : CoId} (E : Expanded i) {a : E.Y} {p : Path a a} (D : E.Subdivision p)

def prefixWord : ℕ → UnionGraphs.W
  | 0 => []
  | n+1 => prefixWord n++E.bridgeWord D n

theorem prefixWord_checked (n : ℕ) : E.certificate.raw.check
    (E.anchor (E.sample D 0)) (E.anchor (E.sample D n)) (E.prefixWord D n)=true := by
  rw [← E.certificate.checked_binding]
  induction n with
  | zero => exact PathWords.checked_nil E.certificate.graph _
  | succ n ih =>
    exact PathWords.checked_append E.certificate.graph ih
      (by rw [E.certificate.checked_binding]; exact E.bridgeCheck D n)

def bridgePrefix (n : ℕ) : Path (E.certificate.point (E.anchor (E.sample D 0)))
    (E.certificate.point (E.anchor (E.sample D n))) :=
  AllLoopFill.concatPaths (fun k => E.certificate.point (E.anchor (E.sample D k))) (E.bridge D) n

theorem bridgePrefix_word (n : ℕ) :
    (E.bridgePrefix D n).Homotopic
      (E.certificate.path _ _ (E.prefixWord D n) (E.prefixWord_checked D n)) := by
  induction n with
  | zero => exact Path.Homotopic.refl _
  | succ n ih =>
    have hp := PathWords.append_homotopy_intrinsic E.certificate.graph
      (E.anchor (E.sample D 0)) (E.anchor (E.sample D n)) (E.anchor (E.sample D (n+1)))
      (E.prefixWord D n) (E.bridgeWord D n)
      (by rw [E.certificate.checked_binding]; exact E.prefixWord_checked D n)
      (by rw [E.certificate.checked_binding]; exact E.bridgeCheck D n)
      (by rw [E.certificate.checked_binding]; exact E.prefixWord_checked D (n+1))
    exact (ih.hcomp (Path.Homotopic.refl (E.bridge D n))).trans hp.symm

theorem sample_terminal : E.sample D D.length=E.sample D 0 := by
  change p (D.time D.length)=p (D.time 0)
  rw [D.terminal D.length le_rfl,D.start,Path.target,Path.source]

theorem bridgePrefix_null :
    ((E.bridgePrefix D D.length).cast rfl
      (congrArg (fun x : E.Y => E.certificate.point (E.anchor x)) (E.sample_terminal D)).symm).Homotopic
      (Path.refl (E.certificate.point (E.anchor (E.sample D 0)))) := by
  have hanchor := congrArg E.anchor (E.sample_terminal D)
  have hclosed : E.certificate.raw.check (E.anchor (E.sample D 0)) (E.anchor (E.sample D 0))
      (E.prefixWord D D.length)=true := by
    simpa only [hanchor] using E.prefixWord_checked D D.length
  have H := PathWords.homotopic_cast (E.bridgePrefix_word D D.length) rfl
    (congrArg (fun x : E.Y => E.certificate.point (E.anchor x)) (E.sample_terminal D)).symm
  have heq : (E.certificate.path _ _ (E.prefixWord D D.length) (E.prefixWord_checked D D.length)).cast rfl
      (congrArg (fun x : E.Y => E.certificate.point (E.anchor x)) (E.sample_terminal D)).symm=
      E.certificate.path _ _ (E.prefixWord D D.length) hclosed := by
    apply Path.ext
    funext t
    rfl
  rw [heq] at H
  exact H.trans (E.certificate.every_word_null _ _ hclosed)

def replacementPrefix (n : ℕ) : Path (E.sample D 0) (E.sample D n) :=
  AllLoopFill.concatPaths (E.sample D) (E.replacement D) n

theorem replacementPrefix_null :
    ((E.replacementPrefix D D.length).cast rfl (E.sample_terminal D).symm).Homotopic
      (Path.refl (E.sample D 0)) :=
  AllLoopFill.framed_loop_null (E.sample D) (fun x => E.certificate.point (E.anchor x)) E.spoke
    (E.bridge D) D.length (E.sample_terminal D) (E.bridgePrefix_null D)

end RauzyN4.Coloured.Common.OriginalLC1.Expanded
