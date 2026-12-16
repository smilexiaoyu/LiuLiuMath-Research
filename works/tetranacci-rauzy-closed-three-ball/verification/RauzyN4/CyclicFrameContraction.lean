import RauzyN4.BoundedLoopPathAlgebra

/-! Cyclic frame cancellation with literal identical endpoint spokes.
The whole finite chain is contracted using a contraction of its graph loop;
there is no independent choice of a final spoke at the same actual point. -/
noncomputable section
open Set
namespace RauzyN4.AllLoopFill
set_option maxHeartbeats 4000000
variable {X : Type*} [TopologicalSpace X]

private theorem close_frame (a : X → X) (r : ∀ x,Path x (a x))
    {x y : X} (h : y=x) (c : Path (a x) (a y)) :
    ((((r x).trans c).trans (r y).symm).cast rfl h.symm)=
      (((r x).trans (c.cast rfl (congrArg a h).symm)).trans (r x).symm) := by
  subst y
  rfl

/-- All curves are original X-valued paths. This only telescopes existing
endpoint-fixed homotopies; it does not assert that an arbitrary X-loop lifts. -/
theorem framed_loop_null (xs : ℕ → X) (a : X → X) (r : ∀ x,Path x (a x))
    (e : ∀ k,Path (a (xs k)) (a (xs (k+1)))) (N : ℕ) (h : xs N=xs 0)
    (hn : ((concatPaths (fun k => a (xs k)) e N).cast rfl (congrArg a h).symm).Homotopic
      (Path.refl (a (xs 0)))) :
    ((concatPaths xs (fun k => ((r (xs k)).trans (e k)).trans (r (xs (k+1))).symm) N).cast rfl h.symm).Homotopic
      (Path.refl (xs 0)) := by
  have H := framed_concat xs (fun k => a (xs k)) (fun k => r (xs k)) e N
  have H' := PathWords.homotopic_cast H rfl h.symm
  rw [close_frame a r h] at H'
  have hh := ((Path.Homotopic.refl (r (xs 0))).hcomp hn).hcomp
    (Path.Homotopic.refl ((r (xs 0)).symm))
  have hfinal : (((r (xs 0)).trans (Path.refl (a (xs 0)))).trans (r (xs 0)).symm).Homotopic
      (Path.refl (xs 0)) := by
    apply Path.Homotopic.Quotient.eq.mp
    simp only [Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]
  exact H'.trans (hh.trans hfinal)

end RauzyN4.AllLoopFill
