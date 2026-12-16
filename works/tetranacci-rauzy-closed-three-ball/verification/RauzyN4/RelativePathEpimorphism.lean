import RauzyN4.PinnedLoopCompatible

/-! Actual endpoint-relative path lifting up to homotopy from a
fundamental-group epimorphism.  The produced path in the source is
continuous; no simplicity assertion is made or required. -/

noncomputable section
open Set Topology Classical

namespace RauzyN4.RelativePathEpimorphism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- The actual path class is lifted by closing it with the image of
one actual source path, then cancelling that same path. -/
theorem exists_path_homotopic_to_map
    {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
    [PathConnectedSpace A] (f : C(A, X)) (a b : A)
    (hsurj : Function.Surjective (FundamentalGroup.map f a))
    (p : Path (f a) (f b)) :
    ∃ q : Path a b, p.Homotopic (q.map f.continuous) := by
  let r : Path a b := PathConnectedSpace.somePath a b
  let s := r.map f.continuous
  obtain ⟨g, hg⟩ := hsurj (Path.Homotopic.Quotient.mk (p.trans s.symm))
  induction g using Path.Homotopic.Quotient.ind with
  | mk q =>
      have hq : (q.map f.continuous).Homotopic (p.trans s.symm) :=
        Path.Homotopic.Quotient.eq.mp hg
      refine ⟨q.trans r, ?_⟩
      rw [Path.map_trans]
      apply Path.Homotopic.symm
      apply (hq.hcomp (Path.Homotopic.refl s)).trans
      exact (Path.Homotopic.trans_assoc p s.symm s).trans
        (((Path.Homotopic.refl p).hcomp (Path.Homotopic.symm_trans s)).trans
          (Path.Homotopic.trans_refl p))

end RauzyN4.RelativePathEpimorphism
