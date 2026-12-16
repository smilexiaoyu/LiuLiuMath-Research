import RauzyN4.OriginalRootPunctureAvoidingCofaceCover
import RauzyN4.ContinuousLoopSubdivision

/-! Exact finite cyclic subdivisions of arbitrary actual punctured-root loops by
the verified avoiding original coface envelopes. Every closed parameter interval
remains in one selected open label and complete envelope; consecutive and cyclic
labels retain actual common points, and each selected envelope is loop-null inside
the same punctured root. This is an exact finite trace reduction, not yet a proof
that the resulting incidence nerve has zero first homology. -/
noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1
open RauzyN4.LoopSubdivision

structure AvoidingCofaceSubdivision
    {r : Fin 12} {x : rootContact r} {a : Puncture r x}
    (p : Path a a) where
  depth : ℕ
  labels : Finset (RootCovers.Label r (16*depth))
  avoid : ∀ B ∈ labels, x ∉ RootCovers.envelope r (16*depth) B
  subdivision : CoverSubdivision p.toContinuousMap
    (fun B : {B // B ∈ labels} => punctureOpenLabel r x (16*depth) B.val)

theorem exists_avoiding_coface_subdivision
    {r : Fin 12} {x : rootContact r} {a : Puncture r x}
    (p : Path a a) : Nonempty (AvoidingCofaceSubdivision p) := by
  obtain ⟨m,T,hcover,havoid⟩ := rootPuncture_loop_avoiding_coface_cover p
  let U : {B // B ∈ T} → Set (Puncture r x) :=
    fun B => punctureOpenLabel r x (16*m) B.val
  have hopen : ∀ B, IsOpen (U B) :=
    fun B => punctureOpenLabel_isOpen r x (16*m) B.val
  have hcov : ∀ t : unitInterval, ∃ B, p t ∈ U B := by
    intro t
    have ht := hcover (Set.mem_range_self t)
    obtain ⟨B,hBT,hpB⟩ := Set.mem_iUnion₂.mp ht
    exact ⟨⟨B,hBT⟩,hpB⟩
  let D := Classical.choice
    (LoopSubdivision.exists_subdivision p.toContinuousMap U hopen hcov)
  exact ⟨⟨m,T,havoid,D⟩⟩

namespace AvoidingCofaceSubdivision
variable {r : Fin 12} {x : rootContact r} {a : Puncture r x}
variable {p : Path a a} (D : AvoidingCofaceSubdivision p)

def label (n : ℕ) : RootCovers.Label r (16*D.depth) :=
  (D.subdivision.label n).val

theorem label_mem (n : ℕ) : D.label n ∈ D.labels :=
  (D.subdivision.label n).property

theorem label_avoids_deleted_point (n : ℕ) :
    x ∉ RootCovers.envelope r (16*D.depth) (D.label n) :=
  D.avoid _ (D.label_mem n)

theorem piece_mem_open (n : ℕ) (t : unitInterval) :
    D.subdivision.piece n t ∈
      punctureOpenLabel r x (16*D.depth) (D.label n) :=
  D.subdivision.piece_mem n t

theorem piece_mem_envelope (n : ℕ) (t : unitInterval) :
    D.subdivision.piece n t ∈
      punctureEnvelope r x (16*D.depth) (D.label n) :=
  punctureOpenLabel_subset_envelope r x _ _ (D.piece_mem_open n t)

theorem label_loops_fill (n : ℕ)
    {b : Puncture r x} (q : Path b b)
    (hq : ∀ t, q t ∈ punctureEnvelope r x (16*D.depth) (D.label n)) :
    ∃ H : q.Homotopy (Path.refl b),
      ∀ z : AllLoopFill.Square,
        H z ∈ punctureEnvelope r x (16*D.depth) (D.label n) :=
  punctureEnvelope_loops_fill r x _ _ (D.label_avoids_deleted_point n) q hq

theorem adjacent_common_open_point (n : ℕ) :
    ∃ y : Puncture r x,
      y ∈ punctureOpenLabel r x (16*D.depth) (D.label n) ∩
        punctureOpenLabel r x (16*D.depth) (D.label (n+1)) := by
  let y := p.toContinuousMap (D.subdivision.time (n+1))
  exact ⟨y,D.subdivision.shared_endpoint n⟩

theorem cyclic_common_open_point :
    ∃ y : Puncture r x,
      y ∈ punctureOpenLabel r x (16*D.depth)
          (D.label (D.subdivision.length-1)) ∩
        punctureOpenLabel r x (16*D.depth) (D.label 0) := by
  have hn : D.subdivision.length-1+1=D.subdivision.length := by
    have hp := D.subdivision.positive
    omega
  have hlast := D.subdivision.covers (D.subdivision.length-1)
    (D.subdivision.time D.subdivision.length)
    ⟨D.subdivision.monotone (Nat.sub_le _ _),by rw [hn]⟩
  have hfirst := D.subdivision.covers 0 (D.subdivision.time 0)
    ⟨le_rfl,D.subdivision.monotone (Nat.zero_le 1)⟩
  have ht := D.subdivision.terminal D.subdivision.length le_rfl
  simp only [ht,D.subdivision.start] at hlast hfirst
  change p 1 ∈ punctureOpenLabel r x (16*D.depth)
    (D.label (D.subdivision.length-1)) at hlast
  change p 0 ∈ punctureOpenLabel r x (16*D.depth) (D.label 0) at hfirst
  rw [Path.target] at hlast
  rw [Path.source] at hfirst
  exact ⟨a,hlast,hfirst⟩

def original_homotopy :
    p.Homotopy D.subdivision.reparametrize :=
  D.subdivision.original_homotopy

end AvoidingCofaceSubdivision
end RauzyN4.PunctureGeometry
