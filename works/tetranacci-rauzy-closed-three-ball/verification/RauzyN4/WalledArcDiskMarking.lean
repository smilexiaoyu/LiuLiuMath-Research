import RauzyN4.WalledArcBoundary
import RauzyN4.MarkedDiskRectangle

/-!
The exact interface of a spanning disk used by the wall-preserving cut.
Its square parameter keeps the original two wall fibers and the whole
prescribed late arc pointwise.  Once the actual embedded disk and its
early arc have been constructed, all four markings are produced here
from the original three-piece boundary parameter.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open RauzyN4.WalledSurfaceCobordism

namespace RauzyN4.WalledArcDiskMarking

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

local instance arcDiskMarkingDecidableEq : DecidableEq E3 := Classical.decEq _

abbrev interval : Set ℝ := Icc (0 : ℝ) 1
abbrev square : Set (ℝ × ℝ) := interval ×ˢ interval

structure Data (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ) where
  disk : Set E3
  diskParameter : (Fin 3 → ℝ) → E3
  disk_embedding : IsPLHomeomorphOn diskParameter (stdSimplex ℝ (Fin 3)) disk
  disk_subset : disk ⊆ D.carrier.space
  earlyArc : ℝ → E3
  early_embedding : IsPLHomeomorphOn earlyArc interval (earlyArc '' interval)
  early_subset : earlyArc '' interval ⊆ D.early.space
  early_boundary : earlyArc '' interval ∩ (boundaryComplex 2 D.early).space = {B.a, B.b}
  early_zero : earlyArc 0 = B.a
  early_one : earlyArc 1 = B.b
  disk_boundary : diskParameter '' stdSimplexBoundary 2 =
    earlyArc '' interval ∪ B.parameter '' interval
  proper : disk ∩ (boundaryComplex 3 D.carrier).space =
    earlyArc '' interval ∪ B.parameter '' interval
  parameter : ℝ × ℝ → E3
  embedding : IsPLHomeomorphOn parameter square disk
  early : ∀ s ∈ interval, parameter (s, 0) = earlyArc s
  late : ∀ s ∈ interval, parameter (s, 1) = γ s
  left_wall : ∀ t ∈ interval, parameter (0, t) = D.wall (B.a, t)
  right_wall : ∀ t ∈ interval, parameter (1, t) = D.wall (B.b, t)

private theorem swap_square :
    IsPLHomeomorphOn (Prod.swap : ℝ × ℝ → ℝ × ℝ) square square := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
      (isHPolytope_Icc.prod isHPolytope_Icc))
  refine ⟨fun _ hp => ⟨hp.2, hp.1⟩, ?_, ?_⟩
  · intro p _ q _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro p hp
    exact ⟨p.swap, ⟨hp.2, hp.1⟩, rfl⟩

/-- This is the parameter completion of an actual spanning disk, not
an existence assumption in the final arc-disk factory.  The boundary
circle extension is internal and preserves every old wall parameter. -/
theorem of_actual_disk
    (D : WalledSurfaceCobordism.Data) {A : Set E3} {γ : ℝ → E3}
    (B : WalledArcBoundary.Data D A γ)
    {Q : Set E3} {r : (Fin 3 → ℝ) → E3}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) Q) (hQD : Q ⊆ D.carrier.space)
    {α : ℝ → E3} (hα : IsPLHomeomorphOn α interval (α '' interval))
    (hαE : α '' interval ⊆ D.early.space)
    (hαBd : α '' interval ∩ (boundaryComplex 2 D.early).space = {B.a, B.b})
    (hα0 : α 0 = B.a) (hα1 : α 1 = B.b)
    (hrB : r '' stdSimplexBoundary 2 = α '' interval ∪ B.parameter '' interval)
    (hproper : Q ∩ (boundaryComplex 3 D.carrier).space =
      α '' interval ∪ B.parameter '' interval) :
    Nonempty (Data D B) := by
  have hinter : α '' interval ∩ B.parameter '' interval = {B.parameter 0, B.parameter 1} := by
    rw [B.zero, B.one]
    apply Subset.antisymm
    · intro z hz
      exact B.early_trace.subset ⟨hz.2, hαE hz.1⟩
    · rintro z (rfl | rfl)
      · exact ⟨⟨0, by norm_num, hα0⟩, ⟨0, by norm_num, B.zero⟩⟩
      · exact ⟨⟨1, by norm_num, hα1⟩, ⟨1, by norm_num, B.one⟩⟩
  obtain ⟨G, hG, hGe, hGw0, hGl, hGw1⟩ := MarkedDiskRectangle.exists_marked_square
    hr hα B.embedding (hα0.trans B.zero.symm) (hα1.trans B.one.symm) hinter hrB
    (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have ht : IsPLHomeomorphOn (fun t : ℝ => 2 * t - 1)
      interval (Icc (-1 : ℝ) 1) := by
    have h := isPLHomeomorphOn_mul_add_Icc (m := (2 : ℝ)) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    exact h.congr (fun t _ => by change 2 * t - 1 = 2 * t + -1; ring)
  let q : ℝ × ℝ → E3 := fun z => G (2 * z.2 - 1, 2 * z.1 - 1)
  have hq : IsPLHomeomorphOn q square Q :=
    ((swap_square.trans (ht.prodMap ht)).trans hG).congr (fun _ _ => rfl)
  refine ⟨{
    disk := Q
    diskParameter := r
    disk_embedding := hr
    disk_subset := hQD
    earlyArc := α
    early_embedding := hα
    early_subset := hαE
    early_boundary := hαBd
    early_zero := hα0
    early_one := hα1
    disk_boundary := hrB
    proper := hproper
    parameter := q
    embedding := hq
    early := ?_
    late := ?_
    left_wall := ?_
    right_wall := ?_ }⟩
  · intro s hs
    change G (2 * 0 - 1, 2 * s - 1) = α s
    rw [show (2 : ℝ) * 0 - 1 = -1 by ring, hGe s hs]
  · intro s hs
    change G (2 * 1 - 1, 2 * s - 1) = γ s
    rw [show (2 : ℝ) * 1 - 1 = 1 by ring, hGl s hs,
      show (1 / 2 - 1 / 4 : ℝ) * s + 1 / 4 = (s + 1) / 4 by ring,
      B.middle_piece s hs]
  · intro t ht
    change G (2 * t - 1, 2 * 0 - 1) = D.wall (B.a, t)
    rw [show (2 : ℝ) * 0 - 1 = -1 by ring, hGw0 t ht,
      show (1 / 4 : ℝ) * t = t / 4 by ring, B.first_piece t ht]
  · intro t ht
    have htr : 1 - t ∈ interval := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h := hGw1 (1 - t) htr
    rw [show 1 - 2 * (1 - t) = 2 * t - 1 by ring,
      show (1 - 1 / 2 : ℝ) * (1 - t) + 1 / 2 = ((1 - t) + 1) / 2 by ring,
      B.last_piece (1 - t) htr,
      show 1 - (1 - t) = t by ring] at h
    change G (2 * t - 1, 2 * 1 - 1) = D.wall (B.b, t)
    rw [show (2 : ℝ) * 1 - 1 = 1 by ring]
    exact h

end RauzyN4.WalledArcDiskMarking
