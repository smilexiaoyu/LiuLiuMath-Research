import RauzyN4.BingOriginalAdjacentOverlap
import Mathlib.Analysis.Normed.Module.Basic

noncomputable section
open Set Metric Topology

namespace RauzyN4.BingActualRimDiameterFloor

open BingRadialSuccessor (E A)
open BingInheritedChart (Chart Candidate)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace)
open BingJoinedAdjacentPatches (Joined SmallPair)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- A fixed point on the original model sphere, selected before the history. -/
def pole : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)

theorem pole_mem : pole ∈ A := by
  simp [pole, BingRadialSuccessor.A]

theorem neg_pole_mem : -pole ∈ A := by
  simp [pole, BingRadialSuccessor.A]

theorem poles_dist : dist pole (-pole) = 2 := by
  rw [dist_eq_norm, sub_neg_eq_add, ← two_nsmul, RCLike.norm_nsmul ℝ]
  norm_num [pole]

private theorem label_pullback {S₀ J₀ J : Set E} (H₀ : Chart S₀) (H : E ≃ₜ E)
    (label : ↥J₀ → E) (onto : range label = J)
    (tracked : ∀ j : ↥J₀, H.symm (label j) = H₀.map.symm j.val) :
    H.symm '' J = H₀.map.symm '' J₀ := by
  rw [← onto]
  ext x
  constructor
  · rintro ⟨_,⟨j,rfl⟩,rfl⟩
    exact ⟨j.val,j.property,(tracked j).symm⟩
  · rintro ⟨z,hz,rfl⟩
    let j : ↥J₀ := ⟨z,hz⟩
    exact ⟨label j,mem_range_self j,tracked j⟩

variable {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)}
    {l : ℕ} {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ} {outer : ℕ}

/-- Each complete rim in the chart that produced it has exactly the
same inverse image as the initial rim. -/
theorem linked_rim_pullbacks (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) :
    c₀.next.chart.map.symm '' (T c₀.next.index ∩ face C) = H₀.map.symm '' (T 0 ∩ face C) ∧
    c₁.next.chart.map.symm '' (T l ∩ face C) = H₀.map.symm '' (T 0 ∩ face C) :=
  ⟨label_pullback H₀ _ _ link.middle_range (fun j => (link.full_labels j).2.2.1),
    label_pullback H₀ _ _ link.next_range (fun j => (link.full_labels j).2.2.2)⟩

private theorem initial_rim_diameter {S : Set E} (H : Chart S) {D : Set E}
    (pos : H.map pole ∈ D) (neg : H.map (-pole) ∈ D) :
    diam (H.map.symm '' (S ∩ D)) = 2 := by
  have sub : H.map.symm '' (S ∩ D) ⊆ A := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨u,hu,rfl⟩ := H.image.symm.subset hx.1
    simpa only [H.map.symm_apply_apply] using hu
  have inside (x : E) (hx : x ∈ A) (hd : H.map x ∈ D) :
      x ∈ H.map.symm '' (S ∩ D) :=
    ⟨H.map x,⟨H.image.subset (mem_image_of_mem _ hx),hd⟩, H.map.symm_apply_apply x⟩
  have upper : diam A = 2 := by
    simpa only [BingRadialSuccessor.A, mul_one] using
      (Metric.diam_sphere_eq (0 : E) (zero_le_one : (0 : ℝ) ≤ 1))
  exact le_antisymm ((diam_mono sub isBounded_sphere).trans_eq upper)
    (poles_dist ▸ dist_le_diam_of_mem (isBounded_sphere.subset sub)
      (inside pole pole_mem pos) (inside (-pole) neg_pole_mem neg))

/-- With the same two prescribed points on the initial cut, both entire
model rims attain the diameter of the unit sphere, independently of the indices. -/
theorem marked_rim_diameters (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (pos : H₀.map pole ∈ face C) (neg : H₀.map (-pole) ∈ face C) :
    diam (c₀.next.chart.map.symm '' (T c₀.next.index ∩ face C)) = 2 ∧
    diam (c₁.next.chart.map.symm '' (T l ∩ face C)) = 2 := by
  obtain ⟨first,second⟩ := linked_rim_pullbacks link
  rw [first,second]
  exact ⟨initial_rim_diameter H₀ pos neg,initial_rim_diameter H₀ pos neg⟩

/-- On this very joined pair, carrying the full trace through its overlap
costs at least two units of inverse support diameter in the first output
chart. The same floor holds on each of the two support disks. -/
theorem joined_full_trace_floor (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (pos : H₀.map pole ∈ face C) (neg : H₀.map (-pole) ∈ face C)
    {X Y K B₀ B₁ : Set E} {f : E → E}
    (j : Joined c₀.next.chart.map (face C) (T outer ∩ face C) X Y K B₀ B₁ (m₁.boundary false) f)
    (hit : ((T c₀.next.index ∩ face C) ∩ K).Nonempty)
    (trace : MapsTo f ((T c₀.next.index ∩ face C) ∩ (B₀ ∩ B₁)) (T l ∩ face C)) :
    2 ≤ diam (c₀.next.chart.map.symm '' K) ∧
    2 ≤ diam (c₀.next.chart.map.symm '' B₀) ∧
    2 ≤ diam (c₀.next.chart.map.symm '' B₁) ∧
    ∀ ε : ℝ, ε ≤ 2 → ¬ SmallPair c₀.next.chart.map ε B₀ B₁ := by
  obtain ⟨both,_⟩ := j.full_overlap_trace link.physical hit trace
  have old : T c₀.next.index ∩ face C ⊆ K := subset_union_left.trans both
  have floor : 2 ≤ diam (c₀.next.chart.map.symm '' K) := by
    rw [← (marked_rim_diameters link pos neg).1]
    exact diam_mono (image_mono old) (j.joint.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded
  obtain ⟨_,_,inner⟩ := j.windows.overlap.interior_chart
  have mid : K ⊆ B₀ ∩ B₁ := inner.trans sdiff_subset
  have left := floor.trans (diam_mono (image_mono (mid.trans inter_subset_left))
    (j.left.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded)
  have right := floor.trans (diam_mono (image_mono (mid.trans inter_subset_right))
    (j.right.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded)
  exact ⟨floor,left,right,fun _ he small => (he.trans left).not_gt small.2.1⟩

end RauzyN4.BingActualRimDiameterFloor
