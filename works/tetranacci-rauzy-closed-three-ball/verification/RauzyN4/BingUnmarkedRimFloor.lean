import RauzyN4.BingActualRimDiameterFloor
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingUnmarkedRimFloor

open BingRadialSuccessor (E)
open BingInheritedChart (Chart Candidate)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFaceCandidates (rimRoot firstBudget)
open BingSharedFacePhysical (face)
open BingActualSharedFace (LinkedFace)
open BingJoinedAdjacentPatches (Joined SmallPair)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

def rimDiameter {S : Set E} (H : Chart S) (C : Bool → Set E) : ℝ :=
  diam (H.map.symm '' (S ∩ face C))

variable {T : ℕ → Set E} {H₀ : Chart (T 0)} {C : Bool → Set E}
    {c₀ : Candidate (rimRoot T H₀ C) (firstBudget H₀.map) euclideanInsideᶜ}
    {m₀ : BoundaryMatching C (T 0) (T c₀.next.index)}
    {l : ℕ} {m₁ : BoundaryMatching C (T c₀.next.index) (T l)}
    {c₁ : Candidate c₀.next (firstBudget H₀.map) euclideanInsideᶜ} {outer : ℕ}

/-- The initial physical circle has two distinct points that attain its
entire inverse diameter. Each later circle has exactly this diameter
in the chart that produced it. -/
theorem actual_rim_diameter (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer) :
    0 < rimDiameter H₀ C ∧
    diam (c₀.next.chart.map.symm '' (T c₀.next.index ∩ face C)) = rimDiameter H₀ C ∧
    diam (c₁.next.chart.map.symm '' (T l ∩ face C)) = rimDiameter H₀ C ∧
    ∃ p ∈ T 0 ∩ face C, ∃ q ∈ T 0 ∩ face C,
      p ≠ q ∧ dist (H₀.map.symm p) (H₀.map.symm q) = rimDiameter H₀ C := by
  let J := T 0 ∩ face C
  let d (z : E × E) := dist (H₀.map.symm z.1) (H₀.map.symm z.2)
  have compact : IsCompact J := link.physical.initial_circle.isPolyhedron.isCompact
  have bounded := (compact.image H₀.map.symm.continuous).isBounded
  obtain ⟨p,hp,q,hq,neq⟩ := exists_ne_mem_of_isPLSphere_one link.physical.initial_circle
  have pos : 0 < rimDiameter H₀ C :=
    (dist_pos.mpr (H₀.map.symm.injective.ne neq)).trans_le
      (dist_le_diam_of_mem bounded (mem_image_of_mem _ hp) (mem_image_of_mem _ hq))
  have cont : Continuous d := (H₀.map.symm.continuous.comp continuous_fst).dist
    (H₀.map.symm.continuous.comp continuous_snd)
  have nonempty : J.Nonempty := ⟨p,hp⟩
  obtain ⟨z,hz,maximum⟩ := (compact.prod compact).exists_isMaxOn
    (nonempty.prod nonempty) cont.continuousOn
  have realized : d z = rimDiameter H₀ C := by
    apply le_antisymm (dist_le_diam_of_mem bounded (mem_image_of_mem _ hz.1) (mem_image_of_mem _ hz.2))
    apply diam_le_of_forall_dist_le dist_nonneg
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (isMaxOn_iff.mp maximum) (x,y) ⟨hx,hy⟩
  have different : z.1 ≠ z.2 := by
    intro heq
    have zero : d z = 0 := by simp only [d,heq,dist_self]
    exact pos.ne' (realized.symm.trans zero)
  obtain ⟨first,second⟩ := BingActualRimDiameterFloor.linked_rim_pullbacks link
  exact ⟨pos,congrArg diam first,congrArg diam second,z.1,hz.1,z.2,hz.2,different,realized⟩

variable {X Y K B₀ B₁ : Set E} {f : E → E}

/-- The actual diameter of this initial cut is a simultaneous lower
bound for the inverse diameters of the joined core and both support disks. -/
theorem joined_full_trace_floor (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (j : Joined c₀.next.chart.map (face C) (T outer ∩ face C) X Y K B₀ B₁ (m₁.boundary false) f)
    (hit : ((T c₀.next.index ∩ face C) ∩ K).Nonempty)
    (trace : MapsTo f ((T c₀.next.index ∩ face C) ∩ (B₀ ∩ B₁)) (T l ∩ face C)) :
    rimDiameter H₀ C ≤ diam (c₀.next.chart.map.symm '' K) ∧
    rimDiameter H₀ C ≤ diam (c₀.next.chart.map.symm '' B₀) ∧
    rimDiameter H₀ C ≤ diam (c₀.next.chart.map.symm '' B₁) := by
  obtain ⟨both,_⟩ := j.full_overlap_trace link.physical hit trace
  have old : T c₀.next.index ∩ face C ⊆ K := subset_union_left.trans both
  have floor : rimDiameter H₀ C ≤ diam (c₀.next.chart.map.symm '' K) := by
    rw [← (actual_rim_diameter link).2.1]
    exact diam_mono (image_mono old) (j.joint.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded
  obtain ⟨_,_,inner⟩ := j.windows.overlap.interior_chart
  have mid : K ⊆ B₀ ∩ B₁ := inner.trans sdiff_subset
  exact ⟨floor,floor.trans (diam_mono (image_mono (mid.trans inter_subset_left))
    (j.left.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded),
    floor.trans (diam_mono (image_mono (mid.trans inter_subset_right))
      (j.right.patch.compact.image c₀.next.chart.map.symm.continuous).isBounded)⟩

/-- At or below this cut's threshold there is an actual point of the old
rim in the overlap whose image misses the new rim. -/
theorem small_pair_loses_trace (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    (j : Joined c₀.next.chart.map (face C) (T outer ∩ face C) X Y K B₀ B₁ (m₁.boundary false) f)
    (hit : ((T c₀.next.index ∩ face C) ∩ K).Nonempty)
    {ε : ℝ} (hε : ε ≤ rimDiameter H₀ C) (small : SmallPair c₀.next.chart.map ε B₀ B₁) :
    ∃ x ∈ (T c₀.next.index ∩ face C) ∩ (B₀ ∩ B₁), f x ∉ T l ∩ face C := by
  classical
  by_contra missing
  have trace : MapsTo f ((T c₀.next.index ∩ face C) ∩ (B₀ ∩ B₁)) (T l ∩ face C) := by
    intro x hx
    by_contra bad
    exact missing ⟨x,hx,bad⟩
  exact (hε.trans (joined_full_trace_floor link j hit trace).2.1).not_gt small.2.1

/-- In every three-dimensional successor at this budget, each closed
cell misses a point of the entire old rim. In particular the two
original cells cannot serve again, even with a different target index. -/
theorem candidate_must_split_rim (link : LinkedFace H₀ C c₀ m₀ m₁ c₁ outer)
    {ε : ℝ} (he : ε ≤ rimDiameter H₀ C) {B : Set E} (c : Candidate c₀.next ε B) :
    (∀ i, ∃ x ∈ T c₀.next.index ∩ face C, x ∉ c.cell i) ∧
      ¬ BingSharedFaceCandidates.UsesCells c C := by
  classical
  have misses (i : Fin c.count) : ¬ T c₀.next.index ∩ face C ⊆ c.cell i := by
    intro contains
    have lower := diam_mono (image_mono (f := c₀.next.chart.map.symm) contains)
      ((c.matching.ball i).isPolyhedron.isCompact.image c₀.next.chart.map.symm.continuous).isBounded
    rw [(actual_rim_diameter link).2.1] at lower
    exact (he.trans lower).not_gt (c.inverseMesh i)
  constructor
  · intro i
    by_contra! covers
    exact misses i covers
  · rintro ⟨e,rename⟩
    apply misses (e.symm false)
    rw [rename,e.apply_symm_apply]
    exact inter_subset_right.trans inter_subset_left

end RauzyN4.BingUnmarkedRimFloor
