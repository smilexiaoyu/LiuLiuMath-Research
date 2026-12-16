import RauzyN4.BingSharedFaceBound
import Mathlib.Topology.MetricSpace.HausdorffDistance

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSharedFaceGraph

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart CellMotion)
open BingSharedFacePhysical (face PhysicalWitness)
open BingSharedFaceCost (pairCost)
open BingSharedFaceBound (FaceBound)

set_option autoImplicit false
set_option Elab.async false

/-- The physical point together with its coordinates in the inherited inverse chart. -/
def chartGraph {S : Set E} (H : Chart S) (x : E) : E × E :=
  (x,H.map.symm x)

theorem chartGraph_dist {S : Set E} (H : Chart S) (x y : E) :
    dist (chartGraph H x) (chartGraph H y) =
      max (dist x y) (dist (H.map.symm x) (H.map.symm y)) := rfl

def graphDist {S : Set E} (H : Chart S) (J L : Set E) : ℝ :=
  hausdorffDist (chartGraph H '' J) (chartGraph H '' L)

/-- The strict test needs a single partner in the other rim for both distances.
Each direction may choose its own partners. An onto pairing gives an upper bound. -/
structure GraphTest {S : Set E} (H : Chart S) (J L : Set E) : Prop where
  strict_iff : ∀ ε : ℝ, 0 < ε → (graphDist H J L < ε ↔
    (∀ x ∈ J, ∃ y ∈ L, dist x y < ε ∧ dist (H.map.symm x) (H.map.symm y) < ε) ∧
    (∀ y ∈ L, ∃ x ∈ J, dist x y < ε ∧ dist (H.map.symm x) (H.map.symm y) < ε))
  pairing_lower : ∀ (f : E → E) {d : ℝ},
    f '' J = L → (∀ x ∈ J, pairCost H.map f x ≤ d) → graphDist H J L ≤ d

private theorem compact_hausdorff_lt_iff {X : Type*} [MetricSpace X] {P Q : Set X}
    (hP : IsCompact P) (hQ : IsCompact Q) (hp : P.Nonempty) (hq : Q.Nonempty) {ε : ℝ} :
    hausdorffDist P Q < ε ↔
      (∀ x ∈ P, ∃ y ∈ Q, dist x y < ε) ∧ (∀ y ∈ Q, ∃ x ∈ P, dist x y < ε) := by
  constructor
  · intro h
    have hfin := hausdorffEDist_ne_top_of_nonempty_of_bounded hp hq hP.isBounded hQ.isBounded
    exact ⟨fun _ hx => exists_dist_lt_of_hausdorffDist_lt hx h hfin,
      fun _ hy => exists_dist_lt_of_hausdorffDist_lt' hy h hfin⟩
  · rintro ⟨hPQ,hQP⟩
    obtain ⟨x,hx,hmaxP⟩ := hP.exists_isMaxOn hp (continuous_infDist_pt Q).continuousOn
    obtain ⟨y,hy,hmaxQ⟩ := hQ.exists_isMaxOn hq (continuous_infDist_pt P).continuousOn
    have dx : infDist x Q < ε := (infDist_lt_iff hq).mpr (hPQ x hx)
    have dy : infDist y P < ε := by
      obtain ⟨z,hz,hd⟩ := hQP y hy
      exact (infDist_lt_iff hp).mpr ⟨z,hz,(dist_comm _ _).trans_lt hd⟩
    have hb : hausdorffDist P Q ≤ max (infDist x Q) (infDist y P) :=
      hausdorffDist_le_of_infDist (infDist_nonneg.trans (le_max_left _ _))
        (fun u hu => ((isMaxOn_iff.mp hmaxP) u hu).trans (le_max_left _ _))
        (fun v hv => ((isMaxOn_iff.mp hmaxQ) v hv).trans (le_max_right _ _))
    exact hb.trans_lt (max_lt_iff.mpr ⟨dx,dy⟩)

theorem graph_test_of_compact {S J L : Set E} (H : Chart S)
    (hJ : IsCompact J) (hL : IsCompact L) (hj : J.Nonempty) (hl : L.Nonempty) :
    GraphTest H J L := by
  have hc : Continuous (chartGraph H) := continuous_id.prodMk H.map.symm.continuous
  constructor
  · intro ε _hε
    change hausdorffDist (chartGraph H '' J) (chartGraph H '' L) < ε ↔ _
    rw [compact_hausdorff_lt_iff (hJ.image hc) (hL.image hc) (hj.image _) (hl.image _)]
    constructor
    · rintro ⟨ho,hn⟩
      constructor
      · intro x hx
        obtain ⟨_,⟨y,hy,rfl⟩,hd⟩ := ho _ (mem_image_of_mem (chartGraph H) hx)
        rw [chartGraph_dist] at hd
        exact ⟨y,hy,max_lt_iff.mp hd⟩
      · intro y hy
        obtain ⟨_,⟨x,hx,rfl⟩,hd⟩ := hn _ (mem_image_of_mem (chartGraph H) hy)
        rw [chartGraph_dist] at hd
        exact ⟨x,hx,max_lt_iff.mp hd⟩
    · rintro ⟨ho,hn⟩
      constructor
      · rintro _ ⟨x,hx,rfl⟩
        obtain ⟨y,hy,hd⟩ := ho x hx
        exact ⟨chartGraph H y,mem_image_of_mem _ hy,(chartGraph_dist H x y).trans_lt (max_lt_iff.mpr hd)⟩
      · rintro _ ⟨y,hy,rfl⟩
        obtain ⟨x,hx,hd⟩ := hn y hy
        exact ⟨chartGraph H x,mem_image_of_mem _ hx,(chartGraph_dist H x y).trans_lt (max_lt_iff.mpr hd)⟩
  · intro f d honto hcost
    have step {x : E} (hx : x ∈ J) : dist (chartGraph H x) (chartGraph H (f x)) ≤ d := by
      rw [chartGraph_dist,dist_comm x (f x)]
      exact hcost x hx
    obtain ⟨x,hx⟩ := hj
    change hausdorffDist (chartGraph H '' J) (chartGraph H '' L) ≤ d
    refine hausdorffDist_le_of_mem_dist (dist_nonneg.trans (step hx)) ?_ ?_
    · rintro _ ⟨u,hu,rfl⟩
      exact ⟨chartGraph H (f u),mem_image_of_mem _ (honto.subset (mem_image_of_mem f hu)),step hu⟩
    · rintro _ ⟨v,hv,rfl⟩
      obtain ⟨u,hu,rfl⟩ := honto.symm.subset hv
      exact ⟨chartGraph H u,mem_image_of_mem _ hu,(dist_comm _ _).trans_le (step hu)⟩

/-- Both graph coordinates use the literal chart supplied for the old rim. -/
theorem graph_test {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (H : Chart S) (p : PhysicalWitness C m₀ m₁ Outer) :
    GraphTest H (S ∩ face C) (T ∩ face C) :=
  graph_test_of_compact H p.source_circle.isPolyhedron.isCompact p.target_circle.isPolyhedron.isCompact
    p.source_circle.nonempty p.target_circle.nonempty

/-- The simultaneous-partner threshold is a lower bound on the attained cost
of the selected map over the whole face. -/
theorem graphDist_le_face_max {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (H : Chart S) (p : PhysicalWitness C m₀ m₁ Outer) {g : CellMotion m₁} (b : FaceBound H g) :
    ∃ z ∈ face C,
      (∀ x ∈ face C, pairCost H.map (m₁.boundary false) x ≤ pairCost H.map (m₁.boundary false) z) ∧
      graphDist H (S ∩ face C) (T ∩ face C) ≤ pairCost H.map (m₁.boundary false) z := by
  obtain ⟨z,hz,hmax,_,_,_⟩ := b.attained
  exact ⟨z,hz,hmax,(graph_test H p).pairing_lower _ (p.rim_image false) (fun x hx => hmax x hx.2)⟩

end RauzyN4.BingSharedFaceGraph
