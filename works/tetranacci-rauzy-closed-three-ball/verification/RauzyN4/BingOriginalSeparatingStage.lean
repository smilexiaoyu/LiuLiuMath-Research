import RauzyN4.BingOriginalSphereRetraction
import RauzyN4.BingSidePLSphereApproximation
import Mathlib.Topology.Homotopy.Basic

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOriginalSeparatingStage
open BingOriginalSphereRetraction R148ActualEuclideanBoundarySphere

theorem anchor_gap {a : E} (ha : a ∈ euclideanInside) :
    0 < infDist a (range e) ∧ ∀ q : S2, infDist a (range e) ≤ dist (e q) a := by
  have hclosed := (isCompact_range boundaryEmbedding.continuous).isClosed
  have ha' : a ∉ range e := boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  let : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  refine ⟨(hclosed.notMem_iff_infDist_pos (range_nonempty _)).mp ha',?_⟩
  intro q
  rw [dist_comm]
  exact infDist_le_dist_of_mem (mem_range_self q)

/-- A single actual inside PL sphere separates the entire original boundary
from the prescribed point, and its retraction homotopy avoids that point. -/
structure SeparatingStage (a : E) (ε : ℝ) extends Stage ε where
  anchor_inside : a ∈ euclideanInside
  separates : Separates P.space (range e) {a}
  avoids : ∀ x : P.space, ∀ y ∈ segment ℝ x.val
    (e (toStage.label x)), y ≠ a

theorem SeparatingStage.anchor_out {a : E} {ε : ℝ} (s : SeparatingStage a ε) : a ∉ s.P.space :=
  s.separates.right_subset_compl (mem_singleton a)

theorem SeparatingStage.component_inside {a : E} {ε : ℝ} (s : SeparatingStage a ε) :
    connectedComponentIn s.P.spaceᶜ a ⊆ euclideanInside := by
  have avoid : connectedComponentIn s.P.spaceᶜ a ⊆ (range e)ᶜ := by
    intro x hx hxB
    exact s.separates.symm.not_mem_connectedComponentIn (mem_singleton a) hxB hx
  have h : connectedComponentIn s.P.spaceᶜ a ⊆ connectedComponentIn (range e)ᶜ a :=
    isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn s.anchor_out) avoid
  rwa [boundaryEmbedding_range,connectedComponentIn_eq_inside s.anchor_inside] at h

theorem SeparatingStage.bounded {a : E} {ε : ℝ} (s : SeparatingStage a ε) :
    Bornology.IsBounded (connectedComponentIn s.P.spaceᶜ a) := by
  have h := s.component_inside
  rw [euclideanInside_eq_interior] at h
  exact euclideanTile_isCompact.isBounded.subset (h.trans interior_subset)

def SeparatingStage.physical {a : E} {ε : ℝ} (s : SeparatingStage a ε) :
    C(s.P.space, ↥({a}ᶜ : Set E)) :=
  ⟨fun x => ⟨x.val,s.avoids x _ (left_mem_segment ℝ _ _)⟩,
    continuous_subtype_val.subtype_mk _⟩

def SeparatingStage.projected {a : E} {ε : ℝ} (s : SeparatingStage a ε) :
    C(s.P.space, ↥({a}ᶜ : Set E)) :=
  ⟨fun x => ⟨e (s.toStage.label x),s.avoids x _ (right_mem_segment ℝ _ _)⟩,
    (boundaryEmbedding.continuous.comp s.toStage.label.continuous).subtype_mk _⟩

def SeparatingStage.puncturedHomotopy {a : E} {ε : ℝ} (s : SeparatingStage a ε) :
    s.physical.Homotopy s.projected where
  toFun z := ⟨AffineMap.lineMap z.2.val (e (s.toStage.label z.2)) (z.1 : ℝ),
    s.avoids z.2 _ (lineMap_mem_segment _ _ _ z.1.property)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    simp only [AffineMap.lineMap_apply_module]
    fun_prop
  map_zero_left x := by apply Subtype.ext; exact AffineMap.lineMap_apply_zero _ _
  map_one_left x := by apply Subtype.ext; exact AffineMap.lineMap_apply_one _ _

/-- Fix a retraction first. Require any open neighborhood of the original
sphere and any two-sided approximation tolerance. The separating-sphere
theorem is invoked with the literal singleton of the original anchor. -/
theorem separating_stage_in_neighborhood {a : E} (ha : a ∈ euclideanInside)
    {ε η : ℝ} (N : Neighborhood ε) (hε : 0 < ε) (hη : 0 < η)
    (O : Set E) (hOo : IsOpen O) (hBO : range e ⊆ O) :
    ∃ s : SeparatingStage a ε, s.toStage.toNeighborhood = N ∧ s.P.space ⊆ O ∧
      (∀ x ∈ s.P.space, ∃ q : S2, dist x (e q) < η) ∧
      ∀ q : S2, ∃ x ∈ s.P.space, dist (e q) x < η := by
  classical
  let : SimplyConnectedSpace S2 := sphereTwoSimplyConnectedSpace
  have ha' : a ∈ (range e)ᶜ := boundaryEmbedding_range.symm ▸ actualComplementPair.left_subset_compl ha
  have hcomponent : connectedComponentIn (range e)ᶜ a = euclideanInside := by
    rw [boundaryEmbedding_range,connectedComponentIn_eq_inside ha]
  let t := min ε η
  have ht : 0 < t := lt_min hε hη
  let d := infDist a (range e)
  obtain ⟨hd,hbound⟩ := anchor_gap ha
  let V : Set N.U := {x | dist (x : E) (e (N.param x)) < d}
  have hoV : IsOpen V := isOpen_lt
    (continuous_subtype_val.dist (boundaryEmbedding.continuous.comp N.param.continuous)) continuous_const
  have hBV : range e ⊆ Subtype.val '' V := by
    rintro _ ⟨q,rfl⟩
    let x : N.U := ⟨e q,N.boundary_subset (mem_range_self q)⟩
    refine ⟨x,?_,rfl⟩
    change dist (e q) (e (N.param x)) < d
    rw [show N.param x = q from N.fixed q,dist_self]
    exact hd
  obtain ⟨F,hF,hnear⟩ := BingSphereSidePush.exists_sphere_map_into_component
    boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
    OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling ht
  have hFi : range F ⊆ euclideanInside := hcomponent ▸ hF
  obtain ⟨b,hb⟩ := (isConnected_range F.continuous).nonempty
  obtain ⟨γ,hγ⟩ := euclideanInside_isPathConnected.joinedIn a ha b (hFi hb)
  let K : Set E := range γ ∪ range F
  have hKc : IsCompact K := (isCompact_range γ.continuous).union (isCompact_range F.continuous)
  have hKcn : IsConnected K := IsConnected.union ⟨b,⟨1,γ.target⟩,hb⟩
    (isConnected_range γ.continuous) (isConnected_range F.continuous)
  have haK : a ∈ K := Or.inl ⟨0,γ.source⟩
  have hKin : K ⊆ euclideanInside := union_subset (by rintro _ ⟨t,rfl⟩; exact hγ t) hFi
  let W := ((O ∩ thickening t (range e)) ∩ (Subtype.val '' V)) \ K
  have hWo : IsOpen W := ((hOo.inter isOpen_thickening).inter
    (N.openU.isOpenMap_subtype_val V hoV)).sdiff hKc.isClosed
  have hBW : range e ⊆ W := by
    intro x hx
    refine ⟨⟨⟨hBO hx,self_subset_thickening ht _ hx⟩,hBV hx⟩,?_⟩
    intro hxK
    exact actualComplementPair.left_subset_compl (hKin hxK) (boundaryEmbedding_range.subset hx)
  obtain ⟨P,hfin,_,_,_,_,hPW,hsep,hPL⟩ :=
    BingSidePLSphereApproximation.exists_side_separating_PL_sphere_from_compact_set
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding a ha'
      OriginalComplementOneULCCertified.boundary_embedding_small_circle_filling
      isCompact_singleton isConnected_singleton (singleton_subset_iff.mpr (mem_connectedComponentIn ha'))
      hWo hBW
  have hPV (x : P.space) : x.val ∈ Subtype.val '' V := (hPW x.property).2.1.2
  have hPU : P.space ⊆ N.U := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := hPV ⟨x,hx⟩
    exact y.property
  have hsafe (x : P.space) : dist x.val (e (N.param ⟨x.val,hPU x.property⟩)) < d := by
    obtain ⟨y,hy,hxy⟩ := hPV x
    have he : (⟨x.val,hPU x.property⟩ : N.U) = y := Subtype.ext hxy.symm
    change dist y.val (e (N.param y)) < d at hy
    calc
      dist x.val (e (N.param ⟨x.val,hPU x.property⟩)) = dist y.val (e (N.param y)) :=
        congrArg₂ dist hxy.symm (congrArg (fun z : N.U => e (N.param z)) he)
      _ < d := hy
  have hKavoid : K ⊆ P.spaceᶜ := fun x hxK hxP => (hPW hxP).2.2 hxK
  have hsepF : Separates P.space (range e) (range F) := by
    obtain ⟨A,B,hA,hB,hab,hcov,heA,haB⟩ := hsep
    have hKB := hKcn.isPreconnected.subset_right_of_subset_union hA hB hab
      (hKavoid.trans hcov.symm.subset) ⟨a,haK,haB (mem_singleton a)⟩
    exact ⟨A,B,hA,hB,hab,hcov,heA,fun x hx => hKB (Or.inr hx)⟩
  have forward (x : E) (hx : x ∈ P.space) : ∃ q : S2, dist x (e q) < t := by
    obtain ⟨_,⟨q,rfl⟩,h⟩ := mem_thickening_iff.mp (hPW hx).2.1.1.2
    exact ⟨q,h⟩
  have back (q : S2) : ∃ x ∈ P.space, dist (e q) x < t := by
    obtain ⟨x,hx,hseg⟩ := hsepF.inter_nonempty_of_isPreconnected
      (convex_segment (𝕜 := ℝ) (e q) (F q)).isPreconnected
      ⟨e q,mem_range_self q,left_mem_segment ℝ _ _⟩
      ⟨F q,mem_range_self q,right_mem_segment ℝ _ _⟩
    refine ⟨x,hx,?_⟩
    rw [dist_comm]
    exact (mem_closedBall.mp (segment_subset_closedBall_left (e q) (F q) hseg)).trans_lt
      ((dist_comm _ _).trans_lt (hnear q))
  let s : Stage ε := {
    toNeighborhood := N, P := P, finite_faces := hfin, pl_sphere := hPL
    inside := fun x hx => hcomponent ▸ (hPW hx).1, sphere_subset := hPU
    sphere_near := by
      intro x hx
      obtain ⟨q,hq⟩ := forward x hx
      exact ⟨q,hq.trans_le (min_le_left _ _)⟩
    boundary_near := by
      intro q
      obtain ⟨x,hx,h⟩ := back q
      exact ⟨x,hx,h.trans_le (min_le_left _ _)⟩
  }
  have avoid (x : P.space) (y : E) (hy : y ∈ segment ℝ x.val (e (s.label x))) : y ≠ a := by
    rintro rfl
    have h := mem_closedBall.mp (segment_subset_closedBall_right _ _ hy)
    have h' := (dist_comm _ _).trans_le h
    exact (not_lt_of_ge (hbound (s.label x))) (h'.trans_lt (hsafe x))
  let result : SeparatingStage a ε := ⟨s,ha,hsep,avoid⟩
  refine ⟨result,rfl,(fun x hx => (hPW hx).2.1.1.1),?_,?_⟩
  · intro x hx
    obtain ⟨q,hq⟩ := forward x hx
    exact ⟨q,hq.trans_le (min_le_right _ _)⟩
  · intro q
    obtain ⟨x,hx,h⟩ := back q
    exact ⟨x,hx,h.trans_le (min_le_right _ _)⟩

theorem exists_separating_stage (a : E) (ha : a ∈ euclideanInside) {ε : ℝ} (hε : 0 < ε) :
    Nonempty (SeparatingStage a ε) := by
  obtain ⟨N⟩ := small_neighborhood hε
  obtain ⟨s,_,_,_,_⟩ := separating_stage_in_neighborhood ha N hε hε univ isOpen_univ (subset_univ _)
  exact ⟨s⟩

end RauzyN4.BingOriginalSeparatingStage
