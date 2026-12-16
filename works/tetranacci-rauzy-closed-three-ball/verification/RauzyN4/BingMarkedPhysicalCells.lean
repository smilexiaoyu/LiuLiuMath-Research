import RauzyN4.BingPrescribedBisector
import RauzyN4.BingPrepaidSharedRims

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingMarkedPhysicalCells

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingNestedTerminalFlags (SolidTetrahedron actual_finite_terminal_chart)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem poly {D : Set E} (h : SolidTetrahedron D) : IsHPolytope D := by
  obtain ⟨t,hi,_,rfl⟩ := h
  exact isHPolytope_convexHull_of_affineIndependent t hi

/-- Prescribe two actual points of the very first terminal before choosing
the finite flag length. Both belong to the physical common face for every
matching in the chosen block. -/
theorem marked_terminal_block {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {p q : E} (hp : p ∈ terminal s 0) (hq : q ∈ terminal s 0) (N : ℕ) :
    ∃ (C : Bool → Set E) (d : ℝ), 0 < d ∧
      frontier (⋃ i, C i) = terminal s (N+1) ∧ IsPLBall 2 (face C) ∧
      p ∈ face C ∧ q ∈ face C ∧
      cthickening d (⋃ i : Fin (N+1), terminal s i.val) ⊆ interior (⋃ i, C i) ∧
      ∀ i j : Fin (N+1), Nonempty (BoundaryMatching C (terminal s i.val) (terminal s j.val)) := by
  classical
  obtain ⟨h,V,hpl,tet,fr,nest⟩ := actual_finite_terminal_chart ha s 0 (N+1)
  have solids (i : Fin (N+1)) : SolidTetrahedron (V i) := tet _ (by omega) (by omega)
  have out := poly (tet (N+1) (by omega) (by omega))
  have initial := tet 0 le_rfl (by omega)
  obtain ⟨v,aff,card,eq⟩ := initial
  have ball₀ : IsPLBall 3 (V 0) := eq.symm ▸ isPLBall_convexHull_of_affineIndependent v aff card
  obtain ⟨o,ho⟩ := ball₀.interior_nonempty
  have centre (i : Fin (N+1)) : o ∈ interior (V i) := by
    rcases Nat.eq_zero_or_pos i.val with hz | hz
    · simpa only [hz] using ho
    · exact nest _ _ hz (interior_subset ho)
  have contains (x : E) (hx : x ∈ terminal s 0) : h x ∈ V (N+1) := by
    have hf := (fr 0).subset (mem_image_of_mem h hx)
    exact interior_subset (nest _ _ (show 0 < N+1 by omega)
      (ball₀.isPolyhedron.isClosed.frontier_subset hf))
  obtain ⟨P,cover,hface,hpC,hqC,matching⟩ := BingPrescribedBisector.marked_window out
    (nest _ _ (show 0 < N+1 by omega) (interior_subset ho)) (contains p hp) (contains q hq)
  let C (i : Bool) := h.symm '' P i
  have whole : (⋃ i, C i) = h.symm '' V (N+1) := by
    change (⋃ i, h.symm '' P i) = _
    rw [← image_iUnion,cover]
  have common : face C = h.symm '' (P false ∩ P true) :=
    (image_inter h.symm.injective).symm
  have toSource (i : ℕ) : h.symm '' frontier (V i) = terminal s i := by
    rw [← fr i,BingPhysicalCellTransport.cancel_image]
    rfl
  have incl (i : Fin (N+1)) : V i ⊆ interior (V (N+1)) := nest _ _ i.isLt
  have each (i : Fin (N+1)) : terminal s i.val ⊆ interior (⋃ j, C j) := by
    rw [whole,← h.symm.image_interior,← toSource i]
    exact image_mono ((poly (solids i)).isCompact.isClosed.frontier_subset.trans (incl i))
  have compact : IsCompact (⋃ i : Fin (N+1), terminal s i.val) :=
    isCompact_iUnion fun i => (s i.val).selected.chosen.stage.isPLSphere.isPolyhedron.isCompact
  obtain ⟨d,hd,buffer⟩ := compact.exists_cthickening_subset_open isOpen_interior (iUnion_subset each)
  have carry (x : E) (hx : h x ∈ P false ∩ P true) : x ∈ face C := by
    rw [common]
    exact ⟨h x,hx,h.symm_apply_apply x⟩
  refine ⟨C,d,hd,?_,?_,carry p hpC,carry q hqC,buffer,?_⟩
  · rw [whole,← h.symm.image_frontier,toSource]
  · rw [common]
    exact hface.of_isPLHomeomorphOn
      (hpl.homeomorph_symm.restrict hface.isPolyhedron (subset_univ _))
  · intro i j
    obtain ⟨m⟩ := matching _ _ (poly (solids i)) (poly (solids j)) (incl i) (incl j) (centre i) (centre j)
    simpa only [toSource] using BingPhysicalCellTransport.push_matching h.symm hpl.homeomorph_symm m

/-- Assemble the prescribed three-dimensional matchings on the two real
cells, including all of their complete proper traces. -/
theorem physical_for_matches {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {N k l : ℕ} {C : Bool → Set E} {d : ℝ} (hd : 0 < d)
    (houter : frontier (⋃ i, C i) = terminal s (N+1)) (hface : IsPLBall 2 (face C))
    (hbuffer : cthickening d (⋃ i : Fin (N+1), terminal s i.val) ⊆ interior (⋃ t, C t))
    (h₁₂ : k < l) (hN : l ≤ N)
    (m₀ : BoundaryMatching C (terminal s 0) (terminal s k))
    (m₁ : BoundaryMatching C (terminal s k) (terminal s l)) :
    PhysicalWitness C m₀ m₁ (terminal s (N+1)) := by
  classical
  let block := ⋃ i : Fin (N+1), terminal s i.val
  have inBlock (i : Fin (N+1)) : terminal s i.val ⊆ block :=
    subset_iUnion (fun j : Fin (N+1) => terminal s j.val) i
  have within (i : Fin (N+1)) : terminal s i.val ⊆ interior (C false ∪ C true) := by
    rw [← two_cell_union]
    exact (inBlock i).trans ((Metric.self_subset_cthickening (δ := d) block).trans hbuffer)
  have ord := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  have inside : (⋃ i, C i) ⊆ euclideanInside :=
    BingInheritedChart.compact_inside_of_frontier_inside (isCompact_iUnion fun i => (m₀.ball i).isPolyhedron.isCompact)
      (by rw [houter]; exact ord.inside _)
  let j₀ : Fin (N+1) := ⟨0,by omega⟩
  let j₁ : Fin (N+1) := ⟨k,by omega⟩
  let j₂ : Fin (N+1) := ⟨l,by omega⟩
  have hsub : ((terminal s 0 ∪ terminal s k) ∪ terminal s l) ⊆ block :=
    union_subset (union_subset (inBlock j₀) (inBlock j₁)) (inBlock j₂)
  have full₀ := BingBisectedTerminalRims.complete_traces m₀ (s 0).selected.chosen.stage.isPLSphere
    (within j₀) (within j₁)
  have full₁ := BingBisectedTerminalRims.complete_traces m₁ (s k).selected.chosen.stage.isPLSphere
    (within j₁) (within j₂)
  obtain ⟨_,_,_,_,_,_,c₀,_,_⟩ := full₀ false
  obtain ⟨_,_,_,_,_,_,c₁,c₂,_⟩ := full₁ false
  obtain ⟨q,hq⟩ := hface
  have hface' : IsPLBall 2 (face C) := ⟨q,hq⟩
  obtain ⟨qsub,qfix⟩ := fixed_perimeter m₁ hq
  have outerSphere : IsPLSphere 2 (frontier (⋃ i, C i)) := by
    rw [houter]
    exact (s (N+1)).selected.chosen.stage.isPLSphere
  have hfacesub : face C ⊆ frontier (C false) := BingClosedCellSuccessor.shared_subset_frontier m₁ (by decide : false ≠ true)
  have faceMap := (m₁.boundary_pl false).restrict hface'.isPolyhedron hfacesub
  have eqF : m₁.boundary false '' face C = face C := m₁.face_image false true (by decide)
  have faceMap' : IsPLHomeomorphOn (m₁.boundary false) (face C) (face C) := by
    rwa [eqF] at faceMap
  have hdis : Disjoint (terminal s k ∩ face C) (terminal s l ∩ face C) := by
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (ord.separates l).right_subset_compl (ord.earlier_in_protection k l h₁₂ hx.1) hy.1
  refine {
    outer_frontier := houter
    buffer := ⟨d,hd,(Metric.cthickening_subset_of_subset d hsub).trans hbuffer⟩
    interior_initial := within j₀
    interior_source := within j₁
    interior_target := within j₂
    cell_inside := fun i => (subset_iUnion C i).trans inside
    face_disk := hface'
    initial_circle := c₀
    source_circle := c₁
    target_circle := c₂
    disjoint_rims := hdis
    initial_cap := ?_
    source_cap := ?_
    target_cap := ?_
    agrees := m₁.agree false true (by decide)
    face_pl := faceMap'
    initial_rim_image := ?_
    rim_image := ?_
    outer_circle := by rw [← houter,← full_perimeter_eq m₁ hq outerSphere]; exact hq.isPLSphere_image_stdSimplexBoundary (n := 1)
    outer_fixed_circle := ⟨q,hq,hq.isPLSphere_image_stdSimplexBoundary (n := 1),by rwa [← houter],qfix⟩ }
  · intro i
    obtain ⟨r,_,hr,_,rJ,_,_,_,_⟩ := full₀ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₀ (within j₀) i⟩
  · intro i
    obtain ⟨r,_,hr,_,rJ,_,_,_,_⟩ := full₁ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₁ (within j₁) i⟩
  · intro i
    obtain ⟨_,r,_,hr,_,rJ,_,_,_⟩ := full₁ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₁ (within j₂) i⟩
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := full₀ i
    exact h
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := full₁ i
    exact h

end RauzyN4.BingMarkedPhysicalCells
