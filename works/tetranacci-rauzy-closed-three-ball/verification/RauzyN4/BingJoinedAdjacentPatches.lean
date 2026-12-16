import RauzyN4.BingPairedSupportWindows
import RauzyN4.BingAdjacentTraceBudget

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingJoinedAdjacentPatches

open BingRadialSuccessor (E)
open BingMovingFaceMesh (MovingFaces simplex)
open BingMovingFaceEdges (rimEdges)
open BingSharedFacePhysical (PhysicalWitness face)
open BingClosedCellSuccessor (BoundaryMatching)
open BingCompactRimPatch (Model actual_model)
open BingActualRimLocalMaps (EdgeRealization)
open BingPairedSupportWindows (PairWindow)
open BingCommonSupportRealization
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- The two actual maps of disks are restrictions of one relative PL move
supported in their common core. They and their inverses match at every
point of the entire disk intersection. -/
structure Joined (H : E ≃ₜ E) (W P X Y A B₀ B₁ : Set E) (φ f : E → E) : Prop where
  windows : PairWindow W P ((X ∪ Y) ∪ φ '' (X ∪ Y)) A B₀ B₁
  joint : EdgeRealization W P (X ∪ Y) A φ f
  left : EdgeRealization W P X B₀ φ f
  right : EdgeRealization W P Y B₁ φ f
  overlap_pl : IsPLHomeomorphOn f (B₀ ∩ B₁) (B₀ ∩ B₁)
  onto : f '' (B₀ ∩ B₁) = B₀ ∩ B₁
  both_maps : ∀ z : ↥(B₀ ∩ B₁),
    (left.disk_pl.homeomorph ⟨z.val,z.property.1⟩).val =
      (right.disk_pl.homeomorph ⟨z.val,z.property.2⟩).val ∧
    (left.disk_pl.homeomorph.symm ⟨z.val,z.property.1⟩).val =
      (right.disk_pl.homeomorph.symm ⟨z.val,z.property.2⟩).val
  source_image : f '' X = φ '' X ∧ f '' Y = φ '' Y
  cost : (∀ x ∈ W, dist (f x) x ≤ diam A) ∧
    ∀ y ∈ W, dist (H.symm (Function.invFunOn f W y)) (H.symm y) ≤ diam (H.symm '' A)

theorem realize_jointly {W P X Y A B₀ B₁ : Set E} {φ : E → E}
    (m : Model W P) (H : E ≃ₜ E) (windows : PairWindow W P ((X ∪ Y) ∪ φ '' (X ∪ Y)) A B₀ B₁)
    (compact : IsCompact ((X ∪ Y) ∪ φ '' (X ∪ Y))) (hφ : IsPLHomeomorphOn φ W W)
    (fixed : EqOn φ id P) : ∃ f, Joined H W P X Y A B₀ B₁ φ f := by
  obtain ⟨f,job⟩ := BingActualRimLocalMaps.realize_patch m windows.core compact hφ fixed
  have l := extend_support m job windows.left (subset_union_left : X ⊆ X ∪ Y)
  have r := extend_support m job windows.right (subset_union_right : Y ⊆ X ∪ Y)
  obtain ⟨oo,onto,back⟩ := overlap_restrictions job.face_pl l.disk_pl r.disk_pl
    l.patch.within r.patch.within windows.overlap.disk.isPolyhedron
  exact ⟨f,windows,job,l,r,oo,onto,fun z => ⟨rfl,back z.property⟩,
    ⟨l.agrees.image_eq,r.agrees.image_eq⟩,one_update_cost job H⟩

def SmallPair (H : E ≃ₜ E) (ε : ℝ) (B₀ B₁ : Set E) : Prop :=
  diam B₀ < ε ∧ diam (H.symm '' B₀) < ε ∧ diam B₁ < ε ∧ diam (H.symm '' B₁) < ε

/-- The antecedent is an actual sample for this stage. A passing pair pays
both directions of the one simultaneous move, at the actual preimage. -/
theorem Joined.cost_lt {H : E ≃ₜ E} {W P X Y A B₀ B₁ : Set E} {φ f : E → E} {ε : ℝ}
    (j : Joined H W P X Y A B₀ B₁ φ f) (small : SmallPair H ε B₀ B₁) :
    (∀ z ∈ W, dist (f z) z < ε) ∧
      ∀ y ∈ W, dist (H.symm (Function.invFunOn f W y)) (H.symm y) < ε := by
  obtain ⟨q,hq,inner⟩ := j.windows.left.interior_chart
  have AB : A ⊆ B₀ := inner.trans sdiff_subset
  have c := j.left.patch.compact
  exact ⟨fun z hz => ((j.cost.1 z hz).trans (diam_mono AB c.isBounded)).trans_lt small.1,
    fun y hy => ((j.cost.2 y hy).trans (diam_mono (image_mono AB)
      (c.image H.symm.continuous).isBounded)).trans_lt small.2.1⟩

/-- Asking the joined local move to carry the full old trace in its overlap
would force both complete rim circles into the support core. -/
theorem Joined.full_overlap_trace {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) {H : E ≃ₜ E} {X Y A B₀ B₁ : Set E} {f : E → E}
    (j : Joined H (face C) (Outer ∩ face C) X Y A B₀ B₁ (m₁.boundary false) f)
    (hit : ((S ∩ face C) ∩ A).Nonempty)
    (trace : MapsTo f ((S ∩ face C) ∩ (B₀ ∩ B₁)) (T ∩ face C)) :
    (S ∩ face C) ∪ (T ∩ face C) ⊆ A ∧ f '' (S ∩ face C) = T ∩ face C := by
  obtain ⟨_,_,inner⟩ := j.windows.overlap.interior_chart
  have mid : A ⊆ B₀ ∩ B₁ := inner.trans sdiff_subset
  have old := entire_trace_forces_entire_rim p j.joint hit
    (fun _ hx => trace ⟨hx.1,mid hx.2⟩)
  have sourcePL := j.joint.face_pl.restrict p.source_circle.isPolyhedron inter_subset_right
  have whole := eq_of_subset_of_isPLSphere (p.source_circle.of_isPLHomeomorphOn sourcePL)
    p.target_circle (by rintro _ ⟨x,hx,rfl⟩; exact trace ⟨hx,mid (old hx)⟩)
  refine ⟨union_subset old ?_,whole⟩
  rw [← whole]
  exact (image_mono old).trans j.joint.disk_pl.image_eq.subset

def AdjacentAtMesh (H : E ≃ₜ E) (W P J L : Set E) (φ : E → E)
    (ε δ τ : ℝ) (R : BingMovingFaceMesh.Complex) : Prop :=
  ∃ (i j : ↥(rimEdges R J)) (x : E),
    i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val ∧ simplex i.val ∩ simplex j.val = {x} ∧
    (φ '' simplex i.val) ∩ (φ '' simplex j.val) = {φ x} ∧ x ∈ J ∧ φ x ∈ L ∧ φ x ≠ x ∧
    (∀ (B₀ B₁ : Set E) (f₀ f₁ : E → E),
      EdgeRealization W P (simplex i.val) B₀ φ f₀ → EdgeRealization W P (simplex j.val) B₁ φ f₁ →
        B₀ ∩ B₁ ∈ 𝓝[W] x ∧ B₀ ∩ B₁ ∈ 𝓝[W] (φ x)) ∧
    ∃ (A B₀ B₁ : Set E) (f : E → E),
      Joined H W P (simplex i.val) (simplex j.val) A B₀ B₁ φ f ∧ f x = φ x ∧
      (dist (φ x) x + τ/2 < δ → SmallPair H ε B₀ B₁)

/-- For every actual adjacent pair, the union of the two arcs and their
entire matched images lies off the fixed perimeter of this same face. -/
private theorem rim_stays_inside {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) {X : Set E} (inside : X ⊆ S ∩ face C) :
    X ∪ m₁.boundary false '' X ⊆ face C \ (Outer ∩ face C) := by
  intro y hy
  have mid : y ∈ (S ∩ face C) ∪ (T ∩ face C) :=
    hy.elim (fun h => Or.inl (inside h)) (fun h => Or.inr ((image_mono inside).trans (p.rim_image false).subset h))
  refine ⟨mid.elim And.right And.right,?_⟩
  intro ho
  have front := p.outer_frontier.symm.subset ho.1
  rw [BingSharedFacePhysical.two_cell_union] at front
  exact front.2 (mid.elim (fun h => p.interior_source h.1) (fun h => p.interior_target h.1))

/-- Choose the threshold before refining the mesh. The unconditional
existence and the conditional smallness refer to the same incomparable
supports, the same moved vertex and the same map. -/
theorem actual_joined_pair {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    (p : PhysicalWitness C m₀ m₁ Outer) (H : E ≃ₜ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {τ : ℝ} {R Q : BingMovingFaceMesh.Complex},
      MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q →
      AdjacentAtMesh H (face C) (Outer ∩ face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) ε δ τ R := by
  classical
  obtain ⟨m⟩ := actual_model p
  obtain ⟨δ,hδ,pay⟩ := BingPairedSupportWindows.small_pair_window_radius m
    p.face_disk.isPolyhedron.isCompact H hε
  refine ⟨δ,hδ,?_⟩
  intro τ R Q rows
  let φ := m₁.boundary false
  obtain ⟨i,j,x,neq,xi,xj,meet,inJ,moved⟩ := BingActualAdjacentRimEdges.actual_adjacent_rim_edges p rows
  let X := simplex i.val ∪ simplex j.val
  let K := X ∪ φ '' X
  have xi' := subset_convexHull ℝ (i.val : Set E) xi
  have xj' := subset_convexHull ℝ (j.val : Set E) xj
  have target := (p.rim_image false).subset (mem_image_of_mem φ inJ)
  have oldX : X ⊆ S ∩ face C := union_subset i.property.1.2 j.property.1.2
  have inW : K ⊆ face C \ (Outer ∩ face C) := rim_stays_inside p oldX
  have xc : IsCompact X :=
    (isPolyhedron_convexHull_of_affineIndependent _ (R.indep i.property.1.1)).isCompact.union
    (isPolyhedron_convexHull_of_affineIndependent _ (R.indep j.property.1.1)).isCompact
  have kc : IsCompact K := xc.union (xc.image_of_continuousOn
    (p.face_pl.isPiecewiseAffineOn.continuousOn.mono (oldX.trans inter_subset_right)))
  have kn : K.Nonempty := ⟨x,Or.inl (Or.inl xi')⟩
  have chosen : ∃ A B₀ B₁, PairWindow (face C) (Outer ∩ face C) K A B₀ B₁ ∧
      (dist (φ x) x + τ/2 < δ → SmallPair H ε B₀ B₁) := by
    by_cases test : dist (φ x) x + τ/2 < δ
    · obtain ⟨A,B₀,B₁,win,small⟩ := pay K kc kn inW
        ((BingAdjacentTraceBudget.two_row_diameter rows i.property.1.1 j.property.1.1 xi' xj').trans test)
      exact ⟨A,B₀,B₁,win,fun _ => small⟩
    · obtain ⟨A,B₀,B₁,win⟩ := BingPairedSupportWindows.pair_window m kc kn inW
      exact ⟨A,B₀,B₁,win,fun h => (test h).elim⟩
  obtain ⟨A,B₀,B₁,win,small⟩ := chosen
  have fixP : EqOn φ id (Outer ∩ face C) := fun z hz =>
    m₁.exterior_fixed false ⟨hz.2.1,p.outer_frontier.symm.subset hz.1⟩
  obtain ⟨f,supported⟩ := realize_jointly m H win kc p.face_pl fixP
  refine ⟨i,j,x,neq,xi,xj,meet,?_,inJ,target,moved.symm,?_,A,B₀,B₁,f,supported,
    supported.left.agrees xi',small⟩
  · rw [← rows.common_face i.val i.property.1.1 j.val j.property.1.1,meet,image_singleton]
  · intro b₀ b₁ f₀ f₁ e₀ e₁
    exact (BingActualAdjacentRimEdges.common_face_neighborhood m e₀ e₁ xi' xj').2.2

end RauzyN4.BingJoinedAdjacentPatches
