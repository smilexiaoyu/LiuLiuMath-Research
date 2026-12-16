import RauzyN4.BingActualFaceVertexCost
import RauzyN4.BingSharedFaceBound
import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage

/-! A finite pair of triangulations for the actual face map. The graph
is sampled on matched source and target simplices, with a certified
inverse-coordinate error. -/
noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingMovingFaceMesh
open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching exists_mesh_threshold)
open BingInheritedChart (Chart)
open BingSharedFacePhysical (PhysicalWitness face)
open BingActualFaceVertexCost (actual_face_vertex_cost)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

abbrev Complex := Geometry.SimplicialComplex ℝ E
abbrev simplex (s : Finset E) : Set E := convexHull ℝ (s : Set E)

def inverseCost (H : E ≃ₜ E) (φ : E → E) (x : E) := dist (H.symm x) (H.symm (φ x))

structure MovingFaces (H : E ≃ₜ E) (W J L : Set E) (φ : E → E) (τ : ℝ)
    (R Q : Complex) : Prop where
  finite_source : R.faces.Finite
  finite_target : Q.faces.Finite
  source_space : R.space = W
  target_space : Q.space = W
  source_rim : (restrict R J).space = J
  target_rim : (restrict Q L).space = L
  affine_rows : ∀ s ∈ R.faces, ∃ a : E →ᵃ[ℝ] E, EqOn φ a (simplex s)
  physical_peak : ∃ v ∈ R.vertices, v ∈ W ∧ ∀ x ∈ W, dist (φ x) x ≤ dist (φ v) v
  vertex_interpolation : EqOn (simplicialMap R φ) φ W
  image_row : ∀ s ∈ R.faces, ∃ t ∈ Q.faces,
    (t : Set E) = φ '' (s : Set E) ∧ φ '' simplex s = simplex t
  all_target_rows : ∀ t ∈ Q.faces, ∃ s ∈ R.faces, (t : Set E) = φ '' (s : Set E)
  row_homeomorph : ∀ s ∈ R.faces, IsPLHomeomorphOn (simplicialMap R φ) (simplex s) (φ '' simplex s)
  common_face : ∀ s ∈ R.faces, ∀ t ∈ R.faces,
    φ '' (simplex s ∩ simplex t) = (φ '' simplex s) ∩ (φ '' simplex t)
  complete_rim_pieces : ∀ s ∈ R.faces, φ '' (J ∩ simplex s) = L ∩ (φ '' simplex s)
  small : ∀ s ∈ R.faces, diam (simplex s) < τ/4 ∧ diam (H.symm '' simplex s) < τ/4 ∧
    diam (φ '' simplex s) < τ/4 ∧ diam (H.symm '' (φ '' simplex s)) < τ/4

/-- The mesh is chosen in the inherited inverse coordinates even when
the inherited chart has no piecewise-affine regularity. The two actual
closed pieces can move to different positions. -/
theorem produce_moving_faces {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m : BoundaryMatching C S T} (H : Chart S)
    (p : PhysicalWitness C m₀ m Outer) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R Q : Complex, MovingFaces H.map (face C) (S ∩ face C) (T ∩ face C) (m.boundary false) τ R Q := by
  classical
  let W := face C
  let J := S ∩ W
  let L := T ∩ W
  let φ := m.boundary false
  have hφ : IsPLHomeomorphOn φ W W := p.face_pl
  have hJ : IsPolyhedron J := p.source_circle.isPolyhedron
  have hJW : J ⊆ W := inter_subset_right
  have Wcompact : IsCompact W := p.face_disk.isPolyhedron.isCompact
  obtain ⟨K,finK,_,hKW,affK,⟨v,hv,hvW,hvPeak⟩,_⟩ := (actual_face_vertex_cost p).subdivision
  let _ : Finite K.faces := finK.to_subtype
  obtain ⟨B,subB,finB,align⟩ := exists_isSubdivision_restrict_space K hJ (hJW.trans hKW.symm.subset)
  let _ : Finite B.faces := finB.to_subtype
  obtain ⟨η,hη,pay⟩ := exists_mesh_threshold H.map Wcompact (ε := τ/4) (δ := τ/4) (by positivity) (by positivity)
  have cont : UniformContinuousOn φ W := Wcompact.uniformContinuousOn_of_continuous hφ.isPiecewiseAffineOn.continuousOn
  obtain ⟨ρ,hρ,control⟩ := Metric.uniformContinuousOn_iff.mp cont (η/2) (by positivity)
  obtain ⟨n,hn⟩ := (finB.image (fun s : Finset E => s.card)).bddAbove
  have card (s : Finset E) (hs : s ∈ B.faces) : s.card ≤ n+1 :=
    (hn (mem_image_of_mem _ hs)).trans (Nat.le_succ _)
  obtain ⟨R,subR,finR,_,mesh⟩ := exists_isSubdivision_diam_lt B card (lt_min hη hρ)
  let _ : Finite R.faces := finR.to_subtype
  have sub := subR.trans subB
  have hRW : R.space = W := sub.space_eq.trans hKW
  have keep : v ∈ R.vertices := by
    have cell : ({v} : Finset E) ∈ K.faces := hv
    have point : v ∈ convexHull ℝ (({v} : Finset E) : Set E) :=
      subset_convexHull ℝ _ (by simp)
    obtain ⟨s,hs,_⟩ := mem_iUnion₂.mp ((sub.convexHull_eq_biUnion cell).subset point)
    obtain ⟨z,hz⟩ := R.nonempty_of_mem_faces hs.1
    have one : simplex s ⊆ ({v} : Set E) := by
      simpa only [Finset.coe_singleton,convexHull_singleton] using hs.2
    have eq : z = v := one (subset_convexHull ℝ _ hz)
    exact eq ▸ R.down_closed hs.1 (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z)
  have hRim : (restrict R J).space = J := by
    have r := (subR.restrict (restrict B J) (restrict_faces_subset B J)).space_eq
    rwa [align] at r
  have aff (s : Finset E) (hs : s ∈ R.faces) : ∃ a : E →ᵃ[ℝ] E, EqOn φ a (simplex s) := by
    obtain ⟨t,ht,st⟩ := sub.exists_face_subset hs
    obtain ⟨a,ha⟩ := affK t ht
    exact ⟨a,ha.mono st⟩
  have hσ {s : Finset E} (hs : s ∈ R.faces) : simplex s ⊆ W :=
    (R.convexHull_subset_space hs).trans hRW.subset
  have inj : InjOn φ R.space := hφ.bijOn.injOn.mono hRW.subset
  obtain ⟨Q,finQ,hQ,rows,_⟩ := exists_simplicialComplex_image_of_affineOn_faces R aff inj
  have hQW : Q.space = W := by rw [hQ,hRW,hφ.image_eq]
  have imageSimplex {s : Finset E} (hs : s ∈ R.faces) : φ '' simplex s = simplex (s.image φ) := by
    obtain ⟨a,ha⟩ := aff s hs
    have v := (ha.mono (subset_convexHull ℝ (s : Set E))).image_eq
    change φ '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image φ : Finset E) : Set E)
    rw [ha.image_eq,a.image_convexHull,Finset.coe_image,v]
  have same : EqOn (simplicialMap R φ) φ W :=
    (simplicialMap_eq_of_forall_affineOn R φ aff).mono hRW.symm.subset
  have coversNew : (restrict Q L).space = L := by
    apply Subset.antisymm ?_ ?_
    · intro x hx
      obtain ⟨s,hs,hx⟩ := (restrict Q L).mem_space_iff.mp hx
      exact hs.2 hx
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := (p.rim_image false).symm.subset hy
      obtain ⟨s,hs,hxs⟩ := (restrict R J).mem_space_iff.mp (hRim.symm.subset hx)
      have hQface := (rows (s.image φ)).2 ⟨s,hs.1,rfl⟩
      have htarget : simplex (s.image φ) ⊆ L :=
        (imageSimplex hs.1).symm.subset.trans ((image_mono hs.2).trans (p.rim_image false).subset)
      exact (restrict Q L).mem_space_iff.mpr
        ⟨s.image φ,⟨hQface,htarget⟩,(imageSimplex hs.1).subset (mem_image_of_mem φ hxs)⟩
  refine ⟨R,Q,{
    finite_source := finR
    finite_target := finQ
    source_space := hRW
    target_space := hQW
    source_rim := hRim
    target_rim := coversNew
    affine_rows := aff
    physical_peak := ⟨v,keep,hvW,hvPeak⟩
    vertex_interpolation := same
    image_row := fun s hs => ⟨s.image φ,(rows _).2 ⟨s,hs,rfl⟩,Finset.coe_image,imageSimplex hs⟩
    all_target_rows := ?_
    row_homeomorph := fun s hs => (hφ.restrict (isPolyhedron_convexHull_of_affineIndependent s (R.indep hs))
      (hσ hs)).congr (same.mono (hσ hs))
    common_face := fun _ hs _ ht => hφ.bijOn.injOn.image_inter (hσ hs) (hσ ht)
    complete_rim_pieces := ?_
    small := ?_ }⟩
  · intro t ht
    obtain ⟨s,hs,rfl⟩ := (rows t).1 ht
    exact ⟨s,hs,Finset.coe_image⟩
  · intro s hs
    exact (hφ.bijOn.injOn.image_inter hJW (hσ hs)).trans (congrArg (fun X => X ∩ (φ '' simplex s)) (p.rim_image false))
  · intro s hs
    have within := hσ hs
    have d := mesh s hs
    have nd : diam (φ '' simplex s) ≤ η/2 := by
      apply diam_le_of_forall_dist_le (by positivity)
      rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
      exact (control x (within hx) y (within hy)
        ((dist_le_diam_of_mem (Wcompact.isBounded.subset within) hx hy).trans_lt
          (d.trans_le (min_le_right _ _)))).le
    have dest := (image_mono (f := φ) within).trans hφ.image_eq.subset
    exact ⟨(pay _ within (d.trans_le (min_le_left _ _))).1,(pay _ within (d.trans_le (min_le_left _ _))).2,
      pay _ dest (nd.trans_lt (half_lt_self hη))⟩

/-- On each simplex every inverse displacement differs from its value
at a vertex by less than half the requested error. -/
theorem inverse_sampling {H : E ≃ₜ E} {W J L : Set E} {φ : E → E} {τ : ℝ} {R Q : Complex}
    (rows : MovingFaces H W J L φ τ R Q) (hne : W.Nonempty) (hW : IsCompact W)
    (hφ : MapsTo φ W W) :
    ∃ v ∈ R.vertices, v ∈ W ∧
      (∀ u ∈ R.vertices, inverseCost H φ u ≤ inverseCost H φ v) ∧
      (∀ x ∈ W, inverseCost H φ x < inverseCost H φ v + τ/2) := by
  classical
  obtain ⟨x,hx⟩ := hne
  obtain ⟨s,hs,_⟩ := R.mem_space_iff.mp (rows.source_space.symm.subset hx)
  have vertex {a : Finset E} (ha : a ∈ R.faces) {w : E} (hw : w ∈ a) : w ∈ R.vertices :=
    R.down_closed ha (Finset.singleton_subset_iff.mpr hw) (Finset.singleton_nonempty w)
  obtain ⟨z,hz⟩ := R.nonempty_of_mem_faces hs
  have fin : R.vertices.Finite := Set.Finite.preimage Finset.singleton_injective.injOn rows.finite_source
  obtain ⟨v,hv,bound⟩ := Set.exists_max_image R.vertices (inverseCost H φ) fin ⟨z,vertex hs hz⟩
  refine ⟨v,hv,rows.source_space.subset (R.vertices_subset_space hv),bound,?_⟩
  intro y hy
  obtain ⟨a,ha,hya⟩ := R.mem_space_iff.mp (rows.source_space.symm.subset hy)
  obtain ⟨w,hw⟩ := R.nonempty_of_mem_faces ha
  have hwa : w ∈ simplex a := subset_convexHull ℝ (a : Set E) hw
  have within := (R.convexHull_subset_space ha).trans rows.source_space.subset
  have compact := (hW.image H.symm.continuous).isBounded
  have old := (dist_le_diam_of_mem (compact.subset (image_mono within))
    (mem_image_of_mem H.symm hya) (mem_image_of_mem H.symm hwa)).trans_lt (rows.small a ha).2.1
  have dest : φ '' simplex a ⊆ W := (image_mono within).trans (mapsTo_iff_image_subset.mp hφ)
  have new := (dist_le_diam_of_mem (compact.subset (image_mono dest))
    (mem_image_of_mem H.symm (mem_image_of_mem φ hya))
    (mem_image_of_mem H.symm (mem_image_of_mem φ hwa))).trans_lt (rows.small a ha).2.2.2
  have b := bound w (vertex ha hw)
  dsimp only [inverseCost] at b ⊢
  linarith [dist_triangle (H.symm y) (H.symm w) (H.symm (φ y)),
    dist_triangle_right (H.symm w) (H.symm (φ y)) (H.symm (φ w))]

/-- An old rim represented by a whole subcomplex cannot move to a
disjoint new rim if its closed labelled simplex carriers are all preserved.
The argument allows nontrivial maps along their mutual boundaries. -/
theorem aligned_invariant_rows_impossible {H : E ≃ₜ E} {W J L : Set E} {φ : E → E}
    {τ : ℝ} {R Q : Complex} (rows : MovingFaces H W J L φ τ R Q)
    (hj : J.Nonempty) (hdis : Disjoint J L) {g : E → E} (rim : g '' J = L) :
    ¬ ∀ s ∈ (restrict R J).faces, MapsTo g (simplex s) (simplex s) := by
  rintro fixed
  obtain ⟨x,hx⟩ := hj
  obtain ⟨s,hs,hxs⟩ := (restrict R J).mem_space_iff.mp (rows.source_rim.symm.subset hx)
  exact Set.disjoint_left.mp hdis (hs.2 (fixed s hs hxs)) (rim.subset (mem_image_of_mem _ hx))

end RauzyN4.BingMovingFaceMesh
