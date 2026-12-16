import RauzyN4.BingMovingFaceMesh
import DifferentialGeometry.Topology.PiecewiseLinear.LinkDimension

noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingMovingFaceEdges

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingMovingFaceMesh (simplex MovingFaces)
open BingSharedFacePhysical (PhysicalWitness face)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

/-- The two-vertex faces in the existing triangulation restricted to the rim. -/
def rimEdges (K : BingMovingFaceMesh.Complex) (J : Set E) : Set (Finset E) :=
  {s | s ∈ (PiecewiseLinear.restrict K J).faces ∧ s.card = 2}

structure RimEdgeRow (φ : E → E) (s t : Finset E) : Prop where
  vertex_image : (t : Set E) = φ '' (s : Set E)
  image : φ '' simplex s = simplex t
  endpoints : ∃ a b : E, a ≠ b ∧ φ a ≠ φ b ∧
    (s : Set E) = {a,b} ∧ (t : Set E) = {φ a,φ b} ∧
    simplex s = segment ℝ a b ∧ simplex t = segment ℝ (φ a) (φ b) ∧
    ∀ r ∈ Icc (0 : ℝ) 1, φ (AffineMap.lineMap a b r) = AffineMap.lineMap (φ a) (φ b) r

structure MovingRimEdges (J L : Set E) (φ : E → E) (R Q : BingMovingFaceMesh.Complex) : Prop where
  finite_source : (rimEdges R J).Finite
  finite_target : (rimEdges Q L).Finite
  source_cover : J = ⋃ s ∈ rimEdges R J, simplex s
  target_cover : L = ⋃ t ∈ rimEdges Q L, simplex t
  matched_cover : L = ⋃ s ∈ rimEdges R J, φ '' simplex s
  row : ∀ s ∈ rimEdges R J, ∃ t ∈ rimEdges Q L, RimEdgeRow φ s t
  common_endpoints : ∀ s ∈ rimEdges R J, ∀ t ∈ rimEdges R J,
    φ '' ((s : Set E) ∩ (t : Set E)) = (φ '' (s : Set E)) ∩ (φ '' (t : Set E))
  raw_not_disk : ∀ s ∈ rimEdges R J, Disjoint J L →
    IsCompact (simplex s) ∧ (simplex s).Nonempty ∧
    IsCompact (φ '' simplex s) ∧ (φ '' simplex s).Nonempty ∧
    Disjoint (simplex s) (φ '' simplex s) ∧
    ¬ IsPreconnected (simplex s ∪ (φ '' simplex s)) ∧
    ¬ IsPLBall 2 (simplex s ∪ (φ '' simplex s))

private theorem rim_edge_cover (K : BingMovingFaceMesh.Complex) {J : Set E} (hK : K.faces.Finite)
    (space : (PiecewiseLinear.restrict K J).space = J) (hJ : IsPLSphere 1 J) :
    J = ⋃ s ∈ rimEdges K J, simplex s := by
  let D := PiecewiseLinear.restrict K J
  let _ : Finite D.faces := (hK.subset (restrict_faces_subset K J)).to_subtype
  have sphere : IsPLSphere 1 D.space := space.symm ▸ hJ
  apply Subset.antisymm
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := D.mem_space_iff.mp (space.symm.subset hx)
    obtain ⟨t,ht,hst,ht2⟩ := exists_face_superset_card_eq_of_isPLSphere D sphere hs
    have ht' : t ∈ rimEdges K J := ⟨ht,ht2⟩
    exact mem_iUnion₂.mpr ⟨t,ht',convexHull_mono (Finset.coe_subset.mpr hst) hxs⟩
  · intro x hx
    obtain ⟨s,hs,hxs⟩ := mem_iUnion₂.mp hx
    exact hs.1.2 hxs

/-- The literal restricted source and target triangulations carry the full
rim circles by nondegenerate edges. Each label on a closed edge follows
the same affine parameter in its true image edge. -/
theorem moving_rim_edges {H : E ≃ₜ E} {W J L : Set E} {φ : E → E} {τ : ℝ}
    {R Q : BingMovingFaceMesh.Complex}
    (rows : MovingFaces H W J L φ τ R Q) (hJ : IsPLSphere 1 J)
    (hφ : IsPLHomeomorphOn φ W W) (rim : φ '' J = L) : MovingRimEdges J L φ R Q := by
  classical
  have simplex_subset {s : Finset E} (hs : s ∈ R.faces) : simplex s ⊆ W :=
    (R.convexHull_subset_space hs).trans rows.source_space.subset
  have vert_subset {s : Finset E} (hs : s ∈ R.faces) : (s : Set E) ⊆ W :=
    (subset_convexHull ℝ (s : Set E)).trans (simplex_subset hs)
  have jW : J ⊆ W := by
    intro x hx
    obtain ⟨s,hs,hxs⟩ := (PiecewiseLinear.restrict R J).mem_space_iff.mp (rows.source_rim.symm.subset hx)
    exact simplex_subset hs.1 hxs
  have hJmap : IsPLHomeomorphOn φ J L := rim ▸ hφ.restrict hJ.isPolyhedron jW
  have hL : IsPLSphere 1 L := hJ.of_isPLHomeomorphOn hJmap
  have source : J = ⋃ s ∈ rimEdges R J, simplex s := rim_edge_cover R rows.finite_source rows.source_rim hJ
  have row (s : Finset E) (hs : s ∈ rimEdges R J) :
      ∃ t ∈ rimEdges Q L, RimEdgeRow φ s t := by
    have hsR : s ∈ R.faces := hs.1.1
    obtain ⟨t,ht,tv,him⟩ := rows.image_row s hsR
    have htJ : simplex t ⊆ L := him.symm.subset.trans ((image_mono hs.1.2).trans rim.subset)
    have tdef : t = s.image φ := Finset.coe_injective (tv.trans Finset.coe_image.symm)
    have hc : t.card = 2 := by
      rw [tdef,Finset.card_image_of_injOn (hφ.bijOn.injOn.mono (vert_subset hsR))]
      exact hs.2
    refine ⟨t,⟨⟨ht,htJ⟩,hc⟩,tv,him,?_⟩
    obtain ⟨a,b,hab,hsab⟩ := Finset.card_eq_two.mp hs.2
    have sv : (s : Set E) = {a,b} := by rw [hsab,Finset.coe_pair]
    have tv' : (t : Set E) = {φ a,φ b} := by rw [tv,sv,Set.image_pair]
    have ss : simplex s = segment ℝ a b := by
      change convexHull ℝ (s : Set E) = _
      rw [sv,convexHull_pair]
    have ts : simplex t = segment ℝ (φ a) (φ b) := by
      change convexHull ℝ (t : Set E) = _
      rw [tv',convexHull_pair]
    have ha := ss.symm.subset (left_mem_segment ℝ a b)
    have hb := ss.symm.subset (right_mem_segment ℝ a b)
    have hab' : φ a ≠ φ b := fun he =>
      hab (hφ.bijOn.injOn (simplex_subset hsR ha) (simplex_subset hsR hb) he)
    obtain ⟨f,hf⟩ := rows.affine_rows s hsR
    refine ⟨a,b,hab,hab',sv,tv',ss,ts,?_⟩
    intro r hr
    calc
      φ (AffineMap.lineMap a b r) = f (AffineMap.lineMap a b r) :=
        hf (ss.symm.subset (lineMap_mem_segment ℝ a b hr))
      _ = AffineMap.lineMap (f a) (f b) r := f.apply_lineMap a b r
      _ = AffineMap.lineMap (φ a) (φ b) r := by rw [← hf ha,← hf hb]
  refine {
    finite_source := rows.finite_source.subset (fun _ h => h.1.1)
    finite_target := rows.finite_target.subset (fun _ h => h.1.1)
    source_cover := source
    target_cover := rim_edge_cover Q rows.finite_target rows.target_rim hL
    matched_cover := ?_
    row := row
    common_endpoints := ?_
    raw_not_disk := ?_ }
  · calc
      L = φ '' J := rim.symm
      _ = φ '' (⋃ s ∈ rimEdges R J, simplex s) := congrArg (Set.image φ) source
      _ = ⋃ s ∈ rimEdges R J, φ '' simplex s := by simp only [Set.image_iUnion]
  · intro s hs t ht
    exact hφ.bijOn.injOn.image_inter (vert_subset hs.1.1) (vert_subset ht.1.1)
  · intro s hs hdis
    obtain ⟨t,ht,hr⟩ := row s hs
    have hcs := (isPolyhedron_convexHull_of_affineIndependent s (R.indep hs.1.1)).isCompact
    have hct : IsCompact (φ '' simplex s) := by
      rw [hr.image]
      exact (isPolyhedron_convexHull_of_affineIndependent t (Q.indep ht.1.1)).isCompact
    obtain ⟨x,hx⟩ := R.nonempty_of_mem_faces hs.1.1
    have hxs : x ∈ simplex s := subset_convexHull ℝ (s : Set E) hx
    have hxt : φ x ∈ φ '' simplex s := mem_image_of_mem φ hxs
    have separated : Disjoint (simplex s) (φ '' simplex s) :=
      hdis.mono hs.1.2 ((image_mono hs.1.2).trans rim.subset)
    have cut : (simplex s ∪ (φ '' simplex s)) ∩ (simplex s ∩ (φ '' simplex s)) = ∅ := by
      rw [separated.inter_eq,inter_empty]
    have notconn : ¬ IsPreconnected (simplex s ∪ (φ '' simplex s)) := by
      intro conn
      rcases isPreconnected_iff_subset_of_disjoint_closed.mp conn _ _ hcs.isClosed hct.isClosed
          Subset.rfl cut with h | h
      · exact Set.disjoint_left.mp separated (h (Or.inr hxt)) hxt
      · exact Set.disjoint_left.mp separated hxs (h (Or.inl hxs))
    exact ⟨hcs,⟨x,hxs⟩,hct,⟨φ x,hxt⟩,separated,notconn,
      fun disk => notconn disk.isConnected.isPreconnected⟩

theorem actual_moving_rim_edges {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T}
    {H : E ≃ₜ E} {τ : ℝ} {R Q : BingMovingFaceMesh.Complex} (p : PhysicalWitness C m₀ m₁ Outer)
    (rows : MovingFaces H (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q) :
    MovingRimEdges (S ∩ face C) (T ∩ face C) (m₁.boundary false) R Q :=
  moving_rim_edges rows p.source_circle p.face_pl (p.rim_image false)

end RauzyN4.BingMovingFaceEdges
