import RauzyN4.BingMovingFaceEdges
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition

noncomputable section

open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingMarkedRimVertices

open BingRadialSuccessor (E)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (Chart)
open BingSharedFacePhysical (PhysicalWitness face)
open BingMovingFaceMesh (MovingFaces simplex produce_moving_faces)
open BingMovingFaceEdges (rimEdges)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

private theorem singleton_polyhedron (x : E) : IsPolyhedron ({x} : Set E) := by
  classical
  let _ : Subsingleton {u // u ∈ ({x} : Finset E)} :=
    ⟨fun a b => Subtype.ext ((Finset.mem_singleton.mp a.2).trans
      (Finset.mem_singleton.mp b.2).symm)⟩
  have h := isPolyhedron_convexHull_of_affineIndependent ({x} : Finset E)
    (affineIndependent_of_subsingleton ℝ _)
  rwa [Finset.coe_singleton, convexHull_singleton] at h

private theorem singleton_face_of_cover (R : BingMovingFaceMesh.Complex) {x : E}
    (cover : {x} = ⋃ s ∈ {t ∈ R.faces | simplex t ⊆ ({x} : Set E)}, simplex s) :
    ({x} : Finset E) ∈ R.faces := by
  classical
  obtain ⟨s, ⟨hs, hsx⟩, -⟩ := mem_iUnion₂.mp (cover.subset (mem_singleton x))
  obtain ⟨z, hz⟩ := R.nonempty_of_mem_faces hs
  have eq : z = x := hsx (subset_convexHull ℝ (s : Set E) hz)
  exact eq ▸ R.down_closed hs (Finset.singleton_subset_iff.mpr hz) (Finset.singleton_nonempty z)

/-- The given old rim marks and their exact images are vertices of the
two triangulations for the same physical matching. -/
theorem produce_marked_moving_faces {C : Bool → Set E} {S₀ S T Outer : Set E}
    {m₀ : BoundaryMatching C S₀ S} {m₁ : BoundaryMatching C S T} (H : Chart S)
    (p : PhysicalWitness C m₀ m₁ Outer) {τ : ℝ} (hτ : 0 < τ)
    (M : Finset E) (hM : (M : Set E) ⊆ S ∩ face C) :
    ∃ R Q : BingMovingFaceMesh.Complex,
      MovingFaces H.map (face C) (S ∩ face C) (T ∩ face C) (m₁.boundary false) τ R Q ∧
      ∀ x ∈ M, x ∈ (PiecewiseLinear.restrict R (S ∩ face C)).vertices ∧
        m₁.boundary false x ∈ (PiecewiseLinear.restrict Q (T ∩ face C)).vertices := by
  classical
  let W := face C
  let J := S ∩ W
  let L := T ∩ W
  let φ := m₁.boundary false
  have hφ : IsPLHomeomorphOn φ W W := p.face_pl
  have rim : φ '' J = L := p.rim_image false
  obtain ⟨A, _, base⟩ := produce_moving_faces H p hτ
  let _ : Finite A.faces := base.finite_source.to_subtype
  have point_in_space (i : M) : ({(i : E)} : Set E) ⊆ A.space :=
    singleton_subset_iff.mpr (base.source_space.symm.subset (hM i.property).2)
  obtain ⟨R, sub, finR, marked⟩ := exists_isSubdivision_subcomplexes A
    (fun i : M => ({(i : E)} : Set E)) (fun i => singleton_polyhedron (i : E)) point_in_space
  let _ : Finite R.faces := finR.to_subtype
  have hRW : R.space = W := sub.space_eq.trans base.source_space
  have hRim : (PiecewiseLinear.restrict R J).space = J := by
    have r := (sub.restrict (PiecewiseLinear.restrict A J) (restrict_faces_subset A J)).space_eq
    rwa [base.source_rim] at r
  have aff (s : Finset E) (hs : s ∈ R.faces) : ∃ a : E →ᵃ[ℝ] E, EqOn φ a (simplex s) := by
    obtain ⟨t, ht, st⟩ := sub.exists_face_subset hs
    obtain ⟨a, ha⟩ := base.affine_rows t ht
    exact ⟨a, ha.mono st⟩
  have within {s : Finset E} (hs : s ∈ R.faces) : simplex s ⊆ W :=
    (R.convexHull_subset_space hs).trans hRW.subset
  have inj : InjOn φ R.space := hφ.bijOn.injOn.mono hRW.subset
  obtain ⟨Q, finQ, hQ, rows, _⟩ := exists_simplicialComplex_image_of_affineOn_faces R aff inj
  have hQW : Q.space = W := by rw [hQ, hRW, hφ.image_eq]
  have imageSimplex {s : Finset E} (hs : s ∈ R.faces) : φ '' simplex s = simplex (s.image φ) := by
    obtain ⟨a, ha⟩ := aff s hs
    have eq := (ha.mono (subset_convexHull ℝ (s : Set E))).image_eq
    change φ '' convexHull ℝ (s : Set E) = convexHull ℝ ((s.image φ : Finset E) : Set E)
    rw [ha.image_eq, a.image_convexHull, Finset.coe_image, eq]
  have same : EqOn (simplicialMap R φ) φ W :=
    (simplicialMap_eq_of_forall_affineOn R φ aff).mono hRW.symm.subset
  have hQRim : (PiecewiseLinear.restrict Q L).space = L := by
    apply Subset.antisymm (restrict_space_subset Q L)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := rim.symm.subset hy
    obtain ⟨s, hs, hxs⟩ := (PiecewiseLinear.restrict R J).mem_space_iff.mp (hRim.symm.subset hx)
    have hsQ := (rows (s.image φ)).mpr ⟨s, hs.1, rfl⟩
    have htarget : simplex (s.image φ) ⊆ L :=
      (imageSimplex hs.1).symm.subset.trans ((image_mono hs.2).trans rim.subset)
    exact (PiecewiseLinear.restrict Q L).mem_space_iff.mpr
      ⟨s.image φ, ⟨hsQ, htarget⟩, (imageSimplex hs.1).subset (mem_image_of_mem φ hxs)⟩
  obtain ⟨v, hv, hvW, peak⟩ := base.physical_peak
  have keep : v ∈ R.vertices := by
    have cell : ({v} : Finset E) ∈ A.faces := hv
    apply singleton_face_of_cover R
    simpa only [Finset.coe_singleton, convexHull_singleton] using sub.convexHull_eq_biUnion cell
  refine ⟨R, Q, {
    finite_source := finR
    finite_target := finQ
    source_space := hRW
    target_space := hQW
    source_rim := hRim
    target_rim := hQRim
    affine_rows := aff
    physical_peak := ⟨v, keep, hvW, peak⟩
    vertex_interpolation := same
    image_row := fun s hs => ⟨s.image φ, (rows _).mpr ⟨s, hs, rfl⟩, Finset.coe_image, imageSimplex hs⟩
    all_target_rows := ?_
    row_homeomorph := fun s hs => (hφ.restrict (isPolyhedron_convexHull_of_affineIndependent s (R.indep hs))
      (within hs)).congr (same.mono (within hs))
    common_face := fun _ hs _ ht => hφ.bijOn.injOn.image_inter (within hs) (within ht)
    complete_rim_pieces := ?_
    small := ?_ }, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := (rows t).mp ht
    exact ⟨s, hs, Finset.coe_image⟩
  · intro s hs
    exact (hφ.bijOn.injOn.image_inter inter_subset_right (within hs)).trans
      (congrArg (fun X => X ∩ (φ '' simplex s)) rim)
  · intro s hs
    obtain ⟨t, ht, st⟩ := sub.exists_face_subset hs
    have hW := p.face_disk.isPolyhedron.isCompact
    have hH := (hW.image H.map.symm.continuous).isBounded
    have old : simplex t ⊆ W := (A.convexHull_subset_space ht).trans base.source_space.subset
    have img : φ '' simplex t ⊆ W := (image_mono old).trans hφ.image_eq.subset
    obtain ⟨d₁, d₂, d₃, d₄⟩ := base.small t ht
    exact ⟨(diam_mono st (hW.isBounded.subset old)).trans_lt d₁,
      (diam_mono (image_mono st) (hH.subset (image_mono old))).trans_lt d₂,
      (diam_mono (image_mono st) (hW.isBounded.subset img)).trans_lt d₃,
      (diam_mono (image_mono (image_mono st)) (hH.subset (image_mono img))).trans_lt d₄⟩
  · intro x hx
    have source : ({x} : Finset E) ∈ R.faces := singleton_face_of_cover R (marked ⟨x, hx⟩)
    have target : ({φ x} : Finset E) ∈ Q.faces :=
      (rows _).mpr ⟨{x}, source, by simp⟩
    have xJ : x ∈ J := hM hx
    have φxL : φ x ∈ L := rim.subset (mem_image_of_mem φ xJ)
    exact ⟨⟨source, by simpa only [Finset.coe_singleton, convexHull_singleton] using singleton_subset_iff.mpr xJ⟩,
      ⟨target, by simpa only [Finset.coe_singleton, convexHull_singleton] using singleton_subset_iff.mpr φxL⟩⟩

/-- At the specified old vertex two distinct actual closed edges meet
exactly at that vertex. -/
theorem adjacent_at_vertex {H : E ≃ₜ E} {W J L : Set E} {φ : E → E} {τ : ℝ}
    {R Q : BingMovingFaceMesh.Complex} (rows : MovingFaces H W J L φ τ R Q) (hJ : IsPLSphere 1 J)
    {x : E} (hx : x ∈ (PiecewiseLinear.restrict R J).vertices) :
    ∃ i j : ↥(rimEdges R J), i ≠ j ∧ x ∈ i.val ∧ x ∈ j.val ∧
      simplex i.val ∩ simplex j.val = {x} := by
  classical
  let K := PiecewiseLinear.restrict R J
  let _ : Finite K.faces :=
    (rows.finite_source.subset (restrict_faces_subset R J)).to_subtype
  have circle : IsPLSphere 1 K.space := rows.source_rim.symm ▸ hJ
  have manifold : IsCombinatorialManifold 1 K := circle.isCombinatorialManifold (n := 0)
  obtain ⟨a, b, hab, pair⟩ := ((isCombinatorialManifold_one_iff K).mp manifold).2 x hx
  have incident (y : E) (hy : y ∈ ({a, b} : Set E)) :
      y ≠ x ∧ ({x, y} : Finset E) ∈ K.faces := by
    rw [← pair] at hy
    exact ⟨hy.1, by convert hy.2⟩
  have ha := incident a (by simp)
  have hb := incident b (by simp)
  let i : ↥(rimEdges R J) := ⟨{x, a}, ha.2, Finset.card_pair ha.1.symm⟩
  let j : ↥(rimEdges R J) := ⟨{x, b}, hb.2, Finset.card_pair hb.1.symm⟩
  have distinct : i ≠ j := by
    intro eq
    have hai : a ∈ i.val := by simp [i]
    rw [eq] at hai
    change a ∈ ({x, b} : Finset E) at hai
    exact (Finset.mem_insert.mp hai).elim ha.1 (fun h => hab (Finset.mem_singleton.mp h))
  have meet : (i.val : Set E) ∩ (j.val : Set E) = {x} := by
    change (({x, a} : Finset E) : Set E) ∩ (({x, b} : Finset E) : Set E) = _
    rw [Finset.coe_pair, Finset.coe_pair]
    ext y
    simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h | h, k | k⟩
      · exact h
      · exact h
      · exact k
      · exact (hab (h.symm.trans k)).elim
    · intro h
      exact ⟨Or.inl h, Or.inl h⟩
  refine ⟨i, j, distinct, by simp [i], by simp [j], ?_⟩
  change convexHull ℝ (i.val : Set E) ∩ convexHull ℝ (j.val : Set E) = {x}
  rw [R.convexHull_inter_convexHull i.property.1.1 j.property.1.1, meet, convexHull_singleton]

end RauzyN4.BingMarkedRimVertices
