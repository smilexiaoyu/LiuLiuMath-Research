import RauzyN4.BingClosedCellSuccessor

/-! Carry every cell, its complete disk trace and the single shared face
map by one ambient PL change of coordinates. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingPhysicalCellTransport
open BingClosedCellSuccessor
set_option autoImplicit false
set_option Elab.async false

theorem cancel_image (L : E ≃ₜ E) (D : Set E) : L.symm '' (L '' D) = D := by
  ext x
  constructor
  · rintro ⟨_,⟨y,hy,rfl⟩,he⟩
    exact ((L.symm_apply_apply y).symm.trans he) ▸ hy
  · intro h
    exact ⟨L x,⟨x,h,rfl⟩,L.symm_apply_apply x⟩

private theorem conjugate_image (L : E ≃ₜ E) (b : E → E) (D : Set E) :
    (L ∘ b ∘ L.symm) '' (L '' D) = L '' (b '' D) := by
  simp only [image_comp,cancel_image]

theorem push_trace (L : E ≃ₜ E) (hl : IsPLHomeomorphOn L univ univ)
    {B S T : Set E} {b : E → E} (h : CellTrace B S T b) :
    CellTrace (L '' B) (L '' S) (L '' T) (L ∘ b ∘ L.symm) := by
  unfold CellTrace at h ⊢
  rw [← image_inter L.injective, ← image_inter L.injective, ← L.image_frontier]
  rcases h with ⟨hs,ht⟩ | ⟨r,s,hr,hs,hrim,hsim,hb⟩
  · exact Or.inl ⟨by rw [hs,image_empty],by rw [ht,image_empty]⟩
  · have pr : IsPLBall 2 (S ∩ B) := ⟨r,hr⟩
    have ps : IsPLBall 2 (T ∩ B) := ⟨s,hs⟩
    refine Or.inr ⟨L ∘ r,L ∘ s,hr.trans (hl.restrict pr.isPolyhedron (subset_univ _)),
      hs.trans (hl.restrict ps.isPolyhedron (subset_univ _)),?_,?_,?_⟩
    · rw [← image_inter L.injective,hrim,image_comp]
    · rw [← image_inter L.injective,hsim,image_comp]
    · rw [image_comp L r,image_comp L s,conjugate_image,hb]

theorem push_matching {ι : Type*} (L : E ≃ₜ E) (hl : IsPLHomeomorphOn L univ univ)
    {C : ι → Set E} {S T : Set E} (m : BoundaryMatching C S T) :
    Nonempty (BoundaryMatching (fun i => L '' C i) (L '' S) (L '' T)) := by
  classical
  have rinv (i : ι) : IsPLHomeomorphOn L.symm (L '' frontier (C i)) (frontier (C i)) := by
    exact (hl.restrict (m.ball i).isPLSphere_frontier.isPolyhedron (subset_univ _)).homeomorph_symm
  refine ⟨{
    ball := fun i => (m.ball i).of_isPLHomeomorphOn (hl.restrict (m.ball i).isPolyhedron (subset_univ _))
    separated := ?_
    boundary := fun i => L ∘ m.boundary i ∘ L.symm
    boundary_pl := ?_
    trace := fun i => push_trace L hl (m.trace i)
    agree := ?_
    face_image := ?_
    exterior_fixed := ?_
    outside := ?_ }⟩
  · intro i j h
    rw [← L.image_interior, ← L.image_interior]
    exact disjoint_image_of_injective L.injective (m.separated h)
  · intro i
    rw [← L.image_frontier]
    exact ((rinv i).trans (m.boundary_pl i)).trans
      (hl.restrict (m.ball i).isPLSphere_frontier.isPolyhedron (subset_univ _))
  · intro i j hij z hz
    rw [← image_inter L.injective] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    simp only [Function.comp_apply,L.symm_apply_apply]
    exact congrArg L (m.agree i j hij hx)
  · intro i j hij
    rw [← image_inter L.injective,conjugate_image,m.face_image i j hij]
  · intro i z hz
    rw [← image_iUnion,← L.image_frontier,← image_inter L.injective] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    simp only [Function.comp_apply,L.symm_apply_apply,id_eq]
    exact congrArg L (m.exterior_fixed i hx)
  · rw [← image_iUnion,← image_sdiff L.injective,← image_sdiff L.injective,m.outside]

end RauzyN4.BingPhysicalCellTransport

