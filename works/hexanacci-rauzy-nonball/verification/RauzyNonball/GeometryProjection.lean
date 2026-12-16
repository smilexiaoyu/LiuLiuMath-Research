import RauzyNonball.GeometrySurface
import RauzyNonball.GeometryCoordinates
import RauzyNonball.GeometryPaths

/-! Projection of the stepped cubical boundary along the actual positive Perron ray. -/

namespace RauzyNonball.Geometry
open Set
open scoped Topology

noncomputable section
variable {p : ℕ}

def ActiveFace (n : ℕ) (z : Fin n → ℤ) (i : Fin n) : Prop :=
  0 ≤ cornerHeight (rho n) z ∧ cornerHeight (rho n) z < weight (rho n) i

def projectedCell (n : ℕ) (z : Fin n → ℤ) (i : Fin n) : Set (Plane n) :=
  project n '' lowerFace z i

theorem frontier_project_bijective (p : ℕ) :
    Function.Bijective (fun x : frontier (upperRegion (rho (p+1)) (p+1)) => project (p+1) x.val) := by
  let n := p+1
  have hr := (rho_spec (Nat.succ_pos p)).1
  constructor
  · rintro ⟨x,hx⟩ ⟨y,hy⟩ he
    apply Subtype.ext
    change project n x = project n y at he
    have hv := congrArg Subtype.val he
    simp only [project_val] at hv
    let t := (∑ i, x i) - ∑ i, y i
    have hxy : x = y + t • perronVector n := by
      calc x = (x-(∑ i, x i) • perronVector n)+(∑ i, x i) • perronVector n := (sub_add_cancel _ _).symm
           _ = (y-(∑ i, y i) • perronVector n)+(∑ i, x i) • perronVector n := by rw [hv]
           _ = _ := by dsimp [t]; rw [sub_smul]; abel
    have unique := existsUnique_line_frontier hr y (perronVector n) perronVector_pos
    have ht : y+t • perronVector n ∈ frontier (upperRegion (rho n) n) := hxy ▸ hx
    have h0 : y+(0:ℝ) • perronVector n ∈ frontier (upperRegion (rho n) n) := by simpa using hy
    have heq := unique.unique ht h0
    simpa [heq] using hxy
  · intro y
    obtain ⟨t,ht,_⟩ := existsUnique_line_frontier hr y.val (perronVector n) perronVector_pos
    refine ⟨⟨_,ht⟩,?_⟩
    change project n (y.val + t • perronVector n) = y
    simp

theorem projectedCells_cover (p : ℕ) (y : Plane (p+1)) :
    ∃ (z : Fin (p+1) → ℤ) (i : Fin (p+1)), ActiveFace (p+1) z i ∧ y ∈ projectedCell (p+1) z i := by
  obtain ⟨⟨x,hx⟩,he⟩ := (frontier_project_bijective p).2 y
  obtain ⟨z,i,h0,hi,hf⟩ := (frontier_eq_stepped_faces (rho_spec (Nat.succ_pos p)).1 x).mp hx
  exact ⟨z,i,⟨h0,hi⟩,x,hf,he⟩

theorem projectedCell_inter {z w : Fin (p+1) → ℤ} {i j : Fin (p+1)}
    (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j) :
    projectedCell (p+1) z i ∩ projectedCell (p+1) w j =
      project (p+1) '' (lowerFace z i ∩ lowerFace w j) := by
  apply Subset.antisymm _ (image_inter_subset _ _ _)
  rintro _ ⟨⟨x,hx,rfl⟩,⟨y,hy,he⟩⟩
  have hr := (rho_spec (Nat.succ_pos p)).1
  have hx' := (frontier_eq_stepped_faces hr x).mpr ⟨z,i,hz.1,hz.2,hx⟩
  have hy' := (frontier_eq_stepped_faces hr y).mpr ⟨w,j,hw.1,hw.2,hy⟩
  have hh := (frontier_project_bijective p).1 (a₁ := ⟨y,hy'⟩) (a₂ := ⟨x,hx'⟩) he
  have he' : y = x := congrArg Subtype.val hh
  exact ⟨x,⟨hx,he' ▸ hy⟩,rfl⟩

/-- Projected unit cells meet along a projected elementary subface. -/
theorem projectedCells_face_to_face {z w : Fin (p+1) → ℤ} {i j : Fin (p+1)}
    (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j)
    (hne : (projectedCell (p+1) z i ∩ projectedCell (p+1) w j).Nonempty) :
    ∃ (a : Fin (p+1) → ℤ) (s : Finset (Fin (p+1))),
      projectedCell (p+1) z i ∩ projectedCell (p+1) w j = project (p+1) '' cubicalFace a s := by
  rw [projectedCell_inter hz hw] at hne ⊢
  exact ⟨_,_,congrArg (fun A => project (p+1) '' A) (cubicalFace_inter hne.of_image)⟩

theorem locallyFinite_projected_faces (p : ℕ) :
    LocallyFinite (fun z : Fin (p+1) → ℤ => ⋃ i : {i // ActiveFace (p+1) z i}, projectedCell (p+1) z i.val) := by
  let n := p+1
  let Q : Set (Fin n → ℝ) := Icc 0 (fun _ => 1)
  have hn := Nat.succ_pos p
  apply locallyFinite_of_compact_displacements (K := project n '' Q) (isCompact_Icc.image (project n).continuous)
  intro z y hy
  obtain ⟨i,x,hx,rfl⟩ := mem_iUnion.mp hy
  have hz := i.property
  let a (j : Fin n) : ℝ := z j
  have hq : x-a ∈ Q :=
    ⟨fun j => sub_nonneg.mpr (hx j).1,fun j => by
      change x j-(z j:ℝ) ≤ 1; linarith [(hx j).2.1]⟩
  exact ⟨⟨hz.1,hz.2.trans_le (weight_le_one (rho_spec hn).1.le (standard_root hn) i.val)⟩,
    project n (x-a),⟨x-a,hq,rfl⟩,by rw [← map_add]; congr 1; abel⟩

/-- The frontier projection has a continuous inverse, by local finiteness and
compactness on each elementary face. -/
def frontierProjectHomeomorph (p : ℕ) :
    frontier (upperRegion (rho (p+1)) (p+1)) ≃ₜ Plane (p+1) := by
  let n := p+1
  let f (x : frontier (upperRegion (rho n) n)) := project n x.val
  let e := Equiv.ofBijective f (frontier_project_bijective p)
  apply e.toHomeomorphOfContinuousClosed ((project n).continuous.comp continuous_subtype_val)
  intro C hC
  let D : Set (Fin n → ℝ) := Subtype.val '' C
  have hD : IsClosed D := isClosed_frontier.isClosedEmbedding_subtypeVal.isClosedMap _ hC
  let A (z : Fin n → ℤ) := ⋃ i : {i : Fin n // ActiveFace n z i}, project n '' (lowerFace z i.val ∩ D)
  have hclosed (z : Fin n → ℤ) : IsClosed (A z) := isClosed_iUnion_of_finite fun i =>
    (((isCompact_cubicalFace z {i.val}).inter_right hD).image (project n).continuous).isClosed
  have hfin : LocallyFinite A := (locallyFinite_projected_faces p).subset fun z y hy => by
    obtain ⟨i,x,hx,he⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,x,hx.1,he⟩
  have he : e '' C = ⋃ z, A z := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨z,i,h1,h2,hf⟩ := (frontier_eq_stepped_faces (rho_spec (Nat.succ_pos p)).1 x.val).mp x.property
      exact mem_iUnion.mpr ⟨z,mem_iUnion.mpr ⟨⟨i,h1,h2⟩,x.val,⟨hf,⟨x,hx,rfl⟩⟩,rfl⟩⟩
    · intro hy
      obtain ⟨z,hz⟩ := mem_iUnion.mp hy
      obtain ⟨_,x,⟨_,⟨w,hw,he⟩⟩,rfl⟩ := mem_iUnion.mp hz
      exact ⟨w,hw,congrArg (project n) he⟩
  rw [he]
  exact hfin.isClosed_iUnion hclosed

#print axioms frontier_project_bijective
#print axioms projectedCells_cover
#print axioms projectedCell_inter
#print axioms projectedCells_face_to_face
#print axioms locallyFinite_projected_faces
#print axioms frontierProjectHomeomorph
end
end RauzyNonball.Geometry
