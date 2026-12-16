import RauzyN4.FrozenRelativeNeighborhoodGoal
import DifferentialGeometry.Topology.PiecewiseLinear.RelativeSimplexTriangulation

/-! Produce the actual arbitrarily-small relative derived neighborhood.
The original finite source is subdivided, never enlarged outside its closed
carrier. Retraction is the fixed library barycentric strong deformation. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeNeighborhoodProduction
open RelativeNeighborhoodGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

/-- Same finite-face star argument as the fixed vendor geometry; kept
local because the larger surgery module is outside this import boundary. -/
theorem meets_original_face {K L:Geometry.SimplicialComplex ℝ E}{x:E}
    (hx:x∈(derivedNeighborhood K L).space):
    ∃σ∈K.faces,(convexHull ℝ (σ:Set E)∩L.space).Nonempty ∧ x∈convexHull ℝ (σ:Set E):=by
  obtain ⟨u,hu,hxu⟩:=(derivedNeighborhood K L).mem_space_iff.mp hx
  obtain ⟨d,hd,hne,hL,rfl⟩:=(mem_derivedNeighborhood_faces_iff K L).mp hu
  obtain ⟨e,he,htop⟩:=hd.exists_top hne
  obtain ⟨τ,hτ,hτe⟩:=hL e he
  obtain ⟨σ,hσ,heσ⟩:=(barycentricSubdivision_isSubdivision K).exists_face_subset (hd.mem_faces he)
  refine ⟨σ,hσ,⟨τ.centroid ℝ id,heσ (subset_convexHull ℝ (e:Set E) hτe),
    L.convexHull_subset_space hτ (τ.centroid_mem_convexHull (L.nonempty_of_mem_faces hτ))⟩,?_⟩
  exact heσ (convexHull_image_subset (barycentricSubdivision K)
    (centroid_mem_openSimplex_of_mem_faces _) hd htop hxu)

theorem original_frozen_neighborhood:FrozenRelativeNeighborhood (E:=E):=by
  intro K instK hK P V hP hPK hV hPV
  obtain ⟨K₁,hK₁,hfin₁,hP₁⟩:=exists_isSubdivision_restrict_space K hP hPK
  letI:Finite K₁.faces:=hfin₁.to_subtype
  let L:=restrict K₁ P
  have hL:L.faces⊆K₁.faces:=restrict_faces_subset K₁ P
  obtain ⟨K₂,hK₂,hfin₂,hL₂,hsmall⟩:=
    exists_isSubdivision_regularNeighborhoodIn_subset_of_isOpen K₁ L hL hV (hP₁.subset.trans hPV)
  letI:Finite K₂.faces:=hfin₂.to_subtype
  let N:=derivedNeighborhood K₂ L
  have hm:IsCombinatorialManifoldWithBoundary 3 N:=
    ((hK.of_isSubdivision hK₁).of_isSubdivision hK₂).derivedNeighborhood L
  have hNS:N.space⊆K.space:=(derivedNeighborhood_space_subset K₂ L).trans (hK₂.trans hK₁).space_eq.subset
  have hPN:P⊆N.space:=hP₁.symm.subset.trans (subcomplex_space_subset_derivedNeighborhood hL₂)
  have hNV:N.space⊆V:=by
    intro x hx
    obtain ⟨σ,hσ,⟨y,hyσ,hyL⟩,hxσ⟩:=meets_original_face hx
    apply hsmall
    exact (regularNeighborhoodIn K₂ L.space).convexHull_subset_space
      ⟨hσ,σ,hσ,Finset.Subset.refl σ,y,hyσ,hyL⟩ hxσ
  have hnh:∀x∈P,N.space∈𝓝[K.space] x:=by
    intro x hx
    have hh:=derivedNeighborhood_mem_nhdsWithin hL₂ (hP₁.symm.subset hx)
    rwa [(hK₂.trans hK₁).space_eq] at hh
  have hd:DifferentialGeometry.Topology.Homotopy.StrongDeformationRetract {x:N.space|x.val∈P}:=by
    have he:derivedNeighborhoodSubcomplex K₂ L={x:N.space|x.val∈P}:=by
      ext x
      exact hP₁ ▸ Iff.rfl
    exact (derivedNeighborhoodStrongDeformationRetract hL₂).congr he
  exact ⟨⟨N,derivedNeighborhood_faces_finite K₂ L,hm,hPN,hNS,hNV,hnh,hd⟩⟩

end RauzyN4.RelativeNeighborhoodProduction
