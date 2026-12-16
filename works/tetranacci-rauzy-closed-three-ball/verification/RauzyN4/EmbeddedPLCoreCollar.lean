import RauzyN4.ActualTerminalBoundaryCollar
import RauzyN4.TerminalCollarOrientation

/-! Closed finite PL core geometry transported by an actual open embedding.
All boundary components and the original inclusion are retained. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.ThreeManifold
namespace RauzyN4.EmbeddedPLCoreCollar
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem interior_connected (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (hc:IsConnected N.space) : IsConnected (interior N.space) := by
  have h := hN.isConnected_sdiff_boundaryComplex_space hc
  rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN,self_sdiff_frontier] at h
  exact h

theorem exists_ambient_collar (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3) :
    Nonempty (TwoSidedCollar (Subtype.val : (boundaryComplex 3 N).space→E)) := by
  let C : MixedCoreGoal.MultiCoreIn (univ:Set E) := {
    complex:=N,finite_faces:=Set.toFinite N.faces,manifold:=hN,inside:=subset_univ _ }
  obtain ⟨c⟩ := ActualTerminalBoundaryCollar.exists_boundary_collar hdim isOpen_univ C
  let e : (univ:Set E) ≃ₜ E := Homeomorph.Set.univ E
  exact ⟨{
    toFun:=e ∘ c.toFun
    isOpenEmbedding_toFun:=e.isOpenEmbedding.comp c.isOpenEmbedding_toFun
    zero_eq:=fun s => congrArg e (c.zero_eq s) }⟩

section Transport
variable {X : Type*} [TopologicalSpace X] [T2Space X]

theorem image_interior (f:E→X) (hf:IsOpenEmbedding f) (K:Set E) :
    f '' interior K=interior (f '' K) := by
  apply Subset.antisymm (hf.isOpenMap.image_interior_subset K)
  intro x hx
  obtain ⟨y,hy,rfl⟩ := interior_subset hx
  refine ⟨y,?_,rfl⟩
  have hp := (preimage_interior_subset_interior_preimage hf.continuous) hx
  simpa only [preimage_image_eq _ hf.injective] using hp

theorem image_regular (f:E→X) (hf:IsOpenEmbedding f) (K:Set E) (hk:IsCompact K)
    (hreg:closure (interior K)=K) :
    closure (interior (f '' K))=f '' K := by
  apply Subset.antisymm (closure_minimal interior_subset (hk.image hf.continuous).isClosed)
  rw [←image_interior f hf K]
  calc
    f '' K = f '' closure (interior K) := by rw [hreg]
    _ ⊆ closure (f '' interior K) := image_closure_subset_closure_image hf.continuous

theorem image_frontier (f:E→X) (hf:IsOpenEmbedding f) (K:Set E) (hk:IsCompact K) :
    frontier (f '' K)=f '' frontier K := by
  rw [(hk.image hf.continuous).isClosed.frontier_eq,hk.isClosed.frontier_eq,←image_interior f hf K]
  exact (Set.image_sdiff hf.injective K (interior K)).symm

/-- The supplied data are just a genuine finite PL core and an ambient
chart. A whole outward collar is constructed, not assumed. -/
theorem exists_embedded_outward_collar (N:Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN:IsCombinatorialManifoldWithBoundary 3 N) (hdim:Module.finrank ℝ E=3)
    (f:E→X) (hf:IsOpenEmbedding f) :
    ∃d:TwoSidedCollar (fun s:(boundaryComplex 3 N).space => f s.val),
      ∀p:(boundaryComplex 3 N).space×ℝ,d.toFun p∈f '' N.space ↔ p.2≤0 := by
  obtain ⟨c⟩ := exists_ambient_collar N hN hdim
  let d : TwoSidedCollar (fun s:(boundaryComplex 3 N).space => f s.val) := {
    toFun:=f ∘ c.toFun
    isOpenEmbedding_toFun:=hf.comp c.isOpenEmbedding_toFun
    zero_eq:=fun s => congrArg f (c.zero_eq s) }
  have hzeroRange : range (fun s:(boundaryComplex 3 N).space => f s.val)=f '' (boundaryComplex 3 N).space := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩;exact ⟨y.val,y.property,rfl⟩
    · rintro ⟨y,hy,rfl⟩;exact ⟨⟨y,hy⟩,rfl⟩
  have hfr : frontier (f '' N.space)=range (fun s:(boundaryComplex 3 N).space => f s.val) := by
    rw [image_frontier f hf N.space (isPolyhedron_space N).isCompact,
      frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN,hzeroRange]
  obtain ⟨d',_,hs⟩ := TerminalCollarOrientation.exists_outward_collar d
    (image_regular f hf N.space (isPolyhedron_space N).isCompact
      (ActualTerminalBoundaryCollar.closure_interior_carrier N hN hdim))
    (d.frontier_zero_of_disjoint_rest (hfr.trans (union_empty _).symm) (disjoint_empty _))
  exact ⟨d',hs⟩

end Transport
end RauzyN4.EmbeddedPLCoreCollar
