import RauzyN4.FrozenClosedEndCarrierGoal

/-! Produce a real collar of the selected finite PL surface inside the
original ambient open domain. This is a collar at a finite root surface,
not a collar at infinity or a compactification input. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RootSurfaceCollar
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]

theorem exists_collar (L:Geometry.SimplicialComplex ℝ E)[Finite L.faces]
    (hL:IsCombinatorialManifold 2 L)(hdim:Module.finrank ℝ E=3)
    (V:Set E)(hV:IsOpen V)(hLV:L.space⊆V) :
    Nonempty (ThreeManifold.TwoSidedCollar (ContinuousMap.inclusion hLV)) := by
  obtain ⟨K,hKfin,hK,hLint,hKV⟩:=
    exists_isCombinatorialManifoldWithBoundary_neighborhood hdim (isPolyhedron_space L).isCompact hV hLV
  letI:Finite K.faces:=hKfin.to_subtype
  have hLK:L.space⊆K.space:=hLint.trans interior_subset
  have hLB:Disjoint L.space (boundaryComplex 3 K).space:=by
    rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
    exact disjoint_left.mpr (fun _ hx hf=>hf.2 (hLint hx))
  have htwoAmbient:IsTwoSided L.space:=ActualTerminalBoundaryCollar.isTwoSided_whole_surface L hL hdim
  have htwo:IsTwoSided ((Subtype.val:K.space→E) ⁻¹' L.space):=
    htwoAmbient.preimage_of_isInducing Topology.IsInducing.subtypeVal (by
      rw [Subtype.range_val]
      exact subset_interior_iff_mem_nhdsSet.mp hLint)
  have hint:interior K.space∈𝓝ˢ[K.space] L.space:=
    Filter.mem_inf_of_left (isOpen_interior.mem_nhdsSet.mpr hLint)
  obtain ⟨c,hc⟩:=TerminalFinitePLCollar.exists_twoSidedCollar_of_interior_surface hK hL hLK hLB htwo hint
  let P:Set K.space:=(Subtype.val:K.space→E) ⁻¹' interior K.space
  have hP:c.range⊆P:=by
    rintro x ⟨p,rfl⟩
    exact hc ⟨p,rfl⟩
  let d:=c.codRestrict P hP
  let j:P≃ₜinterior K.space:=Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by
    rw [Subtype.range_val];exact interior_subset)
  let f:L.space×ℝ→E:=Subtype.val ∘ j ∘ d.toFun
  have hf:Topology.IsOpenEmbedding f:=isOpen_interior.isOpenEmbedding_subtypeVal.comp
    (j.isOpenEmbedding.comp d.isOpenEmbedding_toFun)
  let cE:ThreeManifold.TwoSidedCollar (Subtype.val:L.space→E):={
    toFun := f
    isOpenEmbedding_toFun := hf
    zero_eq := fun s=>by
      change (c.toFun (s,0)).val=s.val
      exact congrArg (fun z:K.space=>z.val) (c.zero_eq s) }
  have hcV:cE.range⊆V:=by
    rintro x ⟨p,rfl⟩;exact hKV (c.toFun p).property
  exact ⟨cE.codRestrict V hcV⟩

end RauzyN4.RootSurfaceCollar
