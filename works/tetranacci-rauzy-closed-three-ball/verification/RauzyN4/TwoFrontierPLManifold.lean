import RauzyN4.LocalRegularSide
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceFilling

/-! Local recognition of a compact PL 3-region with TWO disjoint closed
PL frontier pieces. Connectedness of the union is not required. No sphere
recognition, Schoenflies conclusion, or product-cobordism result is used. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.TwoFrontierPLManifold
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem manifold_of_two_frontiers
    (R L M:Geometry.SimplicialComplex ℝ E) [Finite R.faces] [Finite L.faces] [Finite M.faces]
    (hL:IsCombinatorialManifold 2 L) (hM:IsCombinatorialManifold 2 M)
    (hdim:Module.finrank ℝ E=3) (hreg:closure (interior R.space)=R.space)
    (hfront:frontier R.space=L.space∪M.space) (hdis:Disjoint L.space M.space) :
    IsCombinatorialManifoldWithBoundary 3 R := by
  obtain ⟨T,hT,hTcard,hRT⟩:=exists_affineIndependent_openSimplex_superset 3 hdim
    (isPolyhedron_space R).isCompact.isBounded
  let K:=simplexComplex T hT
  letI : Finite K.faces:=(simplexComplex_faces_finite T hT).to_subtype
  have hKspace:K.space=convexHull ℝ (T:Set E):=simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball:IsPLBall 3 K.space:=hKspace.symm ▸ isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hK:=hKball.isCombinatorialManifoldWithBoundary
  have hint:interior K.space=openSimplex T:=by
    rw [hKspace,interior_convexHull_eq_openSimplex hT (by omega)]
  have hRint:R.space⊆interior K.space:=hRT.trans hint.symm.subset
  have hRcl:IsClosed R.space:=(isPolyhedron_space R).isClosed
  have boundary_local (A B:Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite B.faces]
      (hA:IsCombinatorialManifold 2 A) (hfr:frontier R.space=A.space∪B.space)
      (hd:Disjoint A.space B.space) (x:E) (hx:x∈A.space) :
      ∃D:Set E,IsPLBall 3 D ∧ D⊆R.space ∧ D∈𝓝[R.space] x := by
    have hAR:A.space⊆R.space:=subset_union_left.trans (hfr.symm.subset.trans hRcl.frontier_subset)
    have hAK:A.space⊆K.space:=hAR.trans (hRint.trans interior_subset)
    have hxK:x∈interior K.space:=hRint (hAR hx)
    have hxBd:x∉(boundaryComplex 3 K).space:=by
      rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
      exact fun h=>h.2 hxK
    have hxB:x∈B.spaceᶜ:=disjoint_left.mp hd hx
    have hBN:B.spaceᶜ∈𝓝[K.space] x:=nhdsWithin_le_nhds
      ((isPolyhedron_space B).isClosed.isOpen_compl.mem_nhds hxB)
    obtain ⟨C,_,hCsub,hCnhds,_,a,ha,b,hb,_,hcover,hCA,hCB,hclcover,hclmeet⟩:=
      hK.exists_isPLBall_neighborhood_pair_sdiff hA hAK hx hxBd hBN
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxK)] at hCnhds
    have hlocal:C∩frontier R.space⊆A.space:=by
      rintro y ⟨hy,hyf⟩
      exact (hfr.subset hyf).resolve_right (hCsub hy).2
    rcases LocalRegularSide.local_closed_side R.space A.space C
      (connectedComponentIn (C \ A.space) a) (connectedComponentIn (C \ A.space) b) x
      hRcl hreg hx (subset_union_left.trans hfr.symm.subset) hCnhds hlocal
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn hcover hclcover hclmeet with h|h
    · exact ⟨_,hCA,h.1,h.2⟩
    · exact ⟨_,hCB,h.1,h.2⟩
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods R
  intro x hx
  by_cases hxf:x∈frontier R.space
  · rcases hfront.subset hxf with hxL|hxM
    · exact boundary_local L M hL hfront hdis x hxL
    · exact boundary_local M L hM (hfront.trans (union_comm _ _)) hdis.symm x hxM
  · have hxint:x∈interior R.space:=by
      by_contra hn
      exact hxf ⟨subset_closure hx,hn⟩
    have hRn:R.space∈𝓝[K.space] x:=nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hxint)
    obtain ⟨D,hD,hDR,hn⟩:=hK.exists_isPLBall_subset_of_mem_nhdsWithin
      (interior_subset (hRint hx)) hRn
    exact ⟨D,hD,hDR.trans inter_subset_right,nhdsWithin_mono x (hRint.trans interior_subset) hn⟩

end RauzyN4.TwoFrontierPLManifold
