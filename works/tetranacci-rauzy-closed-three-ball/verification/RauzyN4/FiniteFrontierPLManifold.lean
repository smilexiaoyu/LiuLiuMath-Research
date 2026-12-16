import RauzyN4.LocalRegularSide
import DifferentialGeometry.Topology.PiecewiseLinear.SurfaceFilling

/-! Finite disjoint full PL frontier recognition. No compactification,
product end or spherical frontier is an input. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.FiniteFrontierPLManifold
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {E:Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem manifold_of_finite_frontiers {I:Type*} [Finite I]
    (R:Geometry.SimplicialComplex ℝ E) [Finite R.faces]
    (L:I→Geometry.SimplicialComplex ℝ E) [∀i,Finite (L i).faces]
    (hL:∀i,IsCombinatorialManifold 2 (L i))
    (hdim:Module.finrank ℝ E=3) (hreg:closure (interior R.space)=R.space)
    (hfront:frontier R.space=⋃i,(L i).space)
    (hdis:Pairwise fun i j=>Disjoint (L i).space (L j).space) :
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
  apply isCombinatorialManifoldWithBoundary_of_isPLBall_neighborhoods R
  intro x hx
  by_cases hxf:x∈frontier R.space
  · obtain ⟨i,hi⟩:=mem_iUnion.mp (hfront.subset hxf)
    let B:Set E:=⋃j:{j:I // j≠i},(L j.val).space
    have hB:IsClosed B:=isClosed_iUnion_of_finite (fun j=>(isPolyhedron_space (L j.val)).isClosed)
    have hxB:x∈Bᶜ:=by
      intro h
      obtain ⟨j,hj⟩:=mem_iUnion.mp h
      exact disjoint_left.mp (hdis j.property.symm) hi hj
    have hAR:(L i).space⊆R.space:=
      (subset_iUnion (fun j=>(L j).space) i).trans (hfront.symm.subset.trans hRcl.frontier_subset)
    have hAK:(L i).space⊆K.space:=hAR.trans (hRint.trans interior_subset)
    have hxK:x∈interior K.space:=hRint hx
    have hxBd:x∉(boundaryComplex 3 K).space:=by
      rw [←frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK]
      exact fun h=>h.2 hxK
    have hBN:Bᶜ∈𝓝[K.space] x:=nhdsWithin_le_nhds (hB.isOpen_compl.mem_nhds hxB)
    obtain ⟨C,_,hCsub,hCnhds,_,a,ha,b,hb,_,hcover,hCA,hCB,hclcover,hclmeet⟩:=
      hK.exists_isPLBall_neighborhood_pair_sdiff (hL i) hAK hi hxBd hBN
    rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hxK)] at hCnhds
    have hlocal:C∩frontier R.space⊆(L i).space:=by
      rintro y ⟨hy,hyf⟩
      obtain ⟨j,hj⟩:=mem_iUnion.mp (hfront.subset hyf)
      by_cases he:j=i
      · exact he ▸ hj
      · exact ((hCsub hy).2 (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)).elim
    rcases LocalRegularSide.local_closed_side R.space (L i).space C
      (connectedComponentIn (C∩((L i).space)ᶜ) a) (connectedComponentIn (C∩((L i).space)ᶜ) b) x
      hRcl hreg hi ((subset_iUnion (fun j=>(L j).space) i).trans hfront.symm.subset) hCnhds hlocal
      isPreconnected_connectedComponentIn isPreconnected_connectedComponentIn hcover hclcover hclmeet with h|h
    · exact ⟨_,hCA,h.1,h.2⟩
    · exact ⟨_,hCB,h.1,h.2⟩
  · have hxint:x∈interior R.space:=by
      by_contra hn
      exact hxf ⟨subset_closure hx,hn⟩
    have hRn:R.space∈𝓝[K.space] x:=nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.mp hxint)
    obtain ⟨D,hD,hDR,hn⟩:=hK.exists_isPLBall_subset_of_mem_nhdsWithin
      (interior_subset (hRint hx)) hRn
    exact ⟨D,hD,hDR.trans inter_subset_right,nhdsWithin_mono x (hRint.trans interior_subset) hn⟩

end RauzyN4.FiniteFrontierPLManifold
