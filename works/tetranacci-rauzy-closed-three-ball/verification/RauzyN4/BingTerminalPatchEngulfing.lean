import RauzyN4.BingOpenSphereIntrinsicDisk
import DifferentialGeometry.Topology.PiecewiseLinear.LoopTheorem.SurfaceNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldRelativeTopology
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInteriorConnected
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalCircleBicollar

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingTerminalPatchEngulfing

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev inc {A B : Set E} (h : A ⊆ B) : C(↥A, ↥B) :=
  ⟨Set.inclusion h, continuous_inclusion h⟩

/-- The cap on the other side of a boundary circle of a connected subsurface.
The proof uses the same Jordan splitting as DG's `LoopTheorem.SphereNeighborhood`. -/
private theorem exists_exterior_cap {S J : Set E} (hS : IsPLSphere 2 S)
    (M : Geometry.SimplicialComplex ℝ E) [Finite M.faces]
    (hM : IsCombinatorialManifoldWithBoundary 2 M) (hMc : IsPreconnected M.space)
    (hMS : M.space ⊆ S) (hJ : IsPLSphere 1 J)
    (hJbd : J ⊆ (@boundaryComplex E _ _ (Classical.decEq E) 2 M).space) :
    ∃ (F : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) F ∧
      F ⊆ S ∧ r '' stdSimplexBoundary 2 = J ∧ F ∩ M.space = J := by
  classical
  letI : DecidableEq E := Classical.decEq E
  have hJM := hJbd.trans (boundaryComplex_space_subset 2 M)
  obtain ⟨F₀, F₁, r₀, r₁, hr₀, hr₁, hJ₀, hJ₁, hcover, hinter⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hS hJ (hJM.trans hMS)
  have hF₀ : IsPLBall 2 F₀ := ⟨r₀, hr₀⟩
  have hF₁ : IsPLBall 2 F₁ := ⟨r₁, hr₁⟩
  have hsub : M.space \ (boundaryComplex 2 M).space ⊆ F₀ ∪ F₁ :=
    sdiff_subset.trans (hMS.trans hcover.symm.subset)
  have hdis : (M.space \ (boundaryComplex 2 M).space) ∩ (F₀ ∩ F₁) = ∅ := by
    rw [hinter]
    exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.1.2 (hJbd hx.2)
  have hclose := hM.space_subset_closure_sdiff_boundaryComplex_space
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp
    (hM.isPreconnected_sdiff_boundaryComplex_space hMc) F₀ F₁
    hF₀.isPolyhedron.isClosed hF₁.isPolyhedron.isClosed hsub hdis with h | h
  · refine ⟨F₁, r₁, hr₁, subset_union_right.trans hcover.subset, hJ₁, ?_⟩
    have hm : M.space ⊆ F₀ := hclose.trans (closure_minimal h hF₀.isPolyhedron.isClosed)
    exact Subset.antisymm (fun x hx => hinter.subset ⟨hm hx.2, hx.1⟩)
      (fun x hx => ⟨(hinter.symm.subset hx).2, hJM hx⟩)
  · refine ⟨F₀, r₀, hr₀, subset_union_left.trans hcover.subset, hJ₀, ?_⟩
    have hm : M.space ⊆ F₁ := hclose.trans (closure_minimal h hF₁.isPolyhedron.isClosed)
    exact Subset.antisymm (fun x hx => hinter.subset ⟨hx.1, hm hx.2⟩)
      (fun x hx => ⟨(hinter.symm.subset hx).1, hJM hx⟩)

/-- Near an isolated boundary circle the subsurface and its exterior cap
jointly contain a full neighborhood in the sphere. -/
private theorem cap_neighborhood {S M Bd F J O : Set E} (hS : IsPLSphere 2 S)
    (hM : IsClosed M) (hMS : M ⊆ S) (hMden : M ⊆ closure (M \ Bd))
    (hbd : M ∩ closure (S \ M) = Bd) (hJ : IsPLSphere 1 J) (hJbd : J ⊆ Bd)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) F)
    (hFS : F ⊆ S) (hrJ : r '' stdSimplexBoundary 2 = J) (hFM : F ∩ M = J)
    (hO : IsOpen O) (hJO : J ⊆ O) (hOB : O ∩ Bd = J) :
    ∀ x ∈ J, M ∪ F ∈ 𝓝[S] x := by
  classical
  let X := closure (S \ M)
  have hJM : J ⊆ M := hJbd.trans (hbd.symm.subset.trans inter_subset_left)
  have hJS : J ⊆ S := hJM.trans hMS
  have hJF : J ⊆ F := hFM.symm.subset.trans inter_subset_left
  have hO' : O ∈ 𝓝ˢ[S] J := mem_nhdsSetWithin.mpr ⟨O, hO, hJO, inter_subset_left⟩
  obtain ⟨W, ρ, _, hWS, hWO, hW, hρ, hρ₀⟩ := hS.exists_bicollar_of_isPLSphere_one hJ hJS hO'
  obtain ⟨V, hV, hJV, hVW⟩ := mem_nhdsSetWithin.mp hW
  have hWcover : W ⊆ M ∪ X := by
    intro x hx
    by_cases hxM : x ∈ M
    · exact Or.inl hxM
    · exact Or.inr (subset_closure ⟨hWS hx, hxM⟩)
  have hWmeet : W ∩ (M ∩ X) = J := by
    change W ∩ (M ∩ closure (S \ M)) = J
    rw [hbd]
    exact Subset.antisymm (fun x hx => hOB.subset ⟨hWO hx.1, hx.2⟩)
      (fun x hx => ⟨hVW ⟨hJV hx, hJS hx⟩, hJbd hx⟩)
  obtain ⟨a, ha⟩ := hJ.nonempty
  obtain ⟨b, hbV, hbM, hbBd⟩ := mem_closure_iff.mp (hMden (hJM ha)) V hV (hJV ha)
  have hbX : b ∉ X := fun hx => hbBd (hbd.subset ⟨hbM, hx⟩)
  have hFrim : closure (F \ J) = F := hrJ ▸ hr.closure_sdiff_image_stdSimplexBoundary
  obtain ⟨y, hyV, hyF, hyJ⟩ := mem_closure_iff.mp (hFrim.symm.subset (hJF ha)) V hV (hJV ha)
  have hyM : y ∉ M := fun hy => hyJ (hFM.subset ⟨hyF, hy⟩)
  let P := ρ '' (J ×ˢ Ioc (0 : ℝ) 1)
  let N := ρ '' (J ×ˢ Ico (-1 : ℝ) 0)
  have hPD : J ×ˢ Ioc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 := by
    intro u hu
    exact ⟨hu.1, (show (-1 : ℝ) ≤ 0 by norm_num).trans hu.2.1.le, hu.2.2⟩
  have hND : J ×ˢ Ico (-1 : ℝ) 0 ⊆ J ×ˢ Icc (-1 : ℝ) 1 := by
    intro u hu
    exact ⟨hu.1, hu.2.1, hu.2.2.le.trans (by norm_num)⟩
  have offCenter {z : E × ℝ} (hz : z ∈ J ×ˢ Icc (-1 : ℝ) 1) (hz₀ : z.2 ≠ 0) :
      ρ z ∈ W \ J := by
    refine ⟨hρ.bijOn.mapsTo hz, ?_⟩
    intro hc
    have he := hρ.bijOn.injOn hz
      (show (ρ z, 0) ∈ J ×ˢ Icc (-1 : ℝ) 1 from ⟨hc, by norm_num⟩) (hρ₀ _ hc).symm
    exact hz₀ (congrArg Prod.snd he)
  have hPW : P ⊆ W \ J := by
    rintro _ ⟨z, hz, rfl⟩
    exact offCenter (hPD hz) hz.2.1.ne'
  have hNW : N ⊆ W \ J := by
    rintro _ ⟨z, hz, rfl⟩
    exact offCenter (hND hz) hz.2.2.ne
  have hparts : W \ J ⊆ P ∪ N := by
    intro z hz
    obtain ⟨⟨u,t⟩, hut, rfl⟩ := hρ.bijOn.surjOn hz.1
    have ht : t ≠ 0 := by
      intro he
      exact hz.2 (by rw [he, hρ₀ u hut.1]; exact hut.1)
    rcases lt_or_gt_of_ne ht with hn | hp
    · exact Or.inr ⟨(u,t), ⟨hut.1, hut.2.1, hn⟩, rfl⟩
    · exact Or.inl ⟨(u,t), ⟨hut.1, hp, hut.2.2⟩, rfl⟩
  have hPc : IsPreconnected P := (hJ.isConnected.isPreconnected.prod isPreconnected_Ioc).image ρ
    (hρ.isPiecewiseAffineOn.continuousOn.mono hPD)
  have hNc : IsPreconnected N := (hJ.isConnected.isPreconnected.prod isPreconnected_Ico).image ρ
    (hρ.isPiecewiseAffineOn.continuousOn.mono hND)
  have halfSide {H : Set E} (hHc : IsPreconnected H) (hHW : H ⊆ W \ J) : H ⊆ M ∨ H ⊆ X := by
    apply isPreconnected_iff_subset_of_disjoint_closed.mp hHc M X hM isClosed_closure
      (hHW.trans (sdiff_subset.trans hWcover))
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    exact (hHW hz.1).2 (hWmeet.subset ⟨(hHW hz.1).1,hz.2⟩)
  have hFr : F ∩ closure (S \ F) = J :=
    (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hr hFS).trans hrJ
  have hFclosed := (show IsPLBall 2 F from ⟨r, hr⟩).isPolyhedron.isClosed
  have halfCap {H : Set E} (hHc : IsPreconnected H) (hHW : H ⊆ W \ J) (hyH : y ∈ H) : H ⊆ F := by
    have hHcover : H ⊆ F ∪ closure (S \ F) := by
      intro x hx
      by_cases hxF : x ∈ F
      · exact Or.inl hxF
      · exact Or.inr (subset_closure ⟨hWS (hHW hx).1, hxF⟩)
    have hHdis : H ∩ (F ∩ closure (S \ F)) = ∅ := by
      rw [hFr]
      exact eq_empty_iff_forall_notMem.mpr fun x hx => (hHW hx.1).2 hx.2
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hHc F (closure (S \ F))
      hFclosed isClosed_closure hHcover hHdis with h | h
    · exact h
    · exact (hyJ (hFr.subset ⟨hyF, h hyH⟩)).elim
  have hbparts := hparts ⟨hVW ⟨hbV, hMS hbM⟩, fun hj => hbBd (hJbd hj)⟩
  have hyparts := hparts ⟨hVW ⟨hyV, hFS hyF⟩, hyJ⟩
  have hPartsCover : P ∪ N ⊆ M ∪ F := by
    rcases hyparts with hyP | hyN
    · have hpX := (halfSide hPc hPW).resolve_left (fun h => hyM (h hyP))
      have hbN := hbparts.resolve_left (fun h => hbX (hpX h))
      have hnM := (halfSide hNc hNW).resolve_right (fun h => hbX (h hbN))
      exact union_subset ((halfCap hPc hPW hyP).trans subset_union_right)
        (hnM.trans subset_union_left)
    · have hnX := (halfSide hNc hNW).resolve_left (fun h => hyM (h hyN))
      have hbP := hbparts.resolve_right (fun h => hbX (hnX h))
      have hpM := (halfSide hPc hPW).resolve_right (fun h => hbX (h hbP))
      exact union_subset (hpM.trans subset_union_left)
        ((halfCap hNc hNW hyN).trans subset_union_right)
  have hWF : W ⊆ M ∪ F := by
    intro x hx
    by_cases hxJ : x ∈ J
    · exact Or.inl (hJM hxJ)
    · exact hPartsCover (hparts ⟨hx, hxJ⟩)
  exact fun x hx => mem_nhdsWithin.mpr ⟨V, hV, hJV hx, hVW.trans hWF⟩

/-- Complete disk neighborhoods of a compact connected trace on a PL sphere. -/
theorem exists_disk_engulfing_connected_trace
    {S U V K : Set E} (hS : IsPLSphere 2 S) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hK : IsCompact K) (hconn : IsConnected K) (hKU : K ⊆ S ∩ U)
    (hproper : (S \ V).Nonempty)
    (hfill : ∀ {J : Set E} (_ : IsPLSphere 1 J) (hJU : J ⊆ S ∩ U),
      (inc (hJU.trans (inter_subset_inter_right S hUV))).Nullhomotopic) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S ∩ V ∧
      K ⊆ D \ q '' stdSimplexBoundary 2 ∧ ∀ x ∈ K, D ∈ 𝓝[S] x := by
  classical
  letI : DecidableEq E := Classical.decEq E
  obtain ⟨A, hAfin, hAS⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hAm : IsCombinatorialManifold 2 A :=
    (show IsPLSphere 2 A.space from hAS.symm ▸ hS).isCombinatorialManifold
  have hAw := hAm.isCombinatorialManifoldWithBoundary
  have hKA : K ⊆ A.space := (hKU.trans inter_subset_left).trans_eq hAS.symm
  obtain ⟨A', L, hA'A, hA'fin, hLA', hL, hLU, hneigh⟩ :=
    hAw.exists_isSubdivision_neighborhood hK hKA hU (hKU.trans inter_subset_right)
  letI : Finite A'.faces := hA'fin.to_subtype
  letI : Finite L.faces := (hA'fin.subset hLA').to_subtype
  have hLA : L.space ⊆ A.space := (space_mono_of_faces_subset hLA').trans hA'A.space_eq.subset
  have hKL : K ⊆ L.space := by
    intro x hx
    exact mem_of_mem_nhdsWithin (hKA hx) (hneigh x hx)
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  let M := restrict L (connectedComponentIn L.space x₀)
  letI : Finite M.faces := (restrict_faces_finite L _).to_subtype
  have hMspace : M.space = connectedComponentIn L.space x₀ :=
    restrict_connectedComponentIn_space L x₀
  have hM : IsCombinatorialManifoldWithBoundary 2 M := hL.restrict_connectedComponentIn x₀
  have hMc : IsConnected M.space := by
    rw [hMspace]
    exact isConnected_connectedComponentIn_iff.mpr (hKL hx₀)
  have hKM : K ⊆ M.space := by
    rw [hMspace]
    exact hconn.isPreconnected.subset_connectedComponentIn hx₀ hKL
  have hML : M.space ⊆ L.space := space_mono_of_faces_subset (restrict_faces_subset L _)
  have hMS : M.space ⊆ S := hML.trans (hLA.trans_eq hAS)
  have hKbd : Disjoint K (boundaryComplex 2 M).space := by
    apply disjoint_left.mpr
    intro x hx hxb
    change x ∈ (boundaryComplex 2 (restrict L (connectedComponentIn L.space x₀))).space at hxb
    rw [boundaryComplex_space_restrict_connectedComponentIn] at hxb
    have hxbA := (mem_boundaryComplex_space_iff_of_space_mem_nhdsWithin A L hAw hL hLA
      (hKL hx) (hneigh x hx)).mp hxb.1
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 A).mem_space_iff.mp hxbA
    rw [hAm.boundaryComplex_faces_eq_empty A] at hs
    exact hs.elim
  let G := boundaryComplex 2 M
  letI : Finite G.faces := (boundaryComplex_faces_finite 2 M).to_subtype
  have hGM : G.space ⊆ M.space := boundaryComplex_space_subset 2 M
  obtain ⟨C, hCfin, hCcircle, hCdis, hCcover⟩ :=
    exists_finite_isPLSphere_decomposition_of_isPLSphere_two hS G
      (isCombinatorialManifold_boundaryComplex M hM) (hGM.trans hMS)
  have hGsub (J : C) : J.val ⊆ G.space :=
    (subset_sUnion_of_mem J.property).trans_eq hCcover.symm
  have hExt (J : C) := exists_exterior_cap
    hS M hM hMc.isPreconnected hMS (hCcircle J.val J.property) (hGsub J)
  choose F r hr hFS hrJ hFM using hExt
  have hbound : M.space ∩ closure (S \ M.space) = G.space := by
    rw [← hAS]
    apply inter_closure_sdiff_eq_boundaryComplex_of_disjoint_boundary A M hAw hM (hML.trans hLA)
    apply disjoint_left.mpr
    intro x _ hx
    obtain ⟨s, hs, _⟩ := (boundaryComplex 2 A).mem_space_iff.mp hx
    rw [hAm.boundaryComplex_faces_eq_empty A] at hs
    exact hs.elim
  letI : Finite C := hCfin.to_subtype
  have hN (J : C) : ∀ x ∈ J.val, M.space ∪ F J ∈ 𝓝[S] x := by
    let Other := {H : C // H ≠ J}
    let O : Set E := (⋃ H : Other, H.val.val)ᶜ
    have hO : IsOpen O := (isClosed_iUnion_of_finite fun H : Other =>
      (hCcircle H.val.val H.val.property).isPolyhedron.isClosed).isOpen_compl
    have hJO : J.val ⊆ O := by
      intro x hx hxO
      obtain ⟨H, hxH⟩ := mem_iUnion.mp hxO
      exact disjoint_left.mp (hCdis J.property H.val.property
        (fun e => H.property (Subtype.ext e.symm))) hx hxH
    have hOB : O ∩ G.space = J.val := by
      refine Subset.antisymm ?_ ?_
      · intro x hx
        obtain ⟨H, hHC, hxH⟩ := mem_sUnion.mp (hCcover.subset hx.2)
        by_cases h : H = J.val
        · exact h ▸ hxH
        · let H' : Other := ⟨⟨H, hHC⟩, fun he => h (congrArg Subtype.val he)⟩
          exact (hx.1 (mem_iUnion.mpr ⟨H', hxH⟩)).elim
      · intro x hx
        exact ⟨hJO hx, hGsub J hx⟩
    exact cap_neighborhood hS (isPolyhedron_space M).isClosed hMS
      hM.space_subset_closure_sdiff_boundaryComplex_space hbound
      (hCcircle J.val J.property) (hGsub J) (hr J) (hFS J) (hrJ J) (hFM J)
      hO hJO hOB
  let Q : Set E := M.space ∪ ⋃ J : C, F J
  have hMQ : M.space ⊆ Q := subset_union_left
  have hFQ (J : C) : F J ⊆ Q := fun x hx => Or.inr (mem_iUnion.mpr ⟨J,hx⟩)
  have hQcl : IsClosed Q := (isPolyhedron_space M).isClosed.union
    (isClosed_iUnion_of_finite fun J => (show IsPLBall 2 (F J) from ⟨r J, hr J⟩).isPolyhedron.isClosed)
  have hQcover : S ⊆ Q ∪ closure (S \ Q) := by
    intro x hx
    by_cases hxQ : x ∈ Q
    · exact Or.inl hxQ
    · exact Or.inr (subset_closure ⟨hx,hxQ⟩)
  have hQoutM : S \ Q ⊆ S \ M.space :=
    fun _ hx => ⟨hx.1, fun hxM => hx.2 (hMQ hxM)⟩
  have hQoutF (J : C) : S \ Q ⊆ S \ F J :=
    fun _ hx => ⟨hx.1, fun hxF => hx.2 (hFQ J hxF)⟩
  have hQdis : S ∩ (Q ∩ closure (S \ Q)) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hxS,hxQ,hxcl⟩
    by_cases hxM : x ∈ M.space
    · have hxBd : x ∈ G.space := hbound.subset ⟨hxM, closure_mono hQoutM hxcl⟩
      obtain ⟨J, hJC, hxJ⟩ := mem_sUnion.mp (hCcover.subset hxBd)
      obtain ⟨O, hO, hxO, hOsub⟩ := mem_nhdsWithin.mp (hN ⟨J,hJC⟩ x hxJ)
      obtain ⟨y, hyO, hyS, hyQ⟩ := mem_closure_iff.mp hxcl O hO hxO
      exact hyQ ((union_subset hMQ (hFQ ⟨J,hJC⟩)) (hOsub ⟨hyO,hyS⟩))
    · obtain ⟨J,hxF⟩ := mem_iUnion.mp (hxQ.resolve_left hxM)
      have hxFr := (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary (hr J) (hFS J)).subset
        ⟨hxF, closure_mono (hQoutF J) hxcl⟩
      exact hxM ((hFM J).symm.subset ((hrJ J).subset hxFr)).2
  have hSQ : S ⊆ Q := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hS.isConnected.isPreconnected
      Q (closure (S \ Q)) hQcl isClosed_closure hQcover hQdis with h | h
    · exact h
    · exact (eq_empty_iff_forall_notMem.mp hQdis x₀
        ⟨hMS (hKM hx₀), hMQ (hKM hx₀), h (hMS (hKM hx₀))⟩).elim
  obtain ⟨z, hzS, hzV⟩ := hproper
  have hzM : z ∉ M.space := fun hz => hzV (hUV (hLU (hML hz)))
  obtain ⟨i,hzF⟩ := mem_iUnion.mp ((hSQ hzS).resolve_left hzM)
  let J := i.val
  have hJ : IsPLSphere 1 J := hCcircle J i.property
  have hJG : J ⊆ G.space := hGsub i
  have hJU : J ⊆ S ∩ U := fun x hx =>
    ⟨hMS (hGM (hJG hx)), hLU (hML (hGM (hJG hx)))⟩
  obtain ⟨D, q, hq, hDSV, hqJ⟩ :=
    BingOpenSphereIntrinsicDisk.exists_PL_disk_in_open_sphere_of_nullhomotopic
      hS hV hJ (hJU.trans (inter_subset_inter_right S hUV)) (hfill hJ hJU)
  have hDS : D ⊆ S := hDSV.trans inter_subset_left
  have hJD : J ⊆ D := by
    rw [← hqJ, ← hq.image_eq]
    exact image_mono fun _ hx => hx.1
  have hEmeet : F i ∩ closure (S \ F i) = J :=
    (hS.inter_closure_sdiff_eq_image_stdSimplexBoundary (hr i) (hFS i)).trans (hrJ i)
  have hzi : z ∉ closure (S \ F i) := fun hz =>
    hzM ((hFM i).symm.subset (hEmeet.subset ⟨hzF,hz⟩)).2
  have hEclosed : IsClosed (F i) :=
    (show IsPLBall 2 (F i) from ⟨r i, hr i⟩).isPolyhedron.isClosed
  have hXc := hS.isConnected_sdiff_of_isPLBall_two ⟨q, hq⟩ hDS
  have hXcover : S \ D ⊆ F i ∪ closure (S \ F i) := by
    intro x hx
    by_cases hxE : x ∈ F i
    · exact Or.inl hxE
    · exact Or.inr (subset_closure ⟨hx.1, hxE⟩)
  have hXdis : (S \ D) ∩ (F i ∩ closure (S \ F i)) = ∅ := by
    rw [hEmeet]
    exact eq_empty_iff_forall_notMem.mpr fun x hx => hx.1.2 (hJD hx.2)
  have hzX : z ∈ S \ D := ⟨hzS, fun hz => hzV (hDSV hz).2⟩
  have hXE : S \ D ⊆ F i := by
    rcases isPreconnected_iff_subset_of_disjoint_closed.mp hXc.isPreconnected
      (F i) (closure (S \ F i)) hEclosed isClosed_closure hXcover hXdis with h | h
    · exact h
    · exact (hzi (h hzX)).elim
  have hMD : M.space ⊆ D := by
    intro x hx
    by_contra hxD
    have hxE := hXE ⟨hMS hx, hxD⟩
    exact hxD (hJD ((hFM i).subset ⟨hxE, hx⟩))
  have hKint : K ⊆ D \ q '' stdSimplexBoundary 2 := by
    intro x hx
    exact ⟨hMD (hKM hx), fun hxJ => disjoint_left.mp hKbd hx (hJG (hqJ.subset hxJ))⟩
  refine ⟨D, q, hq, hDSV, hKint, ?_⟩
  intro x hx
  have hcl : x ∉ closure (S \ D) := fun hxcl =>
    (hKint hx).2 ((hS.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hDS).subset
      ⟨(hKint hx).1, hxcl⟩)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (isClosed_closure.isOpen_compl.mem_nhds hcl)] with y hyS hynot
  by_contra hyD
  exact hynot (subset_closure ⟨hyS, hyD⟩)

/-- The trace can be disconnected if all its points can be joined in the
smaller window. The resulting disk contains the full trace at once. -/
theorem exists_disk_engulfing_trace_of_joinedIn
    {S U V K : Set E} (hS : IsPLSphere 2 S) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ⊆ V) (hK : IsCompact K) (hne : K.Nonempty) (hKU : K ⊆ S ∩ U)
    (hproper : (S \ V).Nonempty)
    (hjoin : ∀ x ∈ K, ∀ y ∈ K, JoinedIn (S ∩ U) x y)
    (hfill : ∀ {J : Set E} (_ : IsPLSphere 1 J) (hJU : J ⊆ S ∩ U),
      (inc (hJU.trans (inter_subset_inter_right S hUV))).Nullhomotopic) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S ∩ V ∧
      K ⊆ D \ q '' stdSimplexBoundary 2 ∧ ∀ x ∈ K, D ∈ 𝓝[S] x := by
  classical
  obtain ⟨A, hAfin, hAS⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hAm : IsCombinatorialManifold 2 A :=
    (show IsPLSphere 2 A.space from hAS.symm ▸ hS).isCombinatorialManifold
  have hlocal (x : K) : ∃ B O : Set E, IsPLBall 2 B ∧ B ⊆ S ∩ U ∧
      IsOpen O ∧ x.val ∈ O ∧ O ∩ S ⊆ B := by
    obtain ⟨B, hB, hBU, hBn⟩ := hAm.exists_isPLBall_subset_of_mem_nhds
      (hAS.symm.subset (hKU x.property).1) (hU.mem_nhds (hKU x.property).2)
    have hBn' : B ∈ 𝓝[S] x.val := by rwa [← hAS]
    obtain ⟨O, hO, hxO, hOB⟩ := mem_nhdsWithin.mp hBn'
    exact ⟨B, O, hB, hAS ▸ hBU, hO, hxO, hOB⟩
  choose B O hB hBU hO hxO hOB using hlocal
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover O hO
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩)
  obtain ⟨x₀, hx₀⟩ := hne
  let j (x : K) : JoinedIn (S ∩ U) x₀ x.val := hjoin x₀ hx₀ x.val x.property
  let P (x : K) : Set E := B x ∪ range (j x).somePath
  have hxB (x : K) : x.val ∈ B x := hOB x ⟨hxO x, (hKU x.property).1⟩
  have hP₀ (x : K) : x₀ ∈ P x :=
    Or.inr ⟨0, (j x).somePath.source⟩
  have hPc (x : K) : IsCompact (P x) :=
    (hB x).isPolyhedron.isCompact.union (isCompact_range (j x).somePath.continuous)
  have hPconn (x : K) : IsPreconnected (P x) :=
    (hB x).isConnected.isPreconnected.union x.val (hxB x)
      ⟨1, (j x).somePath.target⟩
      (isConnected_range (j x).somePath.continuous).isPreconnected
  have hPU (x : K) : P x ⊆ S ∩ U :=
    union_subset (hBU x) (range_subset_iff.mpr (j x).somePath_mem)
  let t : Finset K := insert ⟨x₀, hx₀⟩ s
  let Q : Set E := ⋃ x ∈ t, P x
  have hxQ : x₀ ∈ Q := mem_iUnion₂.mpr
    ⟨⟨x₀, hx₀⟩, Finset.mem_insert_self _ _, hP₀ ⟨x₀, hx₀⟩⟩
  have hQc : IsCompact Q := t.isCompact_biUnion (fun x _ => hPc x)
  have hQconn : IsConnected Q := by
    refine ⟨⟨x₀, hxQ⟩, ?_⟩
    have h : IsPreconnected (⋃ x : t, P x.val) :=
      isPreconnected_iUnion ⟨x₀, mem_iInter.mpr (fun x => hP₀ x.val)⟩
        (fun x => hPconn x.val)
    convert h using 1
    ext x
    simp [Q]
  have hKQ : K ⊆ Q := by
    intro x hx
    obtain ⟨a, ha, hxOa⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion₂.mpr
      ⟨a, Finset.mem_insert_of_mem ha, Or.inl (hOB a ⟨hxOa, (hKU hx).1⟩)⟩
  have hQU : Q ⊆ S ∩ U := by
    intro x hx
    obtain ⟨a, _, hxa⟩ := mem_iUnion₂.mp hx
    exact hPU a hxa
  obtain ⟨D, q, hq, hDV, hQint, hQn⟩ :=
    exists_disk_engulfing_connected_trace hS hU hV hUV hQc hQconn hQU hproper hfill
  exact ⟨D, q, hq, hDV, hKQ.trans hQint, fun x hx => hQn x (hKQ hx)⟩

/-- Apply the window controls to every point of the actual closed-ball trace. -/
theorem exists_disk_engulfing_closedBall_trace
    {S V : Set E} {z : E} {r d : ℝ} (hS : IsPLSphere 2 S) (hV : IsOpen V)
    (hrd : r < d) (hdV : Metric.ball z d ⊆ V)
    (hne : (S ∩ Metric.closedBall z r).Nonempty) (hproper : (S \ V).Nonempty)
    (hjoin : ∀ x ∈ S ∩ Metric.closedBall z r, ∀ y ∈ S ∩ Metric.closedBall z r,
      JoinedIn (S ∩ Metric.ball z d) x y)
    (hloop : ∀ γ : C(loopCircle, ↥(S ∩ Metric.ball z d)),
      ((inc (inter_subset_inter_right S hdV)).comp γ).Nullhomotopic) :
    ∃ (D : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ S ∩ V ∧
      S ∩ Metric.closedBall z r ⊆ D \ q '' stdSimplexBoundary 2 ∧
      ∀ x ∈ S ∩ Metric.closedBall z r, D ∈ 𝓝[S] x := by
  have hsub : S ∩ Metric.closedBall z r ⊆ S ∩ Metric.ball z d := fun _ hx =>
    ⟨hx.1, Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hx.2).trans_lt hrd)⟩
  apply exists_disk_engulfing_trace_of_joinedIn hS Metric.isOpen_ball hV hdV
    (hS.isPolyhedron.isCompact.inter_right Metric.isClosed_closedBall) hne hsub hproper hjoin
  intro J hJ hJU
  obtain ⟨b⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let γ : C(loopCircle, ↥(S ∩ Metric.ball z d)) := (inc hJU).comp (b : C(loopCircle, J))
  have h := (hloop γ).comp_left (b.symm : C(J, loopCircle))
  have heq : ((inc (inter_subset_inter_right S hdV)).comp γ).comp (b.symm : C(J, loopCircle)) =
      inc (hJU.trans (inter_subset_inter_right S hdV)) := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    change (b (b.symm x) : E) = (x : E)
    rw [b.apply_symm_apply]
  exact heq ▸ h

end RauzyN4.BingTerminalPatchEngulfing
