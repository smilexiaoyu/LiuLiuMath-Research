import RauzyN4.BingDiskBoundaryTube
import RauzyN4.BingInnerDiskSelection
import RauzyN4.MarkedBoundaryDiskAttachment

/-!
Controlled repair of a singular disk with an unchanged clean outer
collar.  The ambient barrier, its exact annular trace, the inner source
disk, the marked Dehn disk, and the final boundary reparametrization are
all constructed internally.

The geometric premises describe the given map: it differs from the
original embedded PL disk only on a compact core, and neither that core
nor its image meets the original rim.  No desired embedded filling,
ambient collar, barrier, or containing three-manifold is an input.

A closed retained set may also be prescribed.  If the singular image
meets it only on the original rim, the repaired disk has the same
intersection with that set.  The support is the original open U.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCleanCollarRepair

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem reverse_interval :
    IsPLHomeomorphOn (fun t : ℝ => 1 - t) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) isHPolytope_Icc)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change 1 - t ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [ht.1, ht.2]
  · intro s _ t _ hst
    change 1 - s = 1 - t at hst
    linarith
  · intro t ht
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    change 1 - (1 - t) = t
    ring

/-- Glue a disk to an actual parametrized annulus after constructing the
circle-factor change that fixes the common rim pointwise. -/
theorem exists_disk_union_of_cylinder_ends
    {A D J C : Set E} {phi : (Fin 3 → ℝ) × ℝ → E}
    (hphi : IsPLHomeomorphOn phi (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) A)
    (hzero : phi '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = J)
    (hone : phi '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) = C)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hrJ : r '' stdSimplexBoundary 2 = J) (hAD : A ∩ D = J) :
    ∃ q : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (D ∪ A) ∧
      q '' stdSimplexBoundary 2 = C := by
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  let g : (Fin 3 → ℝ) → E := fun x => phi (x, 0)
  have hg : IsPLHomeomorphOn g (stdSimplexBoundary 2) J := by
    rw [← hzero]
    exact (hstd.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ)).trans
      (hphi.restrict (isPolyhedron_prod_singleton hstd.isPolyhedron (0 : ℝ))
        (fun z hz => ⟨hz.1, hz.2.symm ▸ ⟨le_rfl, zero_le_one⟩⟩))
  let rho : E × ℝ → E := phi ∘ Prod.map (Function.invFunOn g (stdSimplexBoundary 2)) id
  have hrho : IsPLHomeomorphOn rho (J ×ˢ Icc (0 : ℝ) 1) A :=
    (hg.symm.prodMap isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id).trans hphi
  have hrho0 : ∀ x ∈ J, rho (x, 0) = x := by
    intro x hx
    exact hg.bijOn.invOn_invFunOn.2 hx
  have hrho1 : rho '' (J ×ˢ {(1 : ℝ)}) = C := by
    rw [← hone]
    apply Subset.antisymm
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨(Function.invFunOn g (stdSimplexBoundary 2) x, t),
        ⟨hg.bijOn.surjOn.mapsTo_invFunOn hx, ht⟩, rfl⟩
    · rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      refine ⟨(g x, t), ⟨hg.bijOn.mapsTo hx, ht⟩, ?_⟩
      change phi (Function.invFunOn g (stdSimplexBoundary 2) (g x), t) = phi (x, t)
      rw [hg.bijOn.invOn_invFunOn.1 hx]
  obtain ⟨q, hq, hqb, -⟩ := hr.exists_isPLHomeomorphOn_union_collar zero_lt_one
    (by simpa only [hrJ] using hrho)
    (by simpa only [hrJ] using hrho0) (hAD.trans hrJ.symm)
  exact ⟨q, hq, by rw [hqb, hrJ, hrho1]⟩

/-- The named boundary component J of an actual annulus is recognized
from its PL-circle structure.  Reversing the parameter when necessary
gives an actual disk union with the other named rim C. -/
theorem exists_disk_union_of_annulus_boundary
    (Q : Geometry.SimplicialComplex ℝ E) [Finite Q.faces]
    {phi : (Fin 3 → ℝ) × ℝ → E}
    (hphi : IsPLHomeomorphOn phi (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) Q.space)
    {J C D : Set E} (hJ : IsPLSphere 1 J) (hCJ : Disjoint C J)
    (hboundary : (boundaryComplex 2 Q).space = C ∪ J)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (hrJ : r '' stdSimplexBoundary 2 = J) (hQD : Q.space ∩ D = J) :
    ∃ q : (Fin 3 → ℝ) → E,
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (D ∪ Q.space) ∧
      q '' stdSimplexBoundary 2 = C := by
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  let E0 := phi '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)})
  let E1 := phi '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})
  have hend (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      IsPLSphere 1 (phi '' (stdSimplexBoundary 2 ×ˢ {t})) := by
    exact hstd.of_isPLHomeomorphOn
      ((hstd.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
        (hphi.restrict (isPolyhedron_prod_singleton hstd.isPolyhedron t)
          (fun z hz => ⟨hz.1, hz.2.symm ▸ ht⟩)))
  have hE0 : IsPLSphere 1 E0 := hend 0 ⟨le_rfl, zero_le_one⟩
  have hE1 : IsPLSphere 1 E1 := hend 1 ⟨zero_le_one, le_rfl⟩
  have h01 : Disjoint E0 E1 := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
    have hp0 : p.2 = 0 := hp.2
    have hq1 : q.2 = 1 := hq.2
    have hpdom : p ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨hp.1, ?_⟩
      rw [hp0]
      exact ⟨le_rfl, zero_le_one⟩
    have hqdom : q ∈ stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1 := by
      refine ⟨hq.1, ?_⟩
      rw [hq1]
      exact ⟨zero_le_one, le_rfl⟩
    have hpq := hphi.bijOn.injOn hpdom hqdom (hpx.trans hqx.symm)
    exact zero_ne_one (hp0.symm.trans ((congrArg Prod.snd hpq).trans hq1))
  have hcover : C ∪ J = E0 ∪ E1 := by
    rw [← hboundary, (PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus Q hphi).2]
    have hpair : stdSimplexBoundary 2 ×ˢ ({0, 1} : Set ℝ) =
        (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∪
          (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) := by
      ext p
      simp only [mem_prod, mem_insert_iff, mem_singleton_iff, mem_union]
      tauto
    rw [hpair, image_union]
  have hJcover : J ⊆ E0 ∪ E1 := subset_union_right.trans hcover.subset
  have hJdis : J ∩ (E0 ∩ E1) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro x ⟨-, hx0, hx1⟩
    exact disjoint_left.mp h01 hx0 hx1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hJ.isConnected.isPreconnected
      E0 E1 hE0.isPolyhedron.isClosed hE1.isPolyhedron.isClosed hJcover hJdis with h | h
  · have hJE0 : J = E0 := eq_of_subset_of_isPLSphere_one hJ hE0 h
    have hCE1 : C = E1 := by
      apply Subset.antisymm
      · intro x hxC
        rcases hcover.subset (Or.inl hxC) with hx0 | hx1
        · exact (disjoint_left.mp hCJ hxC (hJE0.symm.subset hx0)).elim
        · exact hx1
      · intro x hx1
        rcases hcover.symm.subset (Or.inr hx1) with hxC | hxJ
        · exact hxC
        · exact (disjoint_left.mp h01 (hJE0.subset hxJ) hx1).elim
    exact exists_disk_union_of_cylinder_ends hphi hJE0.symm hCE1.symm hr hrJ hQD
  · have hJE1 : J = E1 := eq_of_subset_of_isPLSphere_one hJ hE1 h
    have hCE0 : C = E0 := by
      apply Subset.antisymm
      · intro x hxC
        rcases hcover.subset (Or.inl hxC) with hx0 | hx1
        · exact hx0
        · exact (disjoint_left.mp hCJ hxC (hJE1.symm.subset hx1)).elim
      · intro x hx0
        rcases hcover.symm.subset (Or.inl hx0) with hxC | hxJ
        · exact hxC
        · exact (disjoint_left.mp h01 hx0 (hJE1.subset hxJ)).elim
    let psi := phi ∘ Prod.map id (fun t : ℝ => 1 - t)
    have hpsi : IsPLHomeomorphOn psi
        (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) Q.space :=
      (hstd.isPolyhedron.isPLHomeomorphOn_id.prodMap reverse_interval).trans hphi
    have hpsi0 : psi '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) = J := by
      change (phi ∘ Prod.map id (fun t : ℝ => 1 - t)) '' _ = J
      rw [image_comp, prodMap_image_prod, image_id, image_singleton, sub_zero]
      exact hJE1.symm
    have hpsi1 : psi '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) = C := by
      change (phi ∘ Prod.map id (fun t : ℝ => 1 - t)) '' _ = C
      rw [image_comp, prodMap_image_prod, image_id, image_singleton, sub_self]
      exact hCE0.symm
    exact exists_disk_union_of_cylinder_ends hpsi hpsi0 hpsi1 hr hrJ hQD

/-- An actual compact-core repair.  The output has the originally
specified boundary parameters, lies in the original open U, and meets
the closed retained set precisely along the original rim's intersection
with that set.  Every intermediate three-manifold is constructed. -/
theorem exists_repair_of_compact_core
    (hdim : Module.finrank ℝ E = 3)
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsPLBall 2 S.space)
    {K R U : Set E} {f : E → E} {gamma : (Fin 3 → ℝ) → E}
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) (boundaryComplex 2 S).space)
    (hK : IsCompact K) (hKS : K ⊆ S.space)
    (hCK : Disjoint (boundaryComplex 2 S).space K)
    (hCfK : Disjoint (boundaryComplex 2 S).space (f '' K))
    (hf : ContinuousOn f S.space) (hfix : EqOn f id (S.space \ K))
    (hU : IsOpen U) (hfU : MapsTo f S.space U)
    (hR : IsClosed R) (hfR : (f '' S.space) ∩ R ⊆ (boundaryComplex 2 S).space) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ R = (boundaryComplex 2 S).space ∩ R ∧
      EqOn r gamma (stdSimplexBoundary 2) := by
  let C := (boundaryComplex 2 S).space
  have hCS : C ⊆ S.space := boundaryComplex_space_subset 2 S
  have hfixC : EqOn f id C := by
    intro x hx
    exact hfix ⟨hCS hx, fun hxK => disjoint_left.mp hCK hx hxK⟩
  have hCU : C ⊆ U := by
    intro x hx
    have hxu := hfU (hCS hx)
    rwa [hfixC hx] at hxu
  have hfK : IsCompact (f '' K) := hK.image_of_continuousOn (hf.mono hKS)
  let V := U ∩ (K ∪ f '' K)ᶜ
  have hV : IsOpen V := hU.inter (hK.union hfK).isClosed.isOpen_compl
  have hCV : C ⊆ V := by
    intro x hx
    exact ⟨hCU hx, fun hxbad => hxbad.elim
      (fun hxK => disjoint_left.mp hCK hx hxK)
      (fun hxfK => disjoint_left.mp hCfK hx hxfK)⟩
  obtain ⟨N, Q, J, hNfin, hQfin, hN, hQ, hNV, htrace, hCint,
      hJ, hCJ, hQbd, hQbdN, -, phi, hphi⟩ :=
    BingDiskBoundaryTube.exists_actual_disk_boundary_tube hdim S hS hV hCV
  letI : Finite N.faces := hNfin.to_subtype
  letI : Finite Q.faces := hQfin.to_subtype
  have hNK : Disjoint N.space K :=
    disjoint_left.mpr fun x hxN hxK => (hNV hxN).2 (Or.inl hxK)
  have hNfK : Disjoint N.space (f '' K) :=
    disjoint_left.mpr fun x hxN hxfK => (hNV hxN).2 (Or.inr hxfK)
  have hQN : Q.space ⊆ N.space := htrace.symm.subset.trans inter_subset_left
  have hQS : Q.space ⊆ S.space := htrace.symm.subset.trans inter_subset_right
  have hCQ : C ⊆ Q.space := fun x hx => htrace.subset ⟨interior_subset (hCint hx), hCS hx⟩
  have hJQ : J ⊆ Q.space :=
    (subset_union_right.trans hQbd.symm.subset).trans (boundaryComplex_space_subset 2 Q)
  have hQfix : EqOn f id Q.space := by
    intro x hx
    exact hfix ⟨hQS hx, fun hxK => disjoint_left.mp hNK (hQN hx) hxK⟩
  have hQfS : Q.space ⊆ f '' S.space :=
    fun x hx => ⟨x, hQS hx, hQfix hx⟩
  have hQR : Q.space ∩ R = C ∩ R := by
    apply Subset.antisymm
    · rintro x ⟨hxQ, hxR⟩
      exact ⟨hfR ⟨hQfS hxQ, hxR⟩, hxR⟩
    · rintro x ⟨hxC, hxR⟩
      exact ⟨hCQ hxC, hxR⟩
  have hstd : IsPLSphere 1 (stdSimplexBoundary 2) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  have hQconn : IsPreconnected Q.space := by
    rw [← hphi.image_eq]
    exact ((hstd.isConnected.prod (isConnected_Icc (show (0 : ℝ) ≤ 1 from zero_le_one))).image
      phi hphi.isPiecewiseAffineOn.continuousOn).isPreconnected
  obtain ⟨D0, r0, hr0, hD0S, hr0J, hD0Q, hD0C⟩ :=
    BingInnerDiskSelection.exists_inner_disk_of_boundary_band S Q hS hQ hQconn hQS
      hJ hQbd hCJ.symm
  have hD0N : D0 ∩ N.space = J := by
    rw [← hD0Q]
    apply Subset.antisymm
    · rintro x ⟨hxD, hxN⟩
      exact ⟨hxD, htrace.subset ⟨hxN, hD0S hxD⟩⟩
    · rintro x ⟨hxD, hxQ⟩
      exact ⟨hxD, hQN hxQ⟩
  obtain ⟨hfilltrace, hfixJ⟩ := BingInnerDiskSelection.filling_trace_of_fixed_outside_core
    hD0S hD0N hfix hNK hNfK
  have hr0boundary : IsPLHomeomorphOn r0 (stdSimplexBoundary 2) J := by
    rw [← hr0J]
    exact hr0.restrict hstd.isPolyhedron (fun _ hz => hz.1)
  let f0 := f ∘ r0
  have hf0 : ContinuousOn f0 (stdSimplex ℝ (Fin 3)) :=
    hf.comp hr0.isPiecewiseAffineOn.continuousOn (hr0.bijOn.mapsTo.mono_right hD0S)
  have hf0image : f0 '' stdSimplex ℝ (Fin 3) = f '' D0 := by
    rw [image_comp, hr0.image_eq]
  have hf0fix : EqOn f0 r0 (stdSimplexBoundary 2) := by
    intro z hz
    exact hfixJ (hr0boundary.bijOn.mapsTo hz)
  have hf0UR : MapsTo f0 (stdSimplex ℝ (Fin 3)) (U \ R) := by
    intro z hz
    have hzD : r0 z ∈ D0 := hr0.bijOn.mapsTo hz
    refine ⟨hfU (hD0S hzD), ?_⟩
    intro hzR
    have hzC : f (r0 z) ∈ C := hfR ⟨mem_image_of_mem f (hD0S hzD), hzR⟩
    have hzJ : f (r0 z) ∈ J :=
      hfilltrace ⟨mem_image_of_mem f hzD, interior_subset (hCint hzC)⟩
    exact disjoint_left.mp hCJ hzC hzJ
  have hJbdN : J ⊆ (boundaryComplex 3 N).space := hQbdN.symm.subset.trans inter_subset_right
  have hf0contact : (f0 '' stdSimplex ℝ (Fin 3)) ∩ N.space ⊆
      (boundaryComplex 3 N).space := by
    rw [hf0image]
    exact hfilltrace.trans hJbdN
  obtain ⟨Dinner, rinner, hrinner, hDinnerUR, hDinnerN, hrinnerfix⟩ :=
    BingBoundaryBarrierCapture.exists_controlled_disk_of_boundary_barrier hdim N hN
      hr0boundary hf0 (hU.sdiff hR) hf0UR hf0fix hJbdN hf0contact
  have hrinnerJ : rinner '' stdSimplexBoundary 2 = J := hrinnerfix.image_eq.trans hr0J
  have hQDinner : Q.space ∩ Dinner = J := by
    apply Subset.antisymm
    · rintro x ⟨hxQ, hxD⟩
      exact hDinnerN.subset ⟨hxD, hQN hxQ⟩
    · intro x hxJ
      exact ⟨hJQ hxJ, (hDinnerN.symm.subset hxJ).1⟩
  obtain ⟨q, hq, hqC⟩ := exists_disk_union_of_annulus_boundary Q hphi hJ hCJ hQbd
    hrinner hrinnerJ hQDinner
  obtain ⟨r, hr, hrfix⟩ := MarkedBoundaryDiskAttachment.reparametrize_disk_boundary hq hgamma hqC
  refine ⟨Dinner ∪ Q.space, r, hr, ?_, ?_, hrfix⟩
  · exact union_subset (hDinnerUR.trans sdiff_subset) (hQN.trans (hNV.trans inter_subset_left))
  · apply Subset.antisymm
    · rintro x ⟨hxD | hxQ, hxR⟩
      · exact ((hDinnerUR hxD).2 hxR).elim
      · exact hQR.subset ⟨hxQ, hxR⟩
    · rintro x ⟨hxC, hxR⟩
      exact ⟨Or.inr (hCQ hxC), hxR⟩

/-- The common proper-repair form: when the retained set contains the
original rim, the repaired disk meets it in exactly that rim. -/
theorem exists_repair_preserving_retained_trace
    (hdim : Module.finrank ℝ E = 3)
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsPLBall 2 S.space)
    {K R U : Set E} {f : E → E} {gamma : (Fin 3 → ℝ) → E}
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) (boundaryComplex 2 S).space)
    (hK : IsCompact K) (hKS : K ⊆ S.space)
    (hCK : Disjoint (boundaryComplex 2 S).space K)
    (hCfK : Disjoint (boundaryComplex 2 S).space (f '' K))
    (hf : ContinuousOn f S.space) (hfix : EqOn f id (S.space \ K))
    (hU : IsOpen U) (hfU : MapsTo f S.space U)
    (hR : IsClosed R) (hfR : (f '' S.space) ∩ R = (boundaryComplex 2 S).space) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ U ∧
      D ∩ R = (boundaryComplex 2 S).space ∧ EqOn r gamma (stdSimplexBoundary 2) := by
  obtain ⟨D, r, hr, hDU, hDR, hrfix⟩ := exists_repair_of_compact_core hdim S hS
    hgamma hK hKS hCK hCfK hf hfix hU hfU hR hfR.subset
  have hCR : (boundaryComplex 2 S).space ⊆ R := hfR.symm.subset.trans inter_subset_right
  exact ⟨D, r, hr, hDU, hDR.trans (inter_eq_left.mpr hCR), hrfix⟩

end RauzyN4.BingCleanCollarRepair
