import RauzyN4.NullBoundaryLoopDisk
import RauzyN4.MarkedBoundaryDiskAttachment

/-!
The actual marked boundary Dehn disk consumer.  The prescribed simple
PL circle supplies its own surface bicollar.  Its smaller central band
is the buffer for the pinned disk producer.  The resulting essential
rim is first joined to the outer rim and then to the prescribed central
circle.  No disk, auxiliary annulus, or collar is supplied by the caller.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MarkedNullBoundaryDisk

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem shrunk_bicollar_mem_nhdsSet
    {J W S : Set E} {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    (hW : W ∈ 𝓝ˢ[S] J) :
    ρ '' (J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ∈ 𝓝ˢ[S] J := by
  obtain ⟨O, hO, hJO, hOW⟩ := mem_nhdsSetWithin.mp hW
  have hpoint : ∀ x ∈ J,
      ρ '' (J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ∈ 𝓝[S] x := by
    intro x hx
    have hxP : (x, (0 : ℝ)) ∈ J ×ˢ Icc (-1 : ℝ) 1 := ⟨hx, by norm_num⟩
    have hxW : x ∈ W := hρ0 x hx ▸ hρ.bijOn.mapsTo hxP
    let ψ := Function.invFunOn ρ (J ×ˢ Icc (-1 : ℝ) 1)
    have hψx : ψ x = (x, 0) := by
      exact (congrArg ψ (hρ0 x hx).symm).trans (hρ.bijOn.invOn_invFunOn.1 hxP)
    have hUopen : IsOpen ((univ : Set E) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) :=
      isOpen_univ.prod isOpen_Ioo
    have hψxU : ψ x ∈ (univ : Set E) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2) := by
      rw [hψx]
      exact ⟨mem_univ _, by norm_num⟩
    have hpre : ψ ⁻¹' ((univ : Set E) ×ˢ Ioo (-1 / 2 : ℝ) (1 / 2)) ∈ 𝓝[W] x :=
      (hρ.symm.isPiecewiseAffineOn.continuousOn x hxW) (hUopen.mem_nhds hψxU)
    have hV : ρ '' (J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)) ∈ 𝓝[W] x := by
      apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre)
      intro y hy
      have hyP := hρ.symm.bijOn.mapsTo hy.1
      exact ⟨ψ y, ⟨hyP.1, hy.2.2.1.le, hy.2.2.2.le⟩,
        hρ.bijOn.invOn_invFunOn.2 hy.1⟩
    have hWpoint : W ∈ 𝓝[S] x := mem_nhdsWithin.mpr ⟨O, hO, hJO hx, hOW⟩
    have hle : 𝓝[S] x ≤ 𝓝[W] x :=
      le_inf nhdsWithin_le_nhds (Filter.le_principal_iff.mpr hWpoint)
    exact hle hV
  choose U hUopen hxU hUS using fun x : J => mem_nhdsWithin.mp (hpoint x x.property)
  refine mem_nhdsSetWithin.mpr ⟨⋃ x : J, U x, isOpen_iUnion hUopen, ?_, ?_⟩
  · intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩
  · rintro x ⟨hx, hxS⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    exact hUS j ⟨hj, hxS⟩

private def clampMiddle (t : ℝ) : ℝ := max (-1 / 2) (min (1 / 2) t)

private theorem clampMiddle_mem (t : ℝ) :
    clampMiddle t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := by
  exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

private theorem clampMiddle_eq {t : ℝ} (ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)) :
    clampMiddle t = t := by
  rw [clampMiddle, min_eq_right ht.2, max_eq_right ht.1]

private theorem continuous_clampMiddle : Continuous clampMiddle :=
  continuous_const.max (continuous_const.min continuous_id)

/-- The large bicollar retracts onto its actual smaller central band;
the band in turn retracts onto its prescribed middle circle. -/
private theorem shrunk_bicollar_retractions
    {J W : Set E} (hJ : IsPolyhedron J) {ρ : E × ℝ → E}
    (hρ : IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) W)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x) :
    let V := ρ '' (J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
    ∃ (hJV : J ⊆ V) (hVW : V ⊆ W)
      (ret : C(W, V)) (π : C(V, J)),
      (∀ y : V, ret ⟨y, hVW y.property⟩ = y) ∧
      ∀ x : J, π ⟨x, hJV x.property⟩ = x := by
  intro V
  let P := J ×ˢ Icc (-1 : ℝ) 1
  let Q := J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)
  have hQP : Q ⊆ P := by
    intro p hp
    exact ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hρQ : IsPLHomeomorphOn ρ Q V :=
    hρ.restrict (hJ.prod isHPolytope_Icc.isPolyhedron) hQP
  have hJV : J ⊆ V := fun x hx => ⟨(x, 0), ⟨hx, by norm_num⟩, hρ0 x hx⟩
  have hVW : V ⊆ W := (image_mono hQP).trans hρ.image_eq.subset
  let e : P ≃ₜ W := hρ.homeomorph
  let eQ : Q ≃ₜ V := hρQ.homeomorph
  let m : C(P, Q) :=
    ⟨fun p => ⟨((p : E × ℝ).1, clampMiddle (p : E × ℝ).2),
      p.property.1, clampMiddle_mem _⟩,
      ((continuous_fst.comp continuous_subtype_val).prodMk
        (continuous_clampMiddle.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩
  let ret : C(W, V) := (eQ : C(Q, V)).comp (m.comp (e.symm : C(W, P)))
  let π : C(V, J) :=
    ⟨fun y => ⟨((eQ.symm y : Q) : E × ℝ).1, (eQ.symm y).property.1⟩,
      (continuous_fst.comp (continuous_subtype_val.comp eQ.symm.continuous)).subtype_mk _⟩
  refine ⟨hJV, hVW, ret, π, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨p, hp, rfl⟩ := hy
    have he : e.symm ⟨ρ p, hVW ⟨p, hp, rfl⟩⟩ = ⟨p, hQP hp⟩ :=
      e.symm_apply_apply ⟨p, hQP hp⟩
    change eQ (m (e.symm ⟨ρ p, hVW ⟨p, hp, rfl⟩⟩)) = ⟨ρ p, ⟨p, hp, rfl⟩⟩
    rw [he]
    apply Subtype.ext
    change ρ (p.1, clampMiddle p.2) = ρ p
    rw [clampMiddle_eq hp.2]
  · intro x
    have he : eQ ⟨((x : E), 0), x.property, by norm_num⟩ =
        ⟨x, hJV x.property⟩ := Subtype.ext (hρ0 x x.property)
    apply Subtype.ext
    change ((eQ.symm ⟨x, hJV x.property⟩ : Q) : E × ℝ).1 = (x : E)
    rw [← he, eQ.symm_apply_apply]

private theorem no_disk_of_nonnull_retract
    {A V C : Set E} (hCA : C ⊆ A) (hCV : C ⊆ V) (hVA : V ⊆ A)
    (ret : C(A, V)) (hret : ∀ y : V, ret ⟨y, hVA y.property⟩ = y)
    (hnon : ¬ (ContinuousMap.inclusion hCV).Nullhomotopic) :
    ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ A ∧
        r '' stdSimplexBoundary 2 = C := by
  rintro ⟨D, r, hr, hDA, hrC⟩
  have hCD : C ⊆ D := by
    rw [← hrC]
    rintro y ⟨x, hx, rfl⟩
    exact hr.bijOn.mapsTo hx.1
  letI : ContractibleSpace D := (show IsPLBall 2 D from ⟨r, hr⟩).contractibleSpace
  let b : C(C, D) := ContinuousMap.inclusion hCD
  let g : C(D, V) := ret.comp (ContinuousMap.inclusion hDA)
  have hb : b.Nullhomotopic := by
    simpa only [ContinuousMap.id_comp] using (id_nullhomotopic D).comp_left b
  have heq : g.comp b = ContinuousMap.inclusion hCV := by
    apply ContinuousMap.ext
    intro x
    exact hret ⟨x, hCV x.property⟩
  exact hnon (heq ▸ hb.comp_right g)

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

/-- A specified nullhomotopic PL circle in the actual intrinsic boundary
of the same finite orientable three-manifold bounds an actual proper
PL embedded disk, with precisely the original boundary parameters. -/
theorem exists_proper_disk_of_null_boundary_circle
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {J : Set E} {γ : (Fin 3 → ℝ) → E}
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space)
    (hnull : (ContinuousMap.inclusion
      (hJbd.trans (boundaryComplex_space_subset 3 K))).Nullhomotopic) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      D ∩ (boundaryComplex 3 K).space = J ∧ EqOn r γ (stdSimplexBoundary 2) := by
  let Bd := boundaryComplex 3 K
  letI : Finite Bd.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hBd : IsCombinatorialManifold 2 Bd := isCombinatorialManifold_boundaryComplex K hK
  have horBd : IsOrientable 2 Bd := IsOrientable.boundary K hK hor
  have hJ : IsPLSphere 1 J := ⟨γ, hγ⟩
  obtain ⟨W, ρ, hWpoly, hWbd, _, hWnhds, hρ, hρ0⟩ :=
    hBd.exists_bicollar_of_isPLSphere_one Bd horBd hJ hJbd
      (U := univ) Filter.univ_mem
  let V := ρ '' (J ×ˢ Icc (-1 / 2 : ℝ) (1 / 2))
  obtain ⟨hJV, hVW, ret, π, hret, hπ⟩ :=
    shrunk_bicollar_retractions hJ.isPolyhedron hρ hρ0
  have hVbuffer : V ∈ 𝓝ˢ[Bd.space] J := shrunk_bicollar_mem_nhdsSet hρ hρ0 hWnhds
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let ξ : freeLoop J := e
  have hξnull : ((ContinuousMap.inclusion
      (hJbd.trans (boundaryComplex_space_subset 3 K))).comp ξ).Nullhomotopic :=
    hnull.comp_left ξ
  have hξessential : ¬ ((ContinuousMap.inclusion hJV).comp ξ).Nullhomotopic := by
    intro hn
    have hπξ : π.comp ((ContinuousMap.inclusion hJV).comp ξ) = ξ := by
      apply ContinuousMap.ext
      intro θ
      exact hπ (e θ)
    have heid : ξ.comp (e.symm : C(J, loopCircle)) = ContinuousMap.id J := by
      apply ContinuousMap.ext
      intro x
      exact e.apply_symm_apply x
    have hid : (ContinuousMap.id J).Nullhomotopic := by
      rw [← heid, ← hπξ]
      exact (hn.comp_right π).comp_left (e.symm : C(J, loopCircle))
    letI : ContractibleSpace J := (contractible_iff_id_nullhomotopic J).mpr hid
    obtain ⟨T, hTfin, hTspace⟩ := hJ.isPolyhedron.exists_simplicialComplex
    letI : Finite T.faces := hTfin.to_subtype
    have hTcircle : IsPLSphere 1 T.space := by
      rw [hTspace]
      exact hJ
    have hzero := eulerChar_of_isPLSphere_one T hTcircle
    rw [eulerChar_eq_singular T ℚ, hTspace] at hzero
    have hone : DifferentialGeometry.Homology.eulerChar ℚ (TopCat.of J) = 1 :=
      DifferentialGeometry.Homology.eulerChar_of_contractible ℚ
    omega
  obtain ⟨D, r, hr, hDK, hproper, hRimV, hRimNon⟩ :=
    NullBoundaryLoopDisk.exists_proper_disk_of_null_loop_in_polyhedral_boundary
      K hK hor hJ.isPolyhedron hJ.isConnected hJbd hJV hVbuffer ξ hξnull hξessential
  have hnoDisk : ¬ ∃ (Q : Set E) (q : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q ∧ Q ⊆ W ∧
        q '' stdSimplexBoundary 2 = r '' stdSimplexBoundary 2 :=
    no_disk_of_nonnull_retract (hRimV.trans hVW) hRimV hVW ret hret hRimNon
  have htime : IsPLHomeomorphOn (fun t : ℝ => 2 * t - 1)
      (Icc (0 : ℝ) 1) (Icc (-1 : ℝ) 1) := by
    have h := isPLHomeomorphOn_mul_add_Icc (m := (2 : ℝ)) (c := -1)
      (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    exact h.congr (by intro t _; change 2 * t - 1 = 2 * t + -1; ring)
  let h : (Fin 3 → ℝ) × ℝ → E := ρ ∘ Prod.map γ (fun t : ℝ => 2 * t - 1)
  have hh : IsPLHomeomorphOn h (stdSimplexBoundary 2 ×ˢ Icc (0 : ℝ) 1) W :=
    (hγ.prodMap htime).trans hρ
  let C := ρ '' (J ×ˢ {(1 : ℝ)})
  let k : E → E := fun x => ρ (x, 1)
  have hk : IsPLHomeomorphOn k J C :=
    (hJ.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
      (hρ.restrict (isPolyhedron_prod_singleton hJ.isPolyhedron (1 : ℝ))
        (by rintro p ⟨hp, hpt⟩; exact ⟨hp, by rw [show p.2 = 1 from hpt]; norm_num⟩))
  have hClate : h '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)}) = C := by
    apply Subset.antisymm
    · rintro y ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
      refine ⟨(γ z, 1), ⟨hγ.bijOn.mapsTo hz, rfl⟩, ?_⟩
      change ρ (γ z, 1) = ρ (γ z, 2 * t - 1)
      rw [show t = 1 from ht]
      norm_num
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      obtain ⟨z, hz, hγz⟩ := hγ.bijOn.surjOn hx
      refine ⟨(z, 1), ⟨hz, rfl⟩, ?_⟩
      change ρ (γ z, 2 * (1 : ℝ) - 1) = ρ (x, t)
      rw [hγz, show t = 1 from ht]
      norm_num
  have hVinside : V ⊆ W \ (h '' (stdSimplexBoundary 2 ×ˢ {(0 : ℝ)}) ∪
      h '' (stdSimplexBoundary 2 ×ˢ {(1 : ℝ)})) := by
    intro y hy
    refine ⟨hVW hy, ?_⟩
    obtain ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩ := hy
    have hxt : (x, t) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩
    rintro (⟨⟨z, u⟩, ⟨hz, hu⟩, hzu⟩ | ⟨⟨z, u⟩, ⟨hz, hu⟩, hzu⟩)
    · have hu0 : u = 0 := hu
      change ρ (γ z, 2 * u - 1) = ρ (x, t) at hzu
      rw [hu0] at hzu
      norm_num at hzu
      have heq := hρ.bijOn.injOn ⟨hγ.bijOn.mapsTo hz, by norm_num⟩ hxt hzu
      have heqt := congrArg Prod.snd heq
      linarith [ht.1]
    · have hu1 : u = 1 := hu
      change ρ (γ z, 2 * u - 1) = ρ (x, t) at hzu
      rw [hu1] at hzu
      norm_num at hzu
      have heq := hρ.bijOn.injOn ⟨hγ.bijOn.mapsTo hz, by norm_num⟩ hxt hzu
      have heqt := congrArg Prod.snd heq
      linarith [ht.2]
  have hγC : IsPLHomeomorphOn (k ∘ γ) (stdSimplexBoundary 2) C := hγ.trans hk
  obtain ⟨D₁, r₁, hr₁, hD₁K, hD₁proper, hr₁fix⟩ :=
    MarkedBoundaryDiskAttachment.exists_proper_disk_of_essential_boundary_rim K hK
      hr hDK hproper hh hWbd hClate hγC (hRimV.trans hVinside) hnoDisk
  have hr₁C : r₁ '' stdSimplexBoundary 2 = C := hr₁fix.image_eq.trans hγC.image_eq
  let v := Function.invFunOn k J
  let A := ρ '' (J ×ˢ Icc (0 : ℝ) 1)
  let α : E × ℝ → E := ρ ∘ Prod.map v (fun t : ℝ => 1 - t)
  have hα : IsPLHomeomorphOn α (C ×ˢ Icc (0 : ℝ) 1) A :=
    (hk.symm.prodMap reverse_interval).trans
      (hρ.restrict (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
        (fun p hp => ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2⟩))
  have hα0 : ∀ x ∈ C, α (x, 0) = x := by
    intro x hx
    change ρ (v x, 1 - (0 : ℝ)) = x
    rw [sub_zero]
    exact hk.bijOn.invOn_invFunOn.2 hx
  have hAbd : A ⊆ Bd.space :=
    (image_mono (show J ×ˢ Icc (0 : ℝ) 1 ⊆ J ×ˢ Icc (-1 : ℝ) 1 from
      fun p hp => ⟨hp.1, le_trans (by norm_num) hp.2.1, hp.2.2⟩)).trans
      (hρ.image_eq.subset.trans hWbd)
  have hα1 : α '' (C ×ˢ {(1 : ℝ)}) = J := by
    apply Subset.antisymm
    · rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      change ρ (v x, 1 - t) ∈ J
      rw [show t = 1 from ht, sub_self, hρ0 (v x) (hk.symm.bijOn.mapsTo hx)]
      exact hk.symm.bijOn.mapsTo hx
    · intro x hx
      refine ⟨(k x, 1), ⟨hk.bijOn.mapsTo hx, rfl⟩, ?_⟩
      change ρ (v (k x), 1 - (1 : ℝ)) = x
      have hinv : v (k x) = x := hk.bijOn.invOn_invFunOn.1 hx
      rw [hinv, sub_self, hρ0 x hx]
  have hα' : IsPLHomeomorphOn α ((r₁ '' stdSimplexBoundary 2) ×ˢ Icc (0 : ℝ) 1) A := by
    rw [hr₁C]
    exact hα
  exact MarkedBoundaryDiskAttachment.exists_proper_disk_of_boundary_annulus K hK hr₁ hD₁K
    (hD₁proper.trans hr₁C.symm) hα'
    (fun x hx => hα0 x (hr₁C.subset hx)) hAbd
    (by rw [hr₁C]; exact hα1) hγ

/-- The specified PL boundary parameter, viewed in the same actual
three-manifold. -/
def boundaryParameterMap
    (K : Geometry.SimplicialComplex ℝ E)
    {J : Set E} {γ : (Fin 3 → ℝ) → E}
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space) :
    C(stdSimplexBoundary 2, K.space) :=
  ⟨fun z => ⟨γ z, (boundaryComplex_space_subset 3 K) (hJbd (hγ.bijOn.mapsTo z.property))⟩,
    hγ.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _⟩

/-- The final consumer uses the nullhomotopy of the originally supplied
PL circle map itself.  The filling, all intermediate collars and rims,
and exact final boundary reparametrization are constructed internally. -/
theorem exists_proper_disk_of_null_boundary_parameter
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {J : Set E} {γ : (Fin 3 → ℝ) → E}
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space)
    (hnull : (boundaryParameterMap K hγ hJbd).Nullhomotopic) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      D ∩ (boundaryComplex 3 K).space = J ∧ EqOn r γ (stdSimplexBoundary 2) := by
  let e : (stdSimplexBoundary 2) ≃ₜ J := hγ.homeomorph
  let i : C(J, K.space) := ContinuousMap.inclusion
    (hJbd.trans (boundaryComplex_space_subset 3 K))
  have heq : (boundaryParameterMap K hγ hJbd).comp
      (e.symm : C(J, stdSimplexBoundary 2)) = i := by
    apply ContinuousMap.ext
    intro x
    have h := e.apply_symm_apply x
    exact congrArg i h
  have hi : i.Nullhomotopic := heq ▸ hnull.comp_left (e.symm : C(J, stdSimplexBoundary 2))
  exact exists_proper_disk_of_null_boundary_circle K hK hor hγ hJbd hi

/-- Every other actual wall marking is avoided as a consequence of
properness and its disjointness from the prescribed circle.  The disk
and the avoidance conclusions are not supplied as hypotheses. -/
theorem exists_proper_disk_avoiding_boundary_markings
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hor : IsOrientable 3 K)
    {J : Set E} {γ : (Fin 3 → ℝ) → E}
    (hγ : IsPLHomeomorphOn γ (stdSimplexBoundary 2) J)
    (hJbd : J ⊆ (boundaryComplex 3 K).space)
    (hnull : (boundaryParameterMap K hγ hJbd).Nullhomotopic)
    {ι : Type*} (F : ι → Set E)
    (hFbd : ∀ i, F i ⊆ (boundaryComplex 3 K).space)
    (hJF : ∀ i, Disjoint J (F i)) :
    ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
      D ∩ (boundaryComplex 3 K).space = J ∧ EqOn r γ (stdSimplexBoundary 2) ∧
      ∀ i, Disjoint D (F i) := by
  obtain ⟨D, r, hr, hDK, hproper, hfix⟩ :=
    exists_proper_disk_of_null_boundary_parameter K hK hor hγ hJbd hnull
  refine ⟨D, r, hr, hDK, hproper, hfix, fun i => disjoint_left.mpr ?_⟩
  intro x hxD hxF
  exact disjoint_left.mp (hJF i) (hproper.subset ⟨hxD, hFbd i hxF⟩) hxF

end RauzyN4.MarkedNullBoundaryDisk
