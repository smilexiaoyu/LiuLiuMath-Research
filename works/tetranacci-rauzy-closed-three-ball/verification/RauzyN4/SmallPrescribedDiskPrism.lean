import RauzyN4.PrescribedDiskPrism

/-!
A specified boundary bicollar on the rim of a proper disk is
extended to an actual arbitrarily small proper disk prism inside
the original three-manifold.  Only its width is reduced.  The
middle disk and the complete bicollar parameter are preserved.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SmallPrescribedDiskPrism

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Disk : Set (Fin 3 → ℝ) := stdSimplex ℝ (Fin 3)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Prism : Set ((Fin 3 → ℝ) × ℝ) := Disk ×ˢ Icc (-1 : ℝ) 1

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

private theorem exists_small_parameter_band
    {J B N : Set E} {ρ : E × ℝ → E} (hJ : IsCompact J)
    (hρ : ContinuousOn ρ (J ×ˢ Icc (-1 : ℝ) 1))
    (hmap : MapsTo ρ (J ×ˢ Icc (-1 : ℝ) 1) N)
    (hzero : ∀ x ∈ J, ρ (x, 0) = x)
    (hB : ∀ x ∈ J, B ∈ 𝓝[N] x) :
    ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ ρ '' (J ×ˢ Icc (-ε) ε) ⊆ B := by
  classical
  choose O hO hxO hOB using fun x : J => mem_nhdsWithin.mp (hB x x.property)
  let V := ⋃ x : J, O x
  have hV : IsOpen V := isOpen_iUnion hO
  have hJV : J ⊆ V := fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO ⟨x, hx⟩⟩
  have hVB : V ∩ N ⊆ B := by
    rintro y ⟨hyV, hyN⟩
    obtain ⟨x, hyO⟩ := mem_iUnion.mp hyV
    exact hOB x ⟨hyO, hyN⟩
  obtain ⟨P, hP, hpre⟩ := continuousOn_iff'.mp hρ V hV
  have hcore : J ×ˢ {(0 : ℝ)} ⊆ P := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht0 : t = 0 := ht
    subst t
    have hxV : ρ (x, 0) ∈ V := by
      rw [hzero x hx]
      exact hJV hx
    exact (hpre.subset ⟨hxV, hx, by norm_num⟩).1
  obtain ⟨δ, hδ, hδP⟩ := (hJ.prod isCompact_singleton).exists_cthickening_subset_open hP hcore
  let ε := min δ 1 / 2
  have hε : 0 < ε := half_pos (lt_min hδ zero_lt_one)
  have hεδ : ε ≤ δ := (half_le_self (le_of_lt (lt_min hδ zero_lt_one))).trans (min_le_left δ 1)
  have hε1 : ε < 1 := by
    dsimp only [ε]
    have hm := min_le_right δ (1 : ℝ)
    linarith
  refine ⟨ε, hε, hε1, ?_⟩
  rintro y ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  have hxt : (x, t) ∈ J ×ˢ Icc (-1 : ℝ) 1 :=
    ⟨hx, by linarith [ht.1], by linarith [ht.2]⟩
  have hxtP : (x, t) ∈ P := by
    apply hδP
    apply Metric.mem_cthickening_of_dist_le (x, t) (x, 0) δ (J ×ˢ {(0 : ℝ)}) ⟨hx, rfl⟩
    rw [dist_prod_same_left, Real.dist_eq, sub_zero]
    exact (abs_le.mpr ht).trans hεδ
  exact hVB ⟨(hpre.symm.subset ⟨hxtP, hxt⟩).1, hmap hxt⟩

/-- The only change to the specified boundary bicollar is a single
positive scalar reduction of its width.  All geometric support,
properness and exact middle-disk data are constructed internally. -/
theorem exists_actual_small_prism
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    {D U W : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r Disk D) (hDN : D ⊆ N.space)
    (hproper : D ∩ (boundaryComplex 3 N).space = r '' Circle)
    (hU : IsOpen U) (hDU : D ⊆ U)
    (ρ : E × ℝ → E)
    (hρ : IsPLHomeomorphOn ρ ((r '' Circle) ×ˢ Icc (-1 : ℝ) 1) W)
    (hzero : ∀ x ∈ r '' Circle, ρ (x, 0) = x)
    (hWS : W ⊆ (boundaryComplex 3 N).space) :
    ∃ (P : Set E) (H : (Fin 3 → ℝ) × ℝ → E) (κ : ℝ),
      0 < κ ∧ κ < 1 ∧ IsPLHomeomorphOn H Prism P ∧ P ⊆ N.space ∩ U ∧
      (∀ x ∈ Disk, H (x, 0) = r x) ∧
      (∀ x ∈ Circle, ∀ t ∈ Icc (-1 : ℝ) 1, H (x, t) = ρ (r x, κ * t)) ∧
      (∀ p ∈ Prism, H p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ Circle) ∧
      P ∩ (boundaryComplex 3 N).space = H '' (Circle ×ˢ Icc (-1 : ℝ) 1) := by
  classical
  obtain ⟨B, hBfin, hB, hBN, hBU, hDB, hBnhds, hDfront, _⟩ :=
    hN.exists_isPLBall_neighborhood_of_proper_disk hdim hr hDN hproper hU hDU
  letI : Finite B.faces := hBfin.to_subtype
  let J := r '' Circle
  have hJ : IsPLSphere 1 J := hr.isPLSphere_image_stdSimplexBoundary
  have hJD : J ⊆ D := by
    rintro y ⟨x, hx, rfl⟩
    exact hr.bijOn.mapsTo hx.1
  have hρN : MapsTo ρ (J ×ˢ Icc (-1 : ℝ) 1) N.space :=
    fun _ hp => boundaryComplex_space_subset 3 N (hWS (hρ.bijOn.mapsTo hp))
  obtain ⟨ε, hε, hε1, hsmallB⟩ := exists_small_parameter_band hJ.isPolyhedron.isCompact
    hρ.isPiecewiseAffineOn.continuousOn hρN hzero (fun x hx => hBnhds x (hJD hx))
  have hfrontB : frontier B.space = (boundaryComplex 3 B).space := by
    simpa only [boundaryComplex_eq_canonical] using
      frontier_space_eq_boundaryComplex_space_of_finrank hdim B hB.isCombinatorialManifoldWithBoundary
  have hDbdB : D ∩ (boundaryComplex 3 B).space = J := by
    rw [← hfrontB]
    exact hDfront
  obtain ⟨A, hAfin, hAspace⟩ := (show IsPLBall 2 D from ⟨r, hr⟩).isPolyhedron.exists_simplicialComplex
  letI : Finite A.faces := hAfin.to_subtype
  have hrA : IsPLHomeomorphOn r Disk A.space := by rwa [hAspace]
  have hA : IsPLBall 2 A.space := ⟨r, hrA⟩
  have hAbd : (boundaryComplex 2 A).space = J := by
    simpa only [simplexBoundary_stdVertices_space] using
      boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex A hrA
  have hproperA : A.space ∩ (boundaryComplex 3 B).space = (boundaryComplex 2 A).space := by
    rw [hAspace, hAbd]
    exact hDbdB
  let Wε := ρ '' (J ×ˢ Icc (-ε) ε)
  let ρε : E × ℝ → E := fun p => ρ (p.1, ε * p.2)
  have hscale : IsPLHomeomorphOn (fun t : ℝ => ε * t) (Icc (-1 : ℝ) 1) (Icc (-ε) ε) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc (m := ε) (c := 0)
      (a := -1) (b := 1) (a' := -ε) (b' := ε) hε (by ring) (by ring)
  have hsmall : J ×ˢ Icc (-ε) ε ⊆ J ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hρε : IsPLHomeomorphOn ρε (J ×ˢ Icc (-1 : ℝ) 1) Wε :=
    (hJ.isPolyhedron.isPLHomeomorphOn_id.prodMap hscale).trans
      (hρ.restrict (hJ.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hsmall)
  have hρε0 : ∀ x ∈ J, ρε (x, 0) = x := by
    intro x hx
    change ρ (x, ε * 0) = x
    rw [mul_zero]
    exact hzero x hx
  have hWεBdB : Wε ⊆ (boundaryComplex 3 B).space := by
    intro x hx
    have hxN : x ∈ (boundaryComplex 3 N).space :=
      hWS (hρ.image_eq.subset ((image_mono hsmall) hx))
    exact inter_boundaryComplex_space_subset_of_subset N B hN
      hB.isCombinatorialManifoldWithBoundary hBN ⟨hsmallB hx, hxN⟩
  have hρεA : IsPLHomeomorphOn ρε ((boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) Wε := by
    rwa [hAbd]
  obtain ⟨F, hF, hF0, hFW⟩ := PrescribedDiskPrism.exists_centered_prism_with_prescribed_wall
    B A hB hA (hAspace.subset.trans hDB) hproperA ρε hρεA
      (fun x hx => hρε0 x (hAbd.subset hx)) hWεBdB
  let P := F '' (A.space ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))
  let H : (Fin 3 → ℝ) × ℝ → E := fun p => F (r p.1, (1 / 2) * p.2)
  have hhalf : IsPLHomeomorphOn (fun t : ℝ => (1 / 2) * t)
      (Icc (-1 : ℝ) 1) (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc (m := 1 / 2) (c := 0)
      (a := -1) (b := 1) (a' := -(1 / 2)) (b' := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
  have hinner : A.space ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ A.space ×ˢ Icc (-1 : ℝ) 1 :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  have hH : IsPLHomeomorphOn H Prism P := (hrA.prodMap hhalf).trans
    (hF.restrict ((isPolyhedron_space A).prod isHPolytope_Icc.isPolyhedron) hinner)
  have hPB : P ⊆ B.space := (image_mono hinner).trans hF.image_eq.subset
  have hH0 : ∀ x ∈ Disk, H (x, 0) = r x := by
    intro x hx
    change F (r x, (1 / 2) * 0) = r x
    rw [mul_zero]
    exact hF0 _ (hrA.bijOn.mapsTo hx)
  have hHwall : ∀ x ∈ Circle, ∀ t ∈ Icc (-1 : ℝ) 1,
      H (x, t) = ρ (r x, (ε / 2) * t) := by
    intro x hx t ht
    have hxA : r x ∈ (boundaryComplex 2 A).space := hAbd.symm.subset ⟨x, hx, rfl⟩
    have ht' : (1 / 2 : ℝ) * t ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> linarith [ht.1, ht.2]
    change F (r x, (1 / 2) * t) = _
    rw [hFW ⟨hxA, ht'⟩]
    change ρ (r x, ε * ((1 / 2) * t)) = ρ (r x, (ε / 2) * t)
    apply congrArg ρ
    refine Prod.ext rfl ?_
    ring
  have hfront : frontier B.space =
      F '' (A.space ×ˢ {(-1 : ℝ), 1} ∪ (boundaryComplex 2 A).space ×ˢ Icc (-1 : ℝ) 1) := by
    simpa only [boundaryComplex_eq_canonical] using
      hF.frontier_prism_image A hA (by norm_num : (-1 : ℝ) < 1) hdim
  have hboundary : ∀ p ∈ Prism, H p ∈ (boundaryComplex 3 N).space ↔ p.1 ∈ Circle := by
    intro p hp
    constructor
    · intro hpN
      have hpB : H p ∈ B.space := hPB (hH.bijOn.mapsTo hp)
      have hpBdB := inter_boundaryComplex_space_subset_of_subset N B hN
        hB.isCombinatorialManifoldWithBoundary hBN ⟨hpB, hpN⟩
      have hpFr : H p ∈ frontier B.space := hfrontB.symm.subset hpBdB
      obtain ⟨z, hz, hzH⟩ := hfront.subset hpFr
      have hzF : z ∈ A.space ×ˢ Icc (-1 : ℝ) 1 := by
        rcases hz with hz | hz
        · refine ⟨hz.1, ?_⟩
          rcases hz.2 with ht | ht
          · rw [show z.2 = -1 from ht]
            norm_num
          · rw [show z.2 = 1 from ht]
            norm_num
        · exact ⟨boundaryComplex_space_subset 2 A hz.1, hz.2⟩
      have hpF : (r p.1, (1 / 2 : ℝ) * p.2) ∈ A.space ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hrA.bijOn.mapsTo hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have heq : z = (r p.1, (1 / 2 : ℝ) * p.2) := hF.bijOn.injOn hzF hpF hzH
      rw [heq] at hz
      rcases hz with hend | hside
      · rcases hend.2 with ht | ht
        · have ht' : (1 / 2 : ℝ) * p.2 = -1 := ht
          linarith [hp.2.1]
        · have ht' : (1 / 2 : ℝ) * p.2 = 1 := ht
          linarith [hp.2.2]
      · obtain ⟨x, hx, hxr⟩ := hAbd.subset hside.1
        have hxq : x = p.1 := hr.bijOn.injOn hx.1 hp.1 hxr
        exact hxq ▸ hx
    · intro hpCircle
      rw [hHwall p.1 hpCircle p.2 hp.2]
      apply hWS
      apply hρ.bijOn.mapsTo
      have hκ0 : 0 ≤ ε / 2 := (half_pos hε).le
      have hl := mul_le_mul_of_nonneg_left hp.2.1 hκ0
      have hu := mul_le_mul_of_nonneg_left hp.2.2 hκ0
      refine ⟨⟨p.1, hpCircle, rfl⟩, ?_, ?_⟩ <;> nlinarith
  have htrace : P ∩ (boundaryComplex 3 N).space = H '' (Circle ×ˢ Icc (-1 : ℝ) 1) := by
    apply Subset.antisymm
    · rintro x ⟨hxP, hxBd⟩
      obtain ⟨p, hp, rfl⟩ := hH.bijOn.surjOn hxP
      exact ⟨p, ⟨(hboundary p hp).mp hxBd, hp.2⟩, rfl⟩
    · rintro x ⟨p, hp, rfl⟩
      have hpP : p ∈ Prism := ⟨hp.1.1, hp.2⟩
      exact ⟨hH.bijOn.mapsTo hpP, (hboundary p hpP).mpr hp.1⟩
  exact ⟨P, H, ε / 2, half_pos hε, by linarith, hH,
    fun x hx => ⟨hBN (hPB hx), hBU (hPB hx)⟩, hH0, hHwall, hboundary, htrace⟩

end RauzyN4.SmallPrescribedDiskPrism
