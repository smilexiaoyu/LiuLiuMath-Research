import RauzyN4.ReturningCrosscutSource

/-!
An actual returning PL arc in the standard source annulus cuts off an
actual PL disk and leaves an actual PL annulus.  The retained annulus
is parametrized with its late circle fixed pointwise.  Only the source
is capped; no map from the source to a target is extended across a cap.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningAnnulusSource

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

abbrev Source := (Fin 3 → ℝ) × ℝ
def circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
def annulus : Set Source := circle ×ˢ Icc (0 : ℝ) 1
def early : Set Source := circle ×ˢ ({0} : Set ℝ)
def late : Set Source := circle ×ˢ ({1} : Set ℝ)
def bottom : Set Source := stdSimplex ℝ (Fin 3) ×ˢ ({0} : Set ℝ)
def top : Set Source := stdSimplex ℝ (Fin 3) ×ˢ ({1} : Set ℝ)
def sphere : Set Source :=
  stdSimplex ℝ (Fin 3) ×ˢ ({0, 1} : Set ℝ) ∪ annulus
def capped : Set Source := top ∪ annulus

private theorem circle_subset_simplex : circle ⊆ stdSimplex ℝ (Fin 3) := fun _ hx => hx.1

private theorem annulus_subset_sphere : annulus ⊆ sphere := subset_union_right

private theorem bottom_subset_sphere : bottom ⊆ sphere :=
  fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩

private theorem top_subset_sphere : top ⊆ sphere :=
  fun _ hx => Or.inl ⟨hx.1, Or.inr hx.2⟩

private theorem capped_subset_sphere : capped ⊆ sphere :=
  union_subset top_subset_sphere annulus_subset_sphere

private theorem late_subset_top : late ⊆ top :=
  fun _ hx => ⟨circle_subset_simplex hx.1, hx.2⟩

private theorem early_subset_annulus : early ⊆ annulus := by
  rintro z ⟨hz, ht⟩
  exact ⟨hz, ht.symm ▸ ⟨le_rfl, zero_le_one⟩⟩

private theorem late_subset_annulus : late ⊆ annulus := by
  rintro z ⟨hz, ht⟩
  exact ⟨hz, ht.symm ▸ ⟨zero_le_one, le_rfl⟩⟩

private theorem top_disjoint_bottom : Disjoint top bottom := by
  apply disjoint_left.mpr
  rintro z ⟨_, hz1⟩ ⟨_, hz0⟩
  exact zero_ne_one (hz0.symm.trans hz1)

private theorem top_disjoint_early : Disjoint top early :=
  top_disjoint_bottom.mono_right (show early ⊆ bottom from
    fun _ hx => ⟨circle_subset_simplex hx.1, hx.2⟩)

private theorem capped_inter_bottom : capped ∩ bottom = early := by
  ext z
  constructor
  · rintro ⟨hzt | hza, hzb⟩
    · exact (disjoint_left.mp top_disjoint_bottom hzt hzb).elim
    · exact ⟨hza.1, hzb.2⟩
  · intro hz
    exact ⟨Or.inr (early_subset_annulus hz), circle_subset_simplex hz.1, hz.2⟩

private theorem annulus_eq_capped_sdiff_top : annulus = capped \ (top \ late) := by
  ext z
  constructor
  · intro hz
    refine ⟨Or.inr hz, ?_⟩
    rintro ⟨hzt, hznot⟩
    exact hznot ⟨hz.1, hzt.2⟩
  · rintro ⟨hzt | hza, hn⟩
    · have hzl : z ∈ late := by
        by_contra h
        exact hn ⟨hzt, h⟩
      exact late_subset_annulus hzl
    · exact hza

private theorem sphere_sdiff_bottom_interior : sphere \ (bottom \ early) = capped := by
  ext z
  constructor
  · rintro ⟨hz | hz, hn⟩
    · rcases hz.2 with hz0 | hz1
      · have hze : z ∈ early := by
          by_contra h
          exact hn ⟨⟨hz.1, hz0⟩, h⟩
        exact Or.inr (early_subset_annulus hze)
      · exact Or.inl ⟨hz.1, hz1⟩
    · exact Or.inr hz
  · intro hz
    refine ⟨capped_subset_sphere hz, ?_⟩
    rintro ⟨hzb, hzne⟩
    exact hzne (capped_inter_bottom.subset ⟨hz, hzb⟩)

private theorem sphere_pl : IsPLSphere 2 sphere := isPLSphere_stdSimplex_prism_boundary

private theorem bottom_pl : IsPLBall 2 bottom :=
  (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 0)

private theorem top_pl : IsPLBall 2 top :=
  (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 1)

private theorem circle_polyhedron : IsPolyhedron circle := by
  letI : Finite (simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)).faces :=
    (simplexBoundary_faces_finite _ _).to_subtype
  change IsPolyhedron (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPolyhedron_space _

private theorem annulus_polyhedron : IsPolyhedron annulus :=
  circle_polyhedron.prod isHPolytope_Icc.isPolyhedron

private theorem closure_sphere_sdiff_bottom : closure (sphere \ bottom) = capped := by
  let b : (Fin 3 → ℝ) → Source := fun x => (x, 0)
  have hb : IsPLHomeomorphOn b (stdSimplex ℝ (Fin 3)) bottom :=
    (isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 0
  have hbrim : b '' stdSimplexBoundary 2 = early := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, rfl⟩
    · rintro ⟨hz, ht⟩
      exact ⟨z.1, hz, Prod.ext rfl ht.symm⟩
  rw [sphere_pl.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hb bottom_subset_sphere,
    hbrim]
  exact sphere_sdiff_bottom_interior

/-- The late cap fills only the source.  Its exterior boundary is the
original early circle for every actual disk parametrization. -/
theorem capped_disk_and_boundary :
    IsPLBall 2 capped ∧
      ∀ r : (Fin 3 → ℝ) → Source,
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) capped →
        r '' stdSimplexBoundary 2 = early := by
  have hcl := closure_sphere_sdiff_bottom
  refine ⟨hcl ▸ sphere_pl.isPLBall_closure_sdiff bottom_pl bottom_subset_sphere, ?_⟩
  intro r hr
  have hr' : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (closure (sphere \ bottom)) :=
    hcl.symm ▸ hr
  have h := sphere_pl.image_stdSimplexBoundary_complement bottom_pl bottom_subset_sphere hr'
  exact h.trans ((congrArg (fun P : Set Source => P ∩ bottom) hcl).trans capped_inter_bottom)

/-- From the actual cap-containing disk of a source crosscut, remove
the cap and obtain an actual annulus parametrization fixing the late
circle pointwise. -/
theorem exists_annulus_remainder_fixed_late
    {A V B : Set Source} {v : (Fin 3 → ℝ) → Source}
    (hv : IsPLHomeomorphOn v (stdSimplex ℝ (Fin 3)) V)
    (hVcapped : V ⊆ capped) (htopV : top ⊆ V)
    (hvrim : v '' stdSimplexBoundary 2 = A ∪ B)
    (hCA : Disjoint top A) (hBearly : B ⊆ early) :
    ∃ ψ : Source → Source,
      IsPLHomeomorphOn ψ annulus (V ∩ annulus) ∧
      (∀ x ∈ circle, ψ (x, 1) = (x, 1)) ∧
      ψ '' early = A ∪ B := by
  have hV : IsPLBall 2 V := ⟨v, hv⟩
  have hVS : V ⊆ sphere := hVcapped.trans capped_subset_sphere
  let W := closure (sphere \ V)
  have hW : IsPLBall 2 W := sphere_pl.isPLBall_closure_sdiff hV hVS
  have hWS : W ⊆ sphere := closure_minimal sdiff_subset sphere_pl.isPolyhedron.isClosed
  have hCW : Disjoint top W := by
    apply disjoint_left.mpr
    intro x hxC hxW
    have hrim := sphere_pl.inter_closure_sdiff_eq_image_stdSimplexBoundary hv hVS
    have hxrim : x ∈ A ∪ B := hvrim.subset (hrim.subset ⟨htopV hxC, hxW⟩)
    rcases hxrim with hxA | hxB
    · exact disjoint_left.mp hCA hxC hxA
    · exact disjoint_left.mp top_disjoint_early hxC (hBearly hxB)
  obtain ⟨Φ, hΦ, hΦfix, hΦW⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    sphere_pl sphere_pl top_pl top_subset_sphere hW hWS hCW
    bottom_pl bottom_subset_sphere top_disjoint_bottom
    top_pl.isPolyhedron.isPLHomeomorphOn_id top_subset_sphere
  have hΦV : Φ '' V = capped := by
    have hVW : closure (sphere \ W) = V :=
      sphere_pl.closure_sdiff_closure_sdiff_eq hV hVS
    have h := hΦ.image_closure sphere_pl.isPolyhedron.isCompact (sdiff_subset : sphere \ W ⊆ sphere)
    rw [hVW, hΦ.bijOn.injOn.image_sdiff_subset hWS, hΦ.image_eq, hΦW] at h
    exact h.trans closure_sphere_sdiff_bottom
  let ψ := Function.invFunOn Φ sphere
  have hψ : IsPLHomeomorphOn ψ sphere sphere := hΦ.symm
  have hback (Q : Set Source) (hQS : Q ⊆ sphere) : ψ '' (Φ '' Q) = Q := by
    rw [image_image]
    exact (show EqOn (ψ ∘ Φ) id Q from fun _ hx =>
      hΦ.bijOn.invOn_invFunOn.1 (hQS hx)).image_eq.trans (image_id Q)
  have hψcapped : ψ '' capped = V := by
    rw [← hΦV]
    exact hback V hVS
  have hψfix : EqOn ψ id top := by
    intro x hx
    calc
      ψ x = ψ (Φ x) := congrArg ψ (hΦfix hx).symm
      _ = x := hΦ.bijOn.invOn_invFunOn.1 (top_subset_sphere hx)
  have hψtop : ψ '' top = top := hψfix.image_eq.trans (image_id top)
  have hψlate : ψ '' late = late :=
    (hψfix.mono late_subset_top).image_eq.trans (image_id late)
  have hψdiff : ψ '' (top \ late) = top \ late := by
    rw [(hψ.bijOn.injOn.mono top_subset_sphere).image_sdiff_subset late_subset_top,
      hψtop, hψlate]
  have hψannulus : ψ '' annulus = V ∩ annulus := by
    rw [annulus_eq_capped_sdiff_top,
      (hψ.bijOn.injOn.mono capped_subset_sphere).image_sdiff_subset
        (sdiff_subset.trans (subset_union_left : top ⊆ capped)), hψcapped, hψdiff]
    ext x
    constructor
    · rintro ⟨hxV, hxnot⟩
      exact ⟨hxV, hVcapped hxV, hxnot⟩
    · rintro ⟨hxV, _, hxnot⟩
      exact ⟨hxV, hxnot⟩
  have hΦVpl : IsPLHomeomorphOn Φ V capped := by
    have h := hΦ.restrict hV.isPolyhedron hVS
    rw [hΦV] at h
    exact h
  have hΦrim : Φ '' (v '' stdSimplexBoundary 2) = early := by
    rw [← image_comp]
    exact capped_disk_and_boundary.2 _ (hv.trans hΦVpl)
  have hrimS : v '' stdSimplexBoundary 2 ⊆ sphere :=
    ((image_mono (fun _ hx => hx.1)).trans hv.image_eq.subset).trans hVS
  refine ⟨ψ, ?_, ?_, ?_⟩
  · have h := hψ.restrict annulus_polyhedron annulus_subset_sphere
    rw [hψannulus] at h
    exact h
  · intro x hx
    exact hψfix ⟨circle_subset_simplex hx, rfl⟩
  · rw [← hΦrim, hback _ hrimS, hvrim]

/-- A proper actual PL arc whose endpoints lie on the early circle
cuts off one actual PL disk.  The other actual component is a PL
annulus, retains the specified late circle pointwise, and has early
rim equal to the cut arc together with the retained old boundary arc. -/
theorem exists_disk_and_annulus_of_returning_arc
    {A : Set Source} {γ : ℝ → Source}
    (hγ : IsPLHomeomorphOn γ (Icc 0 1) A)
    (hleft : γ 0 ∈ early) (hright : γ 1 ∈ early)
    (hopen : γ '' Ioo (0 : ℝ) 1 ⊆ circle ×ˢ Ioo (0 : ℝ) 1) :
    ∃ (U R B₀ B₁ : Set Source) (u : (Fin 3 → ℝ) → Source) (ψ : Source → Source),
      IsPLHomeomorphOn u (stdSimplex ℝ (Fin 3)) U ∧
      IsPLHomeomorphOn ψ annulus R ∧
      U ∪ R = annulus ∧ U ∩ R = A ∧
      U ⊆ circle ×ˢ Ico (0 : ℝ) 1 ∧
      IsPLBall 1 B₀ ∧ IsPLBall 1 B₁ ∧ B₀ ⊆ early ∧ B₁ ⊆ early ∧
      u '' stdSimplexBoundary 2 = A ∪ B₀ ∧ U ∩ early = B₀ ∧
      ψ '' early = A ∪ B₁ ∧
      (∀ x ∈ circle, ψ (x, 1) = (x, 1)) := by
  have hparam (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : γ t ∈ annulus := by
    by_cases h0 : t = 0
    · rw [h0]
      exact early_subset_annulus hleft
    by_cases h1 : t = 1
    · rw [h1]
      exact early_subset_annulus hright
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    have h := hopen ⟨t, hti, rfl⟩
    exact ⟨h.1, h.2.1.le, h.2.2.le⟩
  have hAannulus : A ⊆ annulus := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hγ.image_eq.symm.subset hz
    exact hparam t ht
  have hends : A ∩ early = {γ 0, γ 1} := by
    ext z
    constructor
    · rintro ⟨hzA, hzearly⟩
      obtain ⟨t, ht, rfl⟩ := hγ.image_eq.symm.subset hzA
      by_cases h0 : t = 0
      · exact Or.inl (congrArg γ h0)
      by_cases h1 : t = 1
      · exact Or.inr (congrArg γ h1)
      have hti : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
      have hp := (hopen ⟨t, hti, rfl⟩).2.1
      exact (hp.ne' hzearly.2).elim
    · rintro (rfl | rfl)
      · exact ⟨hγ.bijOn.mapsTo (by norm_num), hleft⟩
      · exact ⟨hγ.bijOn.mapsTo (by norm_num), hright⟩
  have hCA : Disjoint top A := by
    apply disjoint_left.mpr
    intro z hzt hzA
    obtain ⟨t, ht, rfl⟩ := hγ.image_eq.symm.subset hzA
    by_cases h0 : t = 0
    · exact disjoint_left.mp top_disjoint_early hzt (h0.symm ▸ hleft)
    by_cases h1 : t = 1
    · exact disjoint_left.mp top_disjoint_early hzt (h1.symm ▸ hright)
    have hti : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 (Ne.symm h0), lt_of_le_of_ne ht.2 h1⟩
    exact (hopen ⟨t, hti, rfl⟩).2.2.ne hzt.2
  obtain ⟨r, hr⟩ := capped_disk_and_boundary.1
  have hrim := capped_disk_and_boundary.2 r hr
  obtain ⟨U, V, B₀, B₁, u, v, hu, hv, hcover, hmeet, hUc, hVc, hUtop, htopV,
      hB₀, hB₁, hurim, hvrim, hUB₀, hVB₁⟩ :=
    ReturningCrosscutSource.exists_disk_pair_with_selected_hole hr top_pl subset_union_left
      hγ (hAannulus.trans subset_union_right) (hrim.symm ▸ hends) hCA
  have hB₀early : B₀ ⊆ early := by
    rw [← hUB₀, hrim]
    exact inter_subset_right
  have hB₁early : B₁ ⊆ early := by
    rw [← hVB₁, hrim]
    exact inter_subset_right
  obtain ⟨ψ, hψ, hψlate, hψearly⟩ :=
    exists_annulus_remainder_fixed_late hv hVc htopV hvrim hCA hB₁early
  have hUA : U ⊆ annulus := by
    intro x hx
    exact (hUc hx).resolve_left (disjoint_left.mp hUtop hx)
  have hUopen : U ⊆ circle ×ˢ Ico (0 : ℝ) 1 := by
    intro x hx
    have ha := hUA hx
    refine ⟨ha.1, ha.2.1, lt_of_le_of_ne ha.2.2 ?_⟩
    intro h1
    exact disjoint_left.mp hUtop hx ⟨circle_subset_simplex ha.1, h1⟩
  refine ⟨U, V ∩ annulus, B₀, B₁, u, ψ, hu, hψ, ?_, ?_, hUopen,
    hB₀, hB₁, hB₀early, hB₁early, hurim, ?_, hψearly, hψlate⟩
  · ext x
    constructor
    · rintro (hxU | ⟨_, hxA⟩)
      · exact hUA hxU
      · exact hxA
    · intro hxA
      rcases hcover.superset (Or.inr hxA) with hxU | hxV
      · exact Or.inl hxU
      · exact Or.inr ⟨hxV, hxA⟩
  · ext x
    constructor
    · rintro ⟨hxU, hxV, _⟩
      exact hmeet.subset ⟨hxU, hxV⟩
    · intro hxA
      exact ⟨(hmeet.superset hxA).1, (hmeet.superset hxA).2, hAannulus hxA⟩
  · rw [← hrim]
    exact hUB₀

end RauzyN4.ReturningAnnulusSource
