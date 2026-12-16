import RauzyN4.ReturningAnnulusSource

/-!
Remove an actual interior disk from an actual source disk.  The
resulting annulus is parametrized with the entire specified cap map
fixed.  This is pure source geometry and does not extend any target
map over the cap.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ReturningAnnulusHole

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

open RauzyN4.ReturningAnnulusSource
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

private theorem top_ball : IsPLBall 2 top :=
  (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 1)

private theorem bottom_ball : IsPLBall 2 bottom :=
  (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
    ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const 0)

private theorem source_sphere : IsPLSphere 2 sphere := isPLSphere_stdSimplex_prism_boundary

private theorem top_sub : top ⊆ sphere := fun _ hx => Or.inl ⟨hx.1, Or.inr hx.2⟩

private theorem bottom_sub : bottom ⊆ sphere := fun _ hx => Or.inl ⟨hx.1, Or.inl hx.2⟩

private theorem capped_sub : capped ⊆ sphere :=
  union_subset top_sub (subset_union_right : annulus ⊆ sphere)

private theorem cap_bottom : capped ∩ bottom = early := by
  ext z
  constructor
  · rintro ⟨hzt | hza, hzb⟩
    · exact (zero_ne_one (hzb.2.symm.trans hzt.2)).elim
    · exact ⟨hza.1, hzb.2⟩
  · intro hz
    refine ⟨Or.inr ⟨hz.1, ?_⟩, hz.1.1, hz.2⟩
    rw [hz.2]
    exact ⟨le_rfl, zero_le_one⟩

private theorem closure_complement_bottom : closure (sphere \ bottom) = capped := by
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
  rw [source_sphere.closure_sdiff_eq_sdiff_image_stdSimplexBoundary hb bottom_sub, hbrim]
  ext z
  constructor
  · rintro ⟨hz | hz, hn⟩
    · rcases hz.2 with hz0 | hz1
      · have hze : z ∈ early := by
          by_contra h
          exact hn ⟨⟨hz.1, hz0⟩, h⟩
        refine Or.inr ⟨hze.1, ?_⟩
        rw [hze.2]
        exact ⟨le_rfl, zero_le_one⟩
      · exact Or.inl ⟨hz.1, hz1⟩
    · exact Or.inr hz
  · intro hz
    exact ⟨capped_sub hz, fun h => h.2 (cap_bottom.subset ⟨hz, h.1⟩)⟩

private theorem source_annulus_polyhedron : IsPolyhedron annulus := by
  let J := simplexBoundary (stdVertices 1) (stdVertices_affineIndependent 1)
  letI : Finite J.faces := (simplexBoundary_faces_finite _ _).to_subtype
  have hJ : J.space = circle := simplexBoundary_stdVertices_space 1
  change IsPolyhedron (circle ×ˢ Icc (0 : ℝ) 1)
  rw [← hJ]
  exact (isPolyhedron_space J).prod isHPolytope_Icc.isPolyhedron

private theorem source_annulus_difference : annulus = capped \ (top \ late) := by
  ext z
  constructor
  · intro hz
    exact ⟨Or.inr hz, fun h => h.2 ⟨hz.1, h.1.2⟩⟩
  · rintro ⟨hzt | hza, hn⟩
    · have hzl : z ∈ late := by
        by_contra h
        exact hn ⟨hzt, h⟩
      refine ⟨hzl.1, ?_⟩
      rw [hzl.2]
      exact ⟨zero_le_one, le_rfl⟩
    · exact hza

/-- A specified actual cap chart extends to an actual chart of the
source disks, and hence gives an annulus chart whose late circle has
exactly the specified parametrization. -/
theorem exists_punctured_disk_param_fixed_cap
    {D C : Set Plane} (hD : IsPLBall 2 D)
    {κ : Source → Plane} (hκ : IsPLHomeomorphOn κ top C)
    (hCint : C ⊆ interior D) :
    ∃ ψ : Source → Plane,
      IsPLHomeomorphOn ψ capped D ∧ EqOn ψ κ top ∧
      IsPLHomeomorphOn ψ annulus (D \ (C \ κ '' late)) ∧
      ψ '' early = frontier D ∧
      (∀ x ∈ circle, ψ (x, 1) = κ (x, 1)) := by
  have hDclosed : IsClosed D := hD.isPolyhedron.isClosed
  obtain ⟨u, hu⟩ := hD
  obtain ⟨v, hv⟩ := capped_disk_and_boundary.1
  let e := v ∘ Function.invFunOn u (stdSimplex ℝ (Fin 3))
  have he : IsPLHomeomorphOn e D capped := hu.symm.trans hv
  have hCD : C ⊆ D := hCint.trans interior_subset
  have hC : IsPLBall 2 C := top_ball.of_isPLHomeomorphOn hκ
  have heC : IsPLHomeomorphOn e C (e '' C) := he.restrict hC.isPolyhedron hCD
  have hC' : IsPLBall 2 (e '' C) := hC.of_isPLHomeomorphOn heC
  have hefront : e '' frontier D = early := by
    rw [← hu.image_stdSimplexBoundary, ← image_comp]
    exact capped_disk_and_boundary.2 _ (hu.trans he)
  have hC'S : e '' C ⊆ sphere :=
    (image_subset_iff.mpr (he.bijOn.mapsTo.mono_left hCD)).trans capped_sub
  have hC'B : Disjoint (e '' C) bottom := by
    apply disjoint_left.mpr
    rintro y ⟨x, hxC, rfl⟩ hyB
    have hyE : e x ∈ early := cap_bottom.subset ⟨he.bijOn.mapsTo (hCD hxC), hyB⟩
    obtain ⟨z, hzF, hzx⟩ := hefront.symm.subset hyE
    have hzx' : z = x := he.bijOn.injOn (hDclosed.frontier_subset hzF)
      (hCD hxC) hzx
    exact hzF.2 (hzx'.symm ▸ hCint hxC)
  have hTB : Disjoint top bottom := disjoint_left.mpr fun _ hx hy =>
    zero_ne_one (hy.2.symm.trans hx.2)
  obtain ⟨Φ, hΦ, hΦfix, hΦB⟩ := exists_isPLHomeomorphOn_map_disk_pair_eqOn_disk
    source_sphere source_sphere top_ball top_sub bottom_ball bottom_sub hTB
    bottom_ball bottom_sub hC'B (hκ.trans heC) hC'S
  have hΦcap : Φ '' capped = capped := by
    have h := hΦ.image_closure source_sphere.isPolyhedron.isCompact
      (sdiff_subset : sphere \ bottom ⊆ sphere)
    rw [closure_complement_bottom, hΦ.bijOn.injOn.image_sdiff_subset bottom_sub,
      hΦ.image_eq, hΦB, closure_complement_bottom] at h
    exact h
  have hΦcappl : IsPLHomeomorphOn Φ capped capped := by
    have h := hΦ.restrict capped_disk_and_boundary.1.isPolyhedron capped_sub
    rwa [hΦcap] at h
  let ψ := Function.invFunOn e D ∘ Φ
  have hψ : IsPLHomeomorphOn ψ capped D := hΦcappl.trans he.symm
  have hψfix : EqOn ψ κ top := by
    intro x hx
    change Function.invFunOn e D (Φ x) = κ x
    rw [hΦfix hx]
    exact he.bijOn.invOn_invFunOn.1 (hCD (hκ.bijOn.mapsTo hx))
  have hlate_top : late ⊆ top := fun _ hx => ⟨hx.1.1, hx.2⟩
  have hψtop : ψ '' top = C := hψfix.image_eq.trans hκ.image_eq
  have hψlate : ψ '' late = κ '' late := (hψfix.mono hlate_top).image_eq
  have hψdiff : ψ '' (top \ late) = C \ κ '' late := by
    rw [(hψ.bijOn.injOn.mono (subset_union_left : top ⊆ capped)).image_sdiff_subset
      hlate_top, hψtop, hψlate]
  have hψannulus : ψ '' annulus = D \ (C \ κ '' late) := by
    rw [source_annulus_difference,
      hψ.bijOn.injOn.image_sdiff_subset
        (sdiff_subset.trans (subset_union_left : top ⊆ capped)), hψ.image_eq, hψdiff]
  refine ⟨ψ, hψ, hψfix, ?_, ?_, fun x hx => hψfix ⟨hx.1, rfl⟩⟩
  · have h := hψ.restrict source_annulus_polyhedron (subset_union_right : annulus ⊆ capped)
    rwa [hψannulus] at h
  · rw [← capped_disk_and_boundary.2 v hv, ← image_comp]
    exact (hv.trans hψ).image_stdSimplexBoundary

end RauzyN4.ReturningAnnulusHole
