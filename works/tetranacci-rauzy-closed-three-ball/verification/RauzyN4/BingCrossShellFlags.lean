import RauzyN4.BingMovingTransverseFrame

noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingCrossShellFlags

open BingRadialSuccessor (E)
open BingTransverseCube (cube)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem preserve_window {W : Set E} (g : E ≃ₜ E)
    (hg : EqOn g id (interior W)ᶜ) : g '' W = W := by
  have fixed : EqOn g id Wᶜ := hg.mono (compl_subset_compl.mpr interior_subset)
  have eq := fixed.image_eq_self
  rw [g.image_compl] at eq
  exact compl_inj_iff.mp eq

private theorem compose_image {P Q S : Set E} (g h : E ≃ₜ E)
    (hg : g '' P = Q) (hh : h '' Q = S) : (g.trans h) '' P = S := by
  change (h ∘ g) '' P = S
  rw [image_comp, hg, hh]

private theorem compose_fixed {U : Set E} (g h : E ≃ₜ E)
    (hg : EqOn g id U) (hh : EqOn h id U) : EqOn (g.trans h) id U :=
  fun _ hx => (congrArg h (hg hx)).trans (hh hx)

private theorem inverse_image (g : E ≃ₜ E) {P Q : Set E}
    (hg : g '' P = Q) : g.symm '' Q = P := by
  ext x
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hg.symm.subset hz
    simpa only [g.symm_apply_apply] using hy
  · intro hx
    exact ⟨g x, hg.subset (mem_image_of_mem g hx), g.symm_apply_apply x⟩

private theorem inverse_fixed (g : E ≃ₜ E) {U : Set E}
    (hg : EqOn g id U) : EqOn g.symm id U := by
  intro x hx
  apply g.injective
  exact (g.apply_symm_apply x).trans (hg hx).symm

private theorem image_ball (g : E ≃ₜ E) (pg : IsPLHomeomorphOn g univ univ)
    {P : Set E} (hP : IsPLBall 3 P) : IsPLBall 3 (g '' P) :=
  hP.of_isPLHomeomorphOn (pg.restrict hP.isPolyhedron (subset_univ _))

private theorem image_inside (g : E ≃ₜ E) {P Q : Set E} (h : P ⊆ interior Q) :
    g '' P ⊆ interior (g '' Q) := by
  rw [← g.image_interior]
  exact image_mono h

/-- Normalize two entire balls to prescribed cubes, fixing every point outside
the interior of the previously chosen working cube. -/
theorem relative_nested_cubes {P Q : Set E} {r R M : ℝ}
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (inside : Q ⊆ interior (cube M)) (hr : 0 < r) (hrR : r < R) (hRM : R < M) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior (cube M))ᶜ ∧
      g '' P = cube r ∧ g '' Q = cube R := by
  have hR := hr.trans hrR
  obtain ⟨f, pf, fixf, fQ⟩ := BingMovingTransverseFrame.relative_solid_cube hQ inside
    (BingTransverseCube.nest hRM) hR (hR.trans hRM)
  have fin : f '' P ⊆ interior (cube R) := fQ ▸ image_inside f nest
  obtain ⟨g, pg, fixg, gP⟩ := BingMovingTransverseFrame.relative_solid_cube
    (image_ball f pf hP) fin (BingTransverseCube.nest hrR) hr hR
  have inM : interior (cube R) ⊆ interior (cube M) :=
    interior_subset.trans (BingTransverseCube.nest hRM)
  exact ⟨f.trans g, pf.trans pg, compose_fixed f g fixf (fixg.mono (compl_subset_compl.mpr inM)),
    compose_image f g rfl gP, compose_image f g fQ (preserve_window g fixg)⟩

/-- Carry one flag of two filled balls to another inside the same working cube. -/
theorem relative_flags {P Q P' Q' : Set E} {M : ℝ}
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (inside : Q ⊆ interior (cube M))
    (hP' : IsPLBall 3 P') (hQ' : IsPLBall 3 Q') (nest' : P' ⊆ interior Q')
    (inside' : Q' ⊆ interior (cube M)) (hM : 2 < M) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior (cube M))ᶜ ∧
      g '' P = P' ∧ g '' Q = Q' := by
  obtain ⟨f, pf, fixf, fP, fQ⟩ := relative_nested_cubes hP hQ nest inside
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hM
  obtain ⟨h, ph, fixh, hP₁, hQ₁⟩ := relative_nested_cubes hP' hQ' nest' inside'
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) hM
  exact ⟨f.trans h.symm, pf.trans ph.homeomorph_symm,
    compose_fixed f h.symm fixf (inverse_fixed h fixh),
    compose_image f h.symm fP (inverse_image h hP₁),
    compose_image f h.symm fQ (inverse_image h hQ₁)⟩

/-- The enclosing region may itself be any prescribed filled PL ball. -/
theorem relative_flags_in_ball {P Q P' Q' W : Set E}
    (hW : IsPLBall 3 W)
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (inside : Q ⊆ interior W)
    (hP' : IsPLBall 3 P') (hQ' : IsPLBall 3 Q') (nest' : P' ⊆ interior Q')
    (inside' : Q' ⊆ interior W) :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior W)ᶜ ∧
      g '' P = P' ∧ g '' Q = Q' ∧ g '' W = W := by
  obtain ⟨f, pf, fW⟩ := BingMovingTransverseFrame.solid_cube hW (by norm_num : (0 : ℝ) < 3)
  have fiW : f '' interior W = interior (cube 3) := by rw [f.image_interior, fW]
  obtain ⟨h, ph, fixh, hP₁, hQ₁⟩ := relative_flags
    (image_ball f pf hP) (image_ball f pf hQ) (image_inside f nest)
    (fW ▸ image_inside f inside) (image_ball f pf hP') (image_ball f pf hQ')
    (image_inside f nest') (fW ▸ image_inside f inside') (by norm_num : (2 : ℝ) < 3)
  let g := (f.trans h).trans f.symm
  have fixg : EqOn g id (interior W)ᶜ := by
    intro x hx
    have out : f x ∉ interior (cube 3) := by
      rw [← fiW, f.injective.mem_set_image]
      exact hx
    change f.symm (h (f x)) = x
    rw [fixh out, id_eq, f.symm_apply_apply]
  exact ⟨g, (pf.trans ph).trans pf.homeomorph_symm, fixg,
    compose_image (f.trans h) f.symm (compose_image f h rfl hP₁) (inverse_image f rfl),
    compose_image (f.trans h) f.symm (compose_image f h rfl hQ₁) (inverse_image f rfl),
    preserve_window g fixg⟩

/-- In addition to the two filled balls, prescribe the image of a point on
the frontier of the inner ball. The enclosing ball is fixed on its frontier. -/
theorem marked_relative_flags_in_ball {P Q P' Q' W : Set E}
    (hW : IsPLBall 3 W)
    (hP : IsPLBall 3 P) (hQ : IsPLBall 3 Q) (nest : P ⊆ interior Q)
    (inside : Q ⊆ interior W)
    (hP' : IsPLBall 3 P') (hQ' : IsPLBall 3 Q') (nest' : P' ⊆ interior Q')
    (inside' : Q' ⊆ interior W)
    {x y : E} (hx : x ∈ frontier P) (hy : y ∈ frontier P') :
    ∃ g : E ≃ₜ E, IsPLHomeomorphOn g univ univ ∧ EqOn g id (interior W)ᶜ ∧
      g '' P = P' ∧ g '' Q = Q' ∧ g '' W = W ∧ g x = y := by
  obtain ⟨f, pf, fixf, fP, fQ, fW⟩ := relative_flags_in_ball
    hW hP hQ nest inside hP' hQ' nest' inside'
  have fr : f '' frontier P = frontier P' := by rw [f.image_frontier, fP]
  obtain ⟨h, ph, fixh, hP₁, hxy⟩ := BingTransverseMarkedFlags.move_frontier_mark hP'
    isOpen_interior (hP'.isPolyhedron.isClosed.frontier_subset.trans nest')
    (fr.subset (mem_image_of_mem f hx)) hy
  have hfixW : EqOn h id (interior W)ᶜ :=
    fixh.mono (compl_subset_compl.mpr (interior_subset.trans inside'))
  exact ⟨f.trans h, pf.trans ph, compose_fixed f h fixf hfixW,
    compose_image f h fP hP₁, compose_image f h fQ (preserve_window h fixh),
    compose_image f h fW (preserve_window h hfixW), hxy⟩

end RauzyN4.BingCrossShellFlags
