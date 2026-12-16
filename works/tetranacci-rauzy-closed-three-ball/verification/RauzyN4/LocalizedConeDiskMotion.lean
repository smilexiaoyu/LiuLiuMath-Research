import RauzyN4.BoundaryMotionFixedGerm

/-!
A boundary-fixed move on an actual link disk is realised near the cone
apex by an actual ambient PL homeomorphism.  It is the identity outside
the actual cone ball and on its whole frontier.  The unwanted motion
of the outer link face is cancelled using an internally constructed
collar extension which is the identity near the apex.
-/
noncomputable section

open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.LocalizedConeDiskMotion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
local instance : DecidableEq E := Classical.decEq _

/-- The supplied link self-map is the old-to-new crosscut change, not
an ambient extension.  The actual ambient map, its localisation, and
its precise radial germ are all produced internally. -/
theorem exists_localized_radial_extension
    (hdim : Module.finrank ℝ E = 3)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] {p : E}
    (hp : IsConeBase p L) (hL : IsPLBall 2 L.space)
    {u : E → E} (hu : IsPLHomeomorphOn u L.space L.space)
    (hufix : EqOn u id (boundaryComplex 2 L).space) :
    ∃ (h : E ≃ₜ E) (G : E → E),
      IsPLHomeomorphOn h univ univ ∧
      EqOn h id (coneSet p L.space)ᶜ ∧
      EqOn h id (frontier (coneSet p L.space)) ∧
      IsPLHomeomorphOn G (coneSet p L.space) (coneSet p L.space) ∧
      G p = p ∧
      (∀ z ∈ L.space, ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
        G (p + s • (z - p)) = p + s • (u z - p)) ∧
      ∀ᶠ y in 𝓝[coneSet p L.space] p, h y = G y := by
  let C := coneComplex hp
  letI : Finite C.faces := (coneComplex_faces_finite hp (Set.toFinite L.faces)).to_subtype
  letI : Finite (boundaryComplex 2 L).faces := (boundaryComplex_faces_finite 2 L).to_subtype
  let hpB := hp.of_faces_subset (boundaryComplex_faces_subset 2 L)
  let S := coneComplex hpB
  letI : Finite S.faces :=
    (coneComplex_faces_finite hpB (boundaryComplex_faces_finite 2 L)).to_subtype
  have hC : IsPLBall 3 C.space := hp.isPLBall_of_isPLBall hL
  have hCm : IsCombinatorialManifoldWithBoundary 3 C := hC.isCombinatorialManifoldWithBoundary
  have hCspace : C.space = coneSet p L.space := coneComplex_space_eq_coneSet hp
  have hSspace : S.space = coneSet p (boundaryComplex 2 L).space :=
    coneComplex_space_eq_coneSet hpB
  have hfront : frontier C.space = (boundaryComplex 3 C).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank hdim C hCm
  have hbd : (boundaryComplex 3 C).space = L.space ∪ S.space := by
    rw [← hfront]
    exact frontier_coneComplex (n := 1) hdim hp hL
  have hLBd : L.space ⊆ (boundaryComplex 3 C).space := by
    intro z hz
    exact hbd.symm.subset (Or.inl hz)
  have hSC : S.space ⊆ C.space := by
    rw [hSspace, hCspace]
    exact coneSet_mono p (boundaryComplex_space_subset 2 L)
  have hLC : L.space ⊆ C.space := space_subset_coneComplex_space hp
  have hpC : p ∈ C.space := apex_mem_coneComplex_space hp
  have hpBd : p ∈ (boundaryComplex 3 C).space :=
    hbd.symm.subset (Or.inr (apex_mem_coneComplex_space hpB))
  obtain ⟨G, hG, hGu, hGp, hGrad, -⟩ :=
    exists_isPLHomeomorphOn_coneComplex_pair hp hp hu
  have hGside : EqOn G id S.space := by
    rw [hSspace]
    exact eqOn_id_coneSet_of_radial hGp hGrad (boundaryComplex_space_subset 2 L) hufix
  have hGL : G '' L.space = L.space := hGu.image_eq.trans hu.image_eq
  let invG := Function.invFunOn G C.space
  have hInv : IsPLHomeomorphOn invG C.space C.space := hG.symm
  have hGB : G '' (boundaryComplex 3 C).space = (boundaryComplex 3 C).space :=
    (boundaryComplex_space_of_isPLHomeomorphOn C C hCm hG).symm
  have hInvB : invG '' (boundaryComplex 3 C).space = (boundaryComplex 3 C).space :=
    (boundaryComplex_space_of_isPLHomeomorphOn C C hCm hInv).symm
  letI : Finite (boundaryComplex 3 C).faces := (boundaryComplex_faces_finite 3 C).to_subtype
  have hInvBd : IsPLHomeomorphOn invG (boundaryComplex 3 C).space
      (boundaryComplex 3 C).space := by
    have h := hInv.restrict (isPolyhedron_space (boundaryComplex 3 C))
      (boundaryComplex_space_subset 3 C)
    rwa [hInvB] at h
  have hInvSide : EqOn invG id S.space := by
    intro z hz
    calc
      invG z = invG (G z) := congrArg invG (hGside hz).symm
      _ = z := hG.bijOn.invOn_invFunOn.1 (hSC hz)
  have hrestSide : closure ((boundaryComplex 3 C).space \ L.space) ⊆ S.space := by
    apply closure_minimal _ (isPolyhedron_space S).isClosed
    rintro z ⟨hz, hzL⟩
    rcases hbd.subset hz with hz | hz
    · exact (hzL hz).elim
    · exact hz
  have hInvL : invG '' L.space = L.space := by
    apply Subset.antisymm
    · rintro z ⟨w, hw, rfl⟩
      obtain ⟨v, hv, hGv⟩ := hGL.symm.subset hw
      have hinv : invG (G v) = v := hG.bijOn.invOn_invFunOn.1 (hLC hv)
      rw [← hGv, hinv]
      exact hv
    · intro z hz
      exact ⟨G z, hGL.subset ⟨z, hz, rfl⟩,
        hG.bijOn.invOn_invFunOn.1 (hLC hz)⟩
  obtain ⟨r, hr⟩ := hL
  obtain ⟨F, hF, hFbd, hFgerm⟩ := BoundaryMotionFixedGerm.exists_extension_of_disk_support
    C hCm hr hLBd hInvBd (hInvSide.mono hrestSide) hInvL
  let H := F ∘ G
  have hH : IsPLHomeomorphOn H C.space C.space := hG.trans hF
  have hHbd : EqOn H id (boundaryComplex 3 C).space := by
    intro z hz
    change F (G z) = z
    rw [hFbd (hGB.subset ⟨z, hz, rfl⟩)]
    exact hG.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset 3 C hz)
  have hHfront : EqOn H id (frontier C.space) := by
    rw [hfront]
    exact hHbd
  have hgt : Filter.Tendsto G (𝓝[C.space] p) (𝓝[C.space] p) := by
    have h := (hG.isPiecewiseAffineOn.continuousOn p hpC).tendsto_nhdsWithin hG.bijOn.mapsTo
    rwa [hGp] at h
  have hHgerm : ∀ᶠ y in 𝓝[C.space] p, H y = G y :=
    hgt.eventually (hFgerm p hpBd hp.notMem_space)
  obtain ⟨h, hh, hhH, hhid⟩ := hH.exists_extension_of_eqOn_frontier hC.isPolyhedron hHfront
  refine ⟨h, G, hh, ?_, ?_, ?_, hGp, hGrad, ?_⟩
  · rwa [hCspace] at hhid
  · rw [← hCspace]
    intro z hz
    exact (hhH (hC.isPolyhedron.isClosed.frontier_subset hz)).trans (hHfront hz)
  · rwa [hCspace] at hG
  · rw [← hCspace]
    filter_upwards [self_mem_nhdsWithin, hHgerm] with y hy hyG
    exact (hhH hy).trans hyG

/-- The actual crosscut move on the link is constructed internally;
only the two actual proper crosscuts with their common endpoints enter.
No ambient motion or its support is supplied by the caller. -/
theorem exists_localized_crosscut_move
    (hdim : Module.finrank ℝ E = 3)
    {L : Geometry.SimplicialComplex ℝ E} [Finite L.faces] {p : E}
    (hp : IsConeBase p L)
    {r : (Fin 3 → ℝ) → E} (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) L.space)
    {A A' : Set E} {η η' : ℝ → E}
    (hη : IsPLHomeomorphOn η (Icc (0 : ℝ) 1) A)
    (hη' : IsPLHomeomorphOn η' (Icc (0 : ℝ) 1) A')
    (hAL : A ⊆ L.space) (hA'L : A' ⊆ L.space)
    (hmeet : A ∩ (r '' stdSimplexBoundary 2) = {η 0, η 1})
    (hmeet' : A' ∩ (r '' stdSimplexBoundary 2) = {η' 0, η' 1})
    (h0 : η' 0 = η 0) (h1 : η' 1 = η 1) :
    ∃ (h : E ≃ₜ E) (G : E → E),
      IsPLHomeomorphOn h univ univ ∧
      EqOn h id (coneSet p L.space)ᶜ ∧
      EqOn h id (frontier (coneSet p L.space)) ∧
      IsPLHomeomorphOn G (coneSet p L.space) (coneSet p L.space) ∧
      G p = p ∧ G '' coneSet p A = coneSet p A' ∧
      ∀ᶠ y in 𝓝[coneSet p L.space] p, h y = G y := by
  obtain ⟨u, hu, hufix, huA, -⟩ := FixedSideDiskMotion.exists_crosscut_move_fixing_boundary
    hr hη hη' hAL hA'L hmeet hmeet' h0 h1
  have huBd : EqOn u id (boundaryComplex 2 L).space := by
    rw [← hr.image_stdSimplexBoundary_eq_boundaryComplex L rfl]
    exact hufix
  obtain ⟨h, G, hh, hhout, hhfront, hG, hGp, hGrad, hgerm⟩ :=
    exists_localized_radial_extension hdim hp ⟨r, hr⟩ hu huBd
  refine ⟨h, G, hh, hhout, hhfront, hG, hGp, ?_, hgerm⟩
  rw [image_coneSet_of_radial hGp hGrad hAL, huA]

end RauzyN4.LocalizedConeDiskMotion
