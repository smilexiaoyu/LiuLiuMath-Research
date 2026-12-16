import RauzyN4.ProperDiskCut
import RauzyN4.AnnularMeridianBoundary

/-!
The actual meridian cut has an actual spherical boundary and its
literal remainder is a PL ball.  The proof uses the internally
constructed disk prism and caps, the actual boundary annulus
complement and the paid PL sphere separation theorem.  It does not
infer a three-dimensional product from homology or Euler data alone.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ProperDiskCutSphere

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

local instance boundary_finite (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- A disk cut of a connected chi-zero boundary along a
nonseparating actual rim has an actual PL sphere as new boundary. -/
theorem boundary_sphere_of_nonseparating_rim
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hdim : Module.finrank ℝ E = 3)
    (hBc : IsConnected (boundaryComplex 3 N).space)
    (hBχ : eulerChar (boundaryComplex 3 N) = 0)
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    (hr : IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D)
    (T : ProperDiskCut.Data N D U r)
    (hnonsep : IsPreconnected ((boundaryComplex 3 N).space \ (r '' Circle))) :
    IsPLSphere 2 (boundaryComplex 3 T.remainder).space := by
  letI : Finite T.neighborhood.faces := T.finite_neighborhood.to_subtype
  letI : Finite T.remainder.faces := T.finite_remainder.to_subtype
  let B := boundaryComplex 3 N
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex N hN
  have hJ : IsPLSphere 1 (r '' Circle) := hr.isPLSphere_image_stdSimplexBoundary
  have hWB : T.wall ⊆ B.space := fun _ hx => (T.boundary_trace.symm.subset hx).2
  obtain ⟨A, R, hAfin, hRfin, hA, hR, hAwall, hRsp, _, hRbd, hmeet, hcover⟩ :=
    hB.exists_annulus_complement B hJ (by norm_num : (-1 : ℝ) < 1) T.wall_product hWB
  letI : Finite A.faces := hAfin.to_subtype
  letI : Finite R.faces := hRfin.to_subtype
  have hmeet' : T.wall ∩ R.space = T.wallMap '' ((r '' Circle) ×ˢ {(-1 : ℝ), 1}) := by
    rwa [hAwall] at hmeet
  have hcover' : T.wall ∪ R.space = B.space := by rwa [hAwall] at hcover
  have hRc : IsConnected R.space := DifferentialGeometry.Topology.isConnected_complement_of_bicollar
    hJ.isConnected hJ.isPolyhedron.isCompact (isPolyhedron_space R).isClosed
    (by rwa [union_comm]) (by rwa [inter_comm])
    T.wall_product.isPiecewiseAffineOn.continuousOn T.wall_product.bijOn T.wall_middle hnonsep
  have hRB : R.space ⊆ B.space := fun _ hx => hcover'.subset (Or.inr hx)
  have hcap₀B : T.cap0 ⊆ T.neighborhood.space := fun _ hx =>
    (isPolyhedron_space T.neighborhood).isClosed.frontier_subset
      (T.frontier_neighborhood.symm.subset (Or.inl (Or.inr hx)))
  have hcap₁B : T.cap1 ⊆ T.neighborhood.space := fun _ hx =>
    (isPolyhedron_space T.neighborhood).isClosed.frontier_subset
      (T.frontier_neighborhood.symm.subset (Or.inr hx))
  have hcap₀R : T.cap0Map '' Circle ⊆ R.space := by
    intro x hx
    have h : x ∈ T.wallMap '' ((r '' Circle) ×ˢ {(-1 : ℝ), 1}) := by
      obtain ⟨p, hp, hpx⟩ := T.cap0_boundary.subset hx
      exact ⟨p, ⟨hp.1, Or.inl hp.2⟩, hpx⟩
    exact boundaryComplex_space_subset 2 R (hRbd.symm.subset h)
  have hcap₁R : T.cap1Map '' Circle ⊆ R.space := by
    intro x hx
    have h : x ∈ T.wallMap '' ((r '' Circle) ×ˢ {(-1 : ℝ), 1}) := by
      obtain ⟨p, hp, hpx⟩ := T.cap1_boundary.subset hx
      exact ⟨p, ⟨hp.1, Or.inr hp.2⟩, hpx⟩
    exact boundaryComplex_space_subset 2 R (hRbd.symm.subset h)
  have hmeet₀ : R.space ∩ T.cap0 = T.cap0Map '' Circle := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxcap⟩
      exact T.wall_cap0.subset ⟨T.boundary_trace.subset ⟨hcap₀B hxcap, hRB hxR⟩, hxcap⟩
    · intro x hx
      exact ⟨hcap₀R hx, (T.wall_cap0.symm.subset hx).2⟩
  have hmeet₁ : R.space ∩ T.cap1 = T.cap1Map '' Circle := by
    apply Subset.antisymm
    · rintro x ⟨hxR, hxcap⟩
      exact T.wall_cap1.subset ⟨T.boundary_trace.subset ⟨hcap₁B hxcap, hRB hxR⟩, hxcap⟩
    · intro x hx
      exact ⟨hcap₁R hx, (T.wall_cap1.symm.subset hx).2⟩
  obtain ⟨P, hPfin, hP, hPc, _, hPχ, _, _, hPspace⟩ :=
    hB.exists_capped_annulus_complement B R hBc hdim hR hRc hJ
      (by norm_num : (-1 : ℝ) < 1) T.wall_product hcover' hmeet' hRbd
      T.cap0_product T.cap1_product T.caps_disjoint hmeet₀ hmeet₁ T.cap0_boundary T.cap1_boundary
  letI : Finite P.faces := hPfin.to_subtype
  have hPχ' : eulerChar P = 2 := by
    change eulerChar P = eulerChar (boundaryComplex 3 N) + 2 at hPχ
    rwa [hBχ, zero_add] at hPχ
  have hPsphere : IsPLSphere 2 P.space := hP.isPLSphere_two_of_faceEulerChar_eq_two P hPc hPχ'
  have heq : (boundaryComplex 3 T.remainder).space = P.space := by
    rw [T.remainder_boundary, hPspace, hRsp, union_assoc]
  exact heq.symm ▸ hPsphere

private theorem linear_image_pl
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn e P (e '' P) := by
  have hpw := isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    (hpw.mono_of_isPolyhedron hP (subset_univ P)) e.injective.injOn.bijOn_image

/-- Use the paid Euclidean PL sphere separation result on the same
actual carrier, transporting through an internally chosen linear
coordinate equivalence when necessary. -/
theorem isPLBall_of_actual_boundary_sphere
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hdim : Module.finrank ℝ E = 3)
    (hSphere : IsPLSphere 2 (boundaryComplex 3 K).space) : IsPLBall 3 K.space := by
  have hfront : frontier K.space = (boundaryComplex 3 K).space := by
    simpa only [boundaryComplex_eq_canonical] using
      frontier_space_eq_boundaryComplex_space_of_finrank hdim K hK
  have hint : (interior K.space).Nonempty := by
    by_contra hn
    have hempty : interior K.space = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    obtain ⟨x, hx⟩ := hSphere.nonempty
    have hxcl := hK.subset_closure_interior_space hdim (boundaryComplex_space_subset 3 K hx)
    simpa only [hempty, closure_empty, mem_empty_iff_false] using hxcl
  have hopen : IsOpen (K.space \ (boundaryComplex 3 K).space) := by
    rw [← hfront, self_sdiff_frontier]
    exact isOpen_interior
  have hne : (K.space \ (boundaryComplex 3 K).space).Nonempty := by
    rwa [← hfront, self_sdiff_frontier]
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ContinuousLinearEquiv.ofFinrankEq (by simpa using hdim)
  have heK := linear_image_pl e (isPolyhedron_space K)
  have heSphere := hSphere.of_isPLHomeomorphOn (linear_image_pl e hSphere.isPolyhedron)
  have hcompact : IsCompact (e '' K.space) := (isPolyhedron_space K).isCompact.image e.continuous
  have hsub : e '' (boundaryComplex 3 K).space ⊆ e '' K.space :=
    image_mono (boundaryComplex_space_subset 3 K)
  have heopen : IsOpen (e '' K.space \ e '' (boundaryComplex 3 K).space) := by
    rw [← image_sdiff e.injective]
    exact e.toHomeomorph.isOpenMap _ hopen
  have hene : (e '' K.space \ e '' (boundaryComplex 3 K).space).Nonempty := by
    rw [← image_sdiff e.injective]
    exact hne.image e
  have hBall := (heSphere.isPLBall_of_isOpen_sdiff hcompact hsub heopen hene).1
  exact hBall.of_isPLHomeomorphOn heK.symm

/-- Same actual annulus neighborhood, internally constructed meridian
and actual disk cut: the remainder is an actual PL ball.  No caller
supplies nonseparation, a sphere, contractibility or a ball witness. -/
theorem actual_meridian_cut_is_ball
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    {S : RelativeAnnulusSeam.Coordinates C} (M : ActualAnnularMeridian.Data S)
    {V : Set E} (T : ProperDiskCut.Data C.neighborhood M.disk V M.parameter) :
    IsPLBall 3 T.remainder.space := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  letI : Finite T.remainder.faces := T.finite_remainder.to_subtype
  obtain ⟨_, hBc, _, hBχ⟩ :=
    RelativeAnnulusCutBoundary.actual_boundary_connected_orientable_euler_zero N hN hNor C hf hproper
  have hn := AnnularMeridianBoundary.rim_nonseparating hN hNor hf hproper M
  have hsphere := boundary_sphere_of_nonseparating_rim C.neighborhood C.neighborhood_manifold
    hdim hBc hBχ M.disk_homeomorph T hn
  exact isPLBall_of_actual_boundary_sphere T.remainder T.remainder_manifold hdim hsphere

/-- The complete actual geometric construction through the meridian
cut.  Only the given proper annulus and its constructed neighborhood
enter; all seam data, the meridian and the ball cut are produced. -/
theorem exists_actual_ball_cut
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (hNor : IsOrientable 3 N)
    (hdim : Module.finrank ℝ E = 3)
    {U : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (hproper : ∀ p ∈ Cylinder,
      f p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) :
    ∃ (S : RelativeAnnulusSeam.Coordinates C) (M : ActualAnnularMeridian.Data S)
      (T : ProperDiskCut.Data C.neighborhood M.disk univ M.parameter),
      IsPLBall 3 T.remainder.space := by
  letI : Finite C.neighborhood.faces := C.finite_neighborhood.to_subtype
  obtain ⟨S, ⟨M⟩⟩ := ActualAnnularMeridian.exists_actual_meridian N hN hNor C hf hproper
  obtain ⟨T⟩ := ProperDiskCut.exists_actual_cut C.neighborhood C.neighborhood_manifold hdim
    M.disk_homeomorph M.disk_in_neighborhood (M.disk_boundary.trans M.parameter_boundary.symm)
    isOpen_univ (subset_univ M.disk)
  exact ⟨S, M, T, actual_meridian_cut_is_ball N hN hNor hdim C hf hproper M T⟩

end RauzyN4.ProperDiskCutSphere
