import RauzyN4.OriginalFaithfulSlabIncompressibleCertified

/-!
Actual PL three-ball supports inside the same retained slab.  The
filling ball is produced from the accepted ChartSphereFilling property,
transported to the literal R3Coordinates carrier, proved disjoint from
a finite connected obstacle family, and enlarged inside its open
complement using the paid PL-ball enlargement theorem.

No ball, collar, supported isotopy or disk-exchange witness is an input.
The result supplies a support for a later relative disk exchange; it
does not assert that the exchange itself has been performed.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualSlabBallSupport

open SphericalCoreDomains R148ActualSphereCompactification OriginalPLSurfaceCore

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem linearEquiv_pl_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn e P (e '' P) := by
  have hpw := isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    (hpw.mono_of_isPolyhedron hP (subset_univ P)) e.injective.injOn.bijOn_image

/-- The retained filling gives a literal PL ball in the same coordinate
carrier, with the prescribed frontier and the whole ball in the interior. -/
theorem coordinate_ball_of_chartSphereFilling
    {p : SphereThree} {A S : Set R3Coordinates}
    (hfill : RetainedChartFillings.ChartSphereFilling p A)
    (hS : IsPLSphere 2 S) (hSA : S ⊆ interior A) :
    ∃ B : Set R3Coordinates,
      IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior A := by
  let e : R3Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have hecomp (x : R3Coordinates) :
      planeEuclideanHomeomorph (stableChart.symm x) = e x := by
    ext a
    fin_cases a <;> rfl
  let PS : Set stablePlane := stableChart.symm '' S
  have hPSimage : planeEuclideanHomeomorph '' PS = e '' S := by
    dsimp only [PS]
    rw [image_image]
    apply congrArg (fun f : R3Coordinates → EuclideanSpace ℝ (Fin 3) => f '' S)
    exact funext hecomp
  have hPS : IsPLSphere 2 (planeEuclideanHomeomorph '' PS) := by
    rw [hPSimage]
    exact hS.of_isPLHomeomorphOn (linearEquiv_pl_image e hS.isPolyhedron)
  have hPSchart : chartMap p '' PS = coordinateChart p '' S := by
    dsimp only [PS]
    rw [image_image]
    rfl
  have hPSin : chartMap p '' PS ⊆ interior (coordinateChart p '' A) := by
    rw [hPSchart]
    exact (image_mono hSA).trans ((coordinateChart_open p).isOpenMap.image_interior_subset A)
  obtain ⟨B, hBc, hBS, hB, hBin⟩ := hfill PS hPS hPSin
  let Q : Set R3Coordinates := stableChart '' B
  have hQimage : e.symm '' (planeEuclideanHomeomorph '' B) = Q := by
    rw [image_image]
    apply congrArg (fun f : stablePlane → R3Coordinates => f '' B)
    funext x
    apply e.injective
    rw [e.apply_symm_apply]
    have h := hecomp (stableChart x)
    rwa [stableChart.symm_apply_apply] at h
  have hQball : IsPLBall 3 Q := by
    have h := hB.of_isPLHomeomorphOn (linearEquiv_pl_image e.symm hB.isPolyhedron)
    rwa [hQimage] at h
  have hQfront : frontier Q = S := by
    change frontier (stableChart '' B) = S
    rw [← stableChart.image_frontier, hBS]
    change stableChart '' (stableChart.symm '' S) = S
    ext x
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa only [stableChart.apply_symm_apply] using hz
    · intro hx
      exact ⟨stableChart.symm x, ⟨x, hx, rfl⟩, stableChart.apply_symm_apply x⟩
  have hQchart : coordinateChart p '' Q = chartMap p '' B := by
    dsimp only [Q]
    rw [image_image]
    apply congrArg (fun f : stablePlane → SphereThree => f '' B)
    funext x
    change chartMap p (stableChart.symm (stableChart x)) = chartMap p x
    rw [stableChart.symm_apply_apply]
  refine ⟨Q, hQball, hQfront, ?_⟩
  intro x hx
  have hpre : x ∈ (coordinateChart p) ⁻¹' interior (coordinateChart p '' A) :=
    hBin (hQchart.subset ⟨x, hx, rfl⟩)
  rw [(coordinateChart_open p).isOpenMap.preimage_interior_eq_interior_preimage
      (coordinateChart_open p).continuous,
    preimage_image_eq _ (coordinateChart_open p).injective] at hpre
  exact hpre

/-- The paid arbitrary-small PL-ball enlargement, transported through
the fixed linear equivalence to the literal coordinate space. -/
theorem coordinate_ball_enlargement
    {B U : Set R3Coordinates} (hB : IsPLBall 3 B)
    (hU : IsOpen U) (hBU : B ⊆ U) :
    ∃ Bplus : Set R3Coordinates,
      IsPLBall 3 Bplus ∧ B ⊆ interior Bplus ∧ Bplus ⊆ U := by
  let e : R3Coordinates ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm
  have heB : IsPLBall 3 (e '' B) :=
    hB.of_isPLHomeomorphOn (linearEquiv_pl_image e hB.isPolyhedron)
  obtain ⟨Q, hQ, hBQ, hQU⟩ := heB.exists_isPLBall_subset_interior_of_isOpen
    (e.toHomeomorph.isOpenMap U hU) (image_mono hBU)
  refine ⟨e.symm '' Q,
    hQ.of_isPLHomeomorphOn (linearEquiv_pl_image e.symm hQ.isPolyhedron), ?_, ?_⟩
  · intro x hx
    exact (e.symm.toHomeomorph.image_interior Q).subset
      ⟨e x, hBQ (mem_image_of_mem e hx), e.symm_apply_apply x⟩
  · rintro x ⟨y, hy, rfl⟩
    obtain ⟨z, hz, hzy⟩ := hQU hy
    rw [← hzy]
    change e.symm (e z) ∈ U
    rw [e.symm_apply_apply]
    exact hz

/-- A connected obstacle disjoint from the filling sphere cannot be
trapped in its ball if it contains a point outside the slab interior. -/
theorem ball_disjoint_of_connected_anchor
    {A B S F : Set R3Coordinates}
    (hB : IsPLBall 3 B) (hfront : frontier B = S) (hBin : B ⊆ interior A)
    (hF : IsConnected F) (hFS : Disjoint F S)
    (hanchor : ∃ x ∈ F, x ∉ interior A) : Disjoint B F := by
  have hcover : F ⊆ interior B ∪ Bᶜ := by
    intro x hx
    by_cases hxB : x ∈ B
    · left
      by_contra hn
      exact disjoint_left.mp hFS hx (hfront.subset ⟨subset_closure hxB, hn⟩)
    · exact Or.inr hxB
  have hdis : Disjoint (interior B) Bᶜ :=
    disjoint_left.mpr (fun _ hx hxc => hxc (interior_subset hx))
  rcases hF.isPreconnected.subset_or_subset isOpen_interior
      hB.isPolyhedron.isClosed.isOpen_compl hdis hcover with hin | hout
  · obtain ⟨x, hxF, hxA⟩ := hanchor
    exact (hxA (hBin (interior_subset (hin hxF)))).elim
  · exact disjoint_left.mpr (fun _ hxB hxF => hout hxF hxB)

/-- The actual filling and its enlarged actual support are both
produced inside the same slab; the support avoids the entire finite
family.  A boundary point of each proper annulus supplies the anchor. -/
theorem exists_ball_support
    {p : SphereThree} {A S : Set R3Coordinates}
    (hfill : RetainedChartFillings.ChartSphereFilling p A)
    (hS : IsPLSphere 2 S) (hSA : S ⊆ interior A)
    {ι : Type*} [Finite ι] (F : ι → Set R3Coordinates)
    (hFc : ∀ i, IsCompact (F i)) (hFconn : ∀ i, IsConnected (F i))
    (hFS : ∀ i, Disjoint (F i) S)
    (hanchor : ∀ i, ∃ x ∈ F i, x ∉ interior A) :
    ∃ B Bplus : Set R3Coordinates,
      IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior A ∧
      IsPLBall 3 Bplus ∧ B ⊆ interior Bplus ∧ Bplus ⊆ interior A ∧
      ∀ i, Disjoint Bplus (F i) := by
  obtain ⟨B, hB, hfront, hBin⟩ := coordinate_ball_of_chartSphereFilling hfill hS hSA
  have havoid (i : ι) : Disjoint B (F i) :=
    ball_disjoint_of_connected_anchor hB hfront hBin (hFconn i) (hFS i) (hanchor i)
  let U := interior A \ ⋃ i, F i
  have hU : IsOpen U :=
    isOpen_interior.sdiff (isClosed_iUnion_of_finite (fun i => (hFc i).isClosed))
  have hBU : B ⊆ U := by
    intro x hx
    refine ⟨hBin hx, ?_⟩
    intro hxi
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hxi
    exact disjoint_left.mp (havoid i) hx hxi
  obtain ⟨Bplus, hBplus, hBBplus, hBplusU⟩ := coordinate_ball_enlargement hB hU hBU
  refine ⟨B, Bplus, hB, hfront, hBin, hBplus, hBBplus,
    fun _ hx => (hBplusU hx).1, ?_⟩
  intro i
  exact disjoint_left.mpr (fun _ hx hy => (hBplusU hx).2 (mem_iUnion.mpr ⟨i, hy⟩))

end RauzyN4.ActualSlabBallSupport

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open GeometricEngulfingGoal FiniteCapDecomposition

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree} {hp : p ∉ O}

/-- A uniform late-stage support producer for this same actual System.
Sphere fillings and the actual balls are obtained internally from the
original hypotheses; the obstacle family describes the finite surgery. -/
theorem System.eventually_actual_ball_support (d : System O hO p hp)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∀ k : ℕ, j < k → ∀ i : Index O,
      ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior (d.slabCoordinates j k i) →
      ∀ (ι : Type) [Finite ι] (F : ι → Set R3Coordinates),
        (∀ a, IsCompact (F a)) → (∀ a, IsConnected (F a)) →
        (∀ a, Disjoint (F a) S) →
        (∀ a, ∃ x ∈ F a, x ∉ interior (d.slabCoordinates j k i)) →
        ∃ B Bplus : Set R3Coordinates,
          IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior (d.slabCoordinates j k i) ∧
          IsPLBall 3 Bplus ∧ B ⊆ interior Bplus ∧
          Bplus ⊆ interior (d.slabCoordinates j k i) ∧ ∀ a, Disjoint Bplus (F a) := by
  obtain ⟨J, hJ⟩ := d.eventually_slab_filling hSF hno
  refine ⟨J, ?_⟩
  intro j hj k hjk i S hS hSA ι inst F hFc hFconn hFS hanchor
  exact ActualSlabBallSupport.exists_ball_support (hJ j hj k hjk i)
    hS hSA F hFc hFconn hFS hanchor

end RauzyN4.OriginalFaithfulEndSystem
