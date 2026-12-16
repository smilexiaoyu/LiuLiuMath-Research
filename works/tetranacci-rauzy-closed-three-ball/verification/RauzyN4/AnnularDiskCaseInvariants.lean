import RauzyN4.AnnularDiskCaseDescent
import RauzyN4.AnnularDoubleOpenCopy
import RauzyN4.AnnularSurgeryCleanLate
import RauzyN4.PlanarAnnulusSource

/-!
The complete disk-case consumer in the actual double.  The open target
side is produced from the actual copy and its actual boundary wall.
The operation retains the literal source, its annular parameter, all
boundary values, the late whole-source singleton fibers, and the given
relative boundary buffer.  Both disk configurations are selected and
resolved by the actual disk-case producer.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDiskCaseInvariants
open AnnularNormalization AnnularDoubleModel AnnularDoubleOpenCopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K = @boundaryComplex F _ _ (Classical.decEq F) n K := by
  exact congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

/-- The actual standard annular parameter determines the entire
frontier of the finite planar source. -/
theorem frontier_eq_parameter_ends
    {P : Set Plane} (hP : IsPolyhedron P)
    {κ : (Fin 3 → ℝ) × ℝ → Plane}
    (hκ : IsPLHomeomorphOn κ Cylinder P) :
    frontier P = κ '' (Circle ×ˢ ({0, 1} : Set ℝ)) := by
  obtain ⟨K, hKfin, hKspace⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  have hκK : IsPLHomeomorphOn κ Cylinder K.space := hKspace.symm ▸ hκ
  obtain ⟨hK, hKbd⟩ :=
    PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus K hκK
  have hfront := frontier_space_eq_boundaryComplex_space_of_finrank (by simp) K hK
  simp only [boundaryComplex_eq_canonical] at hfront hKbd
  have hfr := hfront.trans hKbd
  rw [hKspace] at hfr
  exact hfr

theorem late_parameter_mem_frontier
    {P : Set Plane} (hP : IsPolyhedron P)
    {κ : (Fin 3 → ℝ) × ℝ → Plane}
    (hκ : IsPLHomeomorphOn κ Cylinder P)
    {z : Fin 3 → ℝ} (hz : z ∈ Circle) :
    κ (z, 1) ∈ frontier P := by
  rw [frontier_eq_parameter_ends hP hκ]
  exact ⟨(z, 1), ⟨hz, Or.inr rfl⟩, rfl⟩

/-- Pointwise preservation of the specified late values gives equality
of the actual continuous circle maps, even when a later case changes
the source carrier or its parameter. -/
theorem levelMap_eq_of_late_eq
    {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    (D G : FiniteSurfaceMap M)
    {κ η : (Fin 3 → ℝ) × ℝ → Plane}
    (hκ : IsPLHomeomorphOn κ Cylinder D.domain)
    (hη : IsPLHomeomorphOn η Cylinder G.domain)
    (hlate : ∀ z ∈ Circle, G (η (z, 1)) = D (κ (z, 1))) :
    AnnularEssentialLoop.levelMap hη G.carrierMap 1 =
      AnnularEssentialLoop.levelMap hκ D.carrierMap 1 := by
  ext z
  change G (η ((z : Fin 3 → ℝ), 1)) = D (κ ((z : Fin 3 → ℝ), 1))
  exact hlate z z.property

/-- All disk-case induction invariants in the actual second copy.
There is no externally supplied open target region, clean cap, paired
disk, branch count, or new normal map.  The annular parameter in the
conclusion is literally the input parameter κ. -/
theorem exists_actual_disk_case_with_invariants
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : FiniteSurfaceMap (double 3 N).space)
      (κ : (Fin 3 → ℝ) × ℝ → Plane),
      ∀ hκ : IsPLHomeomorphOn κ Cylinder D.domain,
      (∀ x ∈ D.domain, ∃ W ∈ 𝓝[D.domain] x, InjOn (⇑D) W) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (⇑e '' (e.source ∩ boundaryWall N)) (e y)) →
      MapsTo (⇑D) D.domain (copyCarrier N) →
      (∀ z ∈ Circle,
        D.domain ∩ (⇑D) ⁻¹' {D (κ (z, 1))} = {κ (z, 1)}) →
      ∀ B : Set (double 3 N).space,
      (∀ z ∈ (⇑D) '' frontier D.domain, B ∈ 𝓝[boundaryWall N] z) →
      ¬ (AnnularEssentialLoop.levelMap hκ D.carrierMap 1).Nullhomotopic →
      ∀ (T : AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet (⇑D) D.domain)
          (Subtype.val '' boundaryWall N)),
      ∀ (A : AnnularSourceSheets.Data D.domain (Subtype.val ∘ ⇑D) T.carrier
          (fun c => Disjoint (T.carrier c) (Subtype.val '' boundaryWall N))),
      (∃ c, Disjoint (T.carrier c) (Subtype.val '' boundaryWall N) ∧ ∃ b Q,
        IsPLBall 2 Q ∧ Q ⊆ D.domain ∧ frontier Q = A.sheet c b) →
      ∃ (G : FiniteSurfaceMap (double 3 N).space) (I : Finset T.Branch)
        (hκG : IsPLHomeomorphOn κ Cylinder G.domain),
        G.domain = D.domain ∧
        EqOn (⇑G) (⇑D) (frontier D.domain) ∧
        MapsTo (⇑G) G.domain (copyCarrier N) ∧
        G.domain ∩ (⇑G) ⁻¹' boundaryWall N = frontier G.domain ∧
        (∀ x ∈ G.domain, ∃ W ∈ 𝓝[G.domain] x, InjOn (⇑G) W) ∧
        (∀ y, (G.domain ∩ (⇑G) ⁻¹' {y}).encard ≤ 2) ∧
        (∀ y ∈ doublePointSet (⇑G) G.domain,
          ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
            HasPLNormalDoubleCrossingAt (⇑e ∘ ⇑G) (G.domain ∩ (⇑G) ⁻¹' e.source)
              (⇑e '' (e.source ∩ boundaryWall N)) (e y)) ∧
        (∀ z ∈ Circle, G (κ (z, 1)) = D (κ (z, 1))) ∧
        (∀ z ∈ Circle,
          G.domain ∩ (⇑G) ⁻¹' {G (κ (z, 1))} = {κ (z, 1)}) ∧
        (∀ z ∈ (⇑G) '' frontier G.domain, B ∈ 𝓝[boundaryWall N] z) ∧
        ¬ (AnnularEssentialLoop.levelMap hκG G.carrierMap 1).Nullhomotopic ∧
        doublePointSet (⇑G) G.domain ⊆ doublePointSet (⇑D) D.domain ∧
        I.card < Fintype.card T.Branch ∧
        doublePointSet (⇑G) G.domain = ⋃ c ∈ I, T.inCarrier (double 3 N).space c := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D κ hκ hloc hfiber hproper hnormal hcopy hclean B hbuffer hlate T A hne
  let R := boundaryRelSubdivision 3 N
  let Bd := boundaryComplex 3 N
  letI : Finite R.faces := (boundaryRelSubdivision_faces_finite 3 N).to_subtype
  letI : Finite (double 3 N).faces :=
    (gluedComplex_faces_finite R N (isGlueIso_id Bd)
      (boundaryComplex_faces_subset 3 N)
      (boundaryComplex_full_boundaryRelSubdivision 3 N)).to_subtype
  obtain ⟨hUopen, _, hUBd⟩ := open_copy_data N hN
  have hinterU : (⇑D) '' interior D.domain ⊆ copyCarrier N \ boundaryWall N :=
    image_interior_subset_open_copy N hcopy hproper
  obtain ⟨G, I, hGdom, hfixed, himage, hGproper, hGloc, hGfiber,
      hGnormal, hGsub, hIcard, hGdouble⟩ :=
    AnnularNormalization.exists_actual_disk_case_descent (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
      D κ hκ (boundaryWall N) hloc hfiber hproper hnormal hlate T A hne
      hUopen hUBd hinterU
  have hκG : IsPLHomeomorphOn κ Cylinder G.domain := by
    rw [hGdom]
    exact hκ
  have hGcopy : MapsTo (⇑G) G.domain (copyCarrier N) :=
    mapsTo_copy_of_image_control N hcopy himage
  have hlateEq : ∀ z ∈ Circle, G (κ (z, 1)) = D (κ (z, 1)) := by
    intro z hz
    exact hfixed (late_parameter_mem_frontier D.domainData.isPolyhedron hκ hz)
  have hGsub' : doublePointSet (⇑G) D.domain ⊆ doublePointSet (⇑D) D.domain := by
    have hs := hGsub
    rw [hGdom] at hs
    exact hs
  have hGclean : ∀ z ∈ Circle,
      G.domain ∩ (⇑G) ⁻¹' {G (κ (z, 1))} = {κ (z, 1)} := by
    intro z hz
    rw [hGdom]
    exact AnnularSurgeryCleanLate.unique_fiber_of_fixed_of_doublePointSet_subset
      (hκ.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩)
      (hlateEq z hz) (hclean z hz) hGsub'
  have hGbuffer : ∀ z ∈ (⇑G) '' frontier G.domain,
      B ∈ 𝓝[boundaryWall N] z := by
    rintro z ⟨x, hxf, rfl⟩
    have hxD : x ∈ frontier D.domain := by
      rw [← hGdom]
      exact hxf
    rw [hfixed hxD]
    exact hbuffer (D x) ⟨x, hxD, rfl⟩
  have hGnonnull : ¬ (AnnularEssentialLoop.levelMap hκG G.carrierMap 1).Nullhomotopic := by
    intro hnull
    exact hlate ((levelMap_eq_of_late_eq D G hκ hκG hlateEq) ▸ hnull)
  exact ⟨G, I, hκG, hGdom, hfixed, hGcopy, hGproper, hGloc, hGfiber, hGnormal,
    hlateEq, hGclean, hGbuffer, hGnonnull, hGsub, hIcard, hGdouble⟩

end RauzyN4.AnnularDiskCaseInvariants
