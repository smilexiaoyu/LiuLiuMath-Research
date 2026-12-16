import RauzyN4.ActualAnnularSourceSheets
import RauzyN4.AnnularDiskCaseInvariants
import RauzyN4.AnnularEssentialCaseInvariants
import RauzyN4.ReturningArcRegionDescent
import RauzyN4.AnnularBranchInduction
import RauzyN4.AnnularNonsingularCompletion

/-!
All three actual geometric cases close finite annular elimination.
The actual target triangulation, source sheets, innermost disk, paired
circles, returning arc and its tube are produced internally.  Repeated
surgery preserves one specified late loop and the original relative
boundary buffer.  The actual rebuilt branch count strictly decreases.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularElimination

open AnnularNormalization AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem finite_double_faces
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces] : Finite (double 3 N).faces := by
  let R := boundaryRelSubdivision 3 N
  let Bd := boundaryComplex 3 N
  letI : Finite R.faces := (boundaryRelSubdivision_faces_finite 3 N).to_subtype
  exact (gluedComplex_faces_finite R N (isGlueIso_id Bd)
    (boundaryComplex_faces_subset 3 N)
    (boundaryComplex_full_boundaryRelSubdivision 3 N)).to_subtype

/-- A nonempty actual singular locus always admits a full next stage.
The three geometric cases are exhaustive and no surgery witness is
an additional premise. -/
theorem exists_strict_next_stage_preserving_regions
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (B : Set (double 3 N).space) (γ : C(Circle, (double 3 N).space)),
      ¬ γ.Nullhomotopic →
      ∀ (S : Stage (boundaryWall N) B (copyCarrier N) γ)
        (T : AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
          (Subtype.val '' boundaryWall N)),
        Nat.card T.Branch ≠ 0 →
        ∃ (S' : Stage (boundaryWall N) B (copyCarrier N) γ) (J : Finset T.Branch),
          (∀ Region : Set (double 3 N).space,
            IsClopen (((↑) : ↥(B ∩ boundaryWall N) → (double 3 N).space) ⁻¹' Region) →
            MapsTo (S.map ∘ S.param) (Circle ×ˢ ({0} : Set ℝ)) Region →
            MapsTo (S'.map ∘ S'.param) (Circle ×ˢ ({0} : Set ℝ)) Region) ∧
          J.card < Fintype.card T.Branch ∧
          doublePointSet (⇑S'.map) S'.map.domain =
            ⋃ c ∈ J, T.inCarrier (double 3 N).space c := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  letI : Finite (double 3 N).faces := finite_double_faces N
  intro B γ hγ S T hnonzero
  obtain ⟨A⟩ := ActualAnnularSourceSheets.exists_source_sheets_for_actual_branches
    (double 3 N) (isCombinatorialManifold_double_succ_succ N hN)
    (IsOrientable.double N hN horN) S.map S.param S.param_pl S.locallyInjective
    S.fiber_le_two (boundaryWall N) S.proper S.normal T
  by_cases hDisk : ∃ c, Disjoint (T.carrier c) (Subtype.val '' boundaryWall N) ∧
      ∃ b Q, IsPLBall 2 Q ∧ Q ⊆ S.map.domain ∧ frontier Q = A.sheet c b
  · obtain ⟨G, J, hκG, _, hfixed, hcopy, hproper, hloc, hcard, hnormal,
      hlate, hclean, hbuffer, _, _, hstrict, hnew⟩ :=
      AnnularDiskCaseInvariants.exists_actual_disk_case_with_invariants N hN
        S.map S.param S.param_pl S.locallyInjective S.fiber_le_two S.proper S.normal
        S.image_side S.late_clean B S.boundary_buffer (S.late_nonnull hγ) T A hDisk
    refine ⟨{
      map := G
      param := S.param
      param_pl := hκG
      image_side := hcopy
      proper := hproper
      locallyInjective := hloc
      fiber_le_two := hcard
      normal := hnormal
      boundary_buffer := hbuffer
      late_exact := ?_
      late_clean := hclean
    }, J, ?_, hstrict, hnew⟩
    · intro z hz
      exact (hlate z hz).trans (S.late_exact z hz)
    · intro Region _ hRegion p hp
      have hpfront : S.param p ∈ frontier S.map.domain := by
        rw [AnnularDiskCaseInvariants.frontier_eq_parameter_ends
          S.map.domainData.isPolyhedron S.param_pl]
        exact ⟨p, ⟨hp.1, Or.inl hp.2⟩, rfl⟩
      change G (S.param p) ∈ Region
      rw [hfixed hpfront]
      exact hRegion hp
  · have hpos : 0 < Fintype.card T.Branch := by
      have hne : Fintype.card T.Branch ≠ 0 := by
        simpa only [Nat.card_eq_fintype_card] using hnonzero
      exact Nat.pos_of_ne_zero hne
    obtain ⟨c⟩ := Fintype.card_pos_iff.mp hpos
    by_cases hc : Disjoint (T.carrier c) (Subtype.val '' boundaryWall N)
    · obtain ⟨G, J, _, hκG, hlate, hclean, hcopy, hproper, hbuffer,
        _, hloc, hcard, hnormal, _, hstrict, hnew, _, _, hearly⟩ :=
        AnnularEssentialCaseInvariants.exists_step_in_actual_double N hN
          S.map S.param S.param_pl S.image_side S.proper S.late_clean
          S.locallyInjective S.fiber_le_two S.normal B S.boundary_buffer_range
          T A hDisk c hc
      refine ⟨{
        map := G
        param := S.param
        param_pl := hκG
        image_side := hcopy
        proper := hproper
        locallyInjective := hloc
        fiber_le_two := hcard
        normal := hnormal
        boundary_buffer := ?_
        late_exact := ?_
        late_clean := hclean
      }, J, ?_, hstrict, hnew⟩
      · rintro y ⟨x, hx, rfl⟩
        exact hbuffer (G x) ⟨⟨x, hx⟩, rfl⟩
      · intro z hz
        exact (hlate z hz).trans (S.late_exact z hz)
      · intro Region _ hRegion p hp
        have hmem : G (S.param p) ∈
            (⇑G) '' (S.param '' (Circle ×ˢ ({0} : Set ℝ))) :=
          ⟨S.param p, ⟨p, hp, rfl⟩, rfl⟩
        rw [hearly] at hmem
        obtain ⟨x, ⟨q, hq, rfl⟩, hqx⟩ := hmem
        change G (S.param p) ∈ Region
        rw [← hqx]
        exact hRegion hq
    · have hmeets : (T.carrier c ∩ Subtype.val '' boundaryWall N).Nonempty := by
        rcases T.branch_circle_or_arc c with hcircle | harc
        · exact (hc hcircle.2).elim
        · exact harc.2
      obtain ⟨R, hRegions⟩ := ReturningArcDescent.exists_step_in_actual_double_preserving_regions N hN
        S.map S.param S.param_pl B S.image_side S.proper S.late_clean
        S.locallyInjective S.fiber_le_two S.normal S.boundary_buffer T c hmeets
      refine ⟨{
        map := R.map
        param := R.param
        param_pl := R.param_pl
        image_side := R.image_side
        proper := R.proper
        locallyInjective := R.locallyInjective
        fiber_le_two := R.fiber_le_two
        normal := R.normal
        boundary_buffer := R.boundary_buffer
        late_exact := ?_
        late_clean := R.late_clean
      }, R.survivors, ?_, R.strict_decrease, R.double_eq⟩
      · intro z hz
        exact (R.late_exact z hz).trans (S.late_exact z hz)
      · exact hRegions

theorem exists_strict_next_stage
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (B : Set (double 3 N).space) (γ : C(Circle, (double 3 N).space)),
      ¬ γ.Nullhomotopic →
      ∀ (S : Stage (boundaryWall N) B (copyCarrier N) γ)
        (T : AnnularFiniteBranches.Data
          (Subtype.val '' doublePointSet (⇑S.map) S.map.domain)
          (Subtype.val '' boundaryWall N)),
        Nat.card T.Branch ≠ 0 →
        ∃ (S' : Stage (boundaryWall N) B (copyCarrier N) γ) (J : Finset T.Branch),
          J.card < Fintype.card T.Branch ∧
          doublePointSet (⇑S'.map) S'.map.domain =
            ⋃ c ∈ J, T.inCarrier (double 3 N).space c := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro B γ hγ S T hT
  obtain ⟨S', J, _, hstrict, hnew⟩ :=
    exists_strict_next_stage_preserving_regions N hN horN B γ hγ S T hT
  exact ⟨S', J, hstrict, hnew⟩

/-- Actual finite normal annuli terminate at an actual nonsingular
stage, keeping their fixed late loop and their original wall buffer. -/
theorem exists_nonsingular_stage
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (B : Set (double 3 N).space) (γ : C(Circle, (double 3 N).space)),
      ¬ γ.Nullhomotopic → ∀ S : Stage (boundaryWall N) B (copyCarrier N) γ,
      ∃ S' : Stage (boundaryWall N) B (copyCarrier N) γ,
        doublePointSet (⇑S'.map) S'.map.domain = ∅ := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  letI : Finite (double 3 N).faces := finite_double_faces N
  intro B γ hγ S
  exact exists_nonsingular_stage_of_strict_deletion (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
    (exists_strict_next_stage N hN horN B γ hγ) S

/-- The early boundary keeps any specified relatively clopen region
of the original common wall throughout the actual finite descent. -/
theorem exists_nonsingular_stage_in_region
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (B Region : Set (double 3 N).space) (γ : C(Circle, (double 3 N).space)),
      IsClopen (((↑) : ↥(B ∩ boundaryWall N) → (double 3 N).space) ⁻¹' Region) →
      ¬ γ.Nullhomotopic → ∀ S : Stage (boundaryWall N) B (copyCarrier N) γ,
      MapsTo (S.map ∘ S.param) (Circle ×ˢ ({0} : Set ℝ)) Region →
      ∃ S' : Stage (boundaryWall N) B (copyCarrier N) γ,
        MapsTo (S'.map ∘ S'.param) (Circle ×ˢ ({0} : Set ℝ)) Region ∧
        doublePointSet (⇑S'.map) S'.map.domain = ∅ := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  letI : Finite (double 3 N).faces := finite_double_faces N
  intro B Region γ hRegion hγ S hS
  exact exists_nonsingular_stage_preserving (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
    (fun T : Stage (boundaryWall N) B (copyCarrier N) γ =>
      MapsTo (T.map ∘ T.param) (Circle ×ˢ ({0} : Set ℝ)) Region) (by
        intro T hT U hU
        obtain ⟨T', J, hregions, hstrict, hnew⟩ :=
          exists_strict_next_stage_preserving_regions N hN horN B γ hγ T U hU
        exact ⟨T', J, hregions Region hRegion hT, hstrict, hnew⟩) S hS

/-- A complete geometric consumer: only the original actual normal
annulus is supplied.  Elimination, the finite termination argument,
return to the original manifold, and the embedded annulus are built
inside this theorem. -/
theorem exists_embedded_annulus_from_actual_normal_map
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : FiniteSurfaceMap (double 3 N).space)
      (κ : (Fin 3 → ℝ) × ℝ → Plane),
      ∀ hκ : IsPLHomeomorphOn κ Cylinder D.domain,
      MapsTo (⇑D) D.domain (copyCarrier N) →
      D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ boundaryWall N)) (e y)) →
      (∀ z ∈ Circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (z, 1))} = {κ (z, 1)}) →
      ¬ (AnnularEssentialLoop.levelMap hκ D.carrierMap 1).Nullhomotopic →
      ∀ (V : Set E),
      (∀ z ∈ range D.boundary, markedBoundary N V ∈ 𝓝[boundaryWall N] z) →
      ∀ (γ₀ : (Fin 3 → ℝ) → E), MapsTo γ₀ Circle N.space →
      (∀ z ∈ Circle, (D (κ (z, 1)) : E × E × ℝ) = inclusion N (γ₀ z)) →
      ∃ k : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
        (∀ z ∈ Circle, k (z, 1) = γ₀ z) ∧
        (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
        MapsTo k (Circle ×ˢ ({0, 1} : Set ℝ)) ((boundaryComplex 3 N).space ∩ V) := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D κ hκ hcopy hproper hloc hcard hnormal hclean hnonNull V hbuffer γ₀ hγ₀ hlate
  let γ := AnnularEssentialLoop.levelMap hκ D.carrierMap 1
  let S : Stage (boundaryWall N) (markedBoundary N V) (copyCarrier N) γ := {
    map := D
    param := κ
    param_pl := hκ
    image_side := hcopy
    proper := hproper
    locallyInjective := hloc
    fiber_le_two := hcard
    normal := hnormal
    boundary_buffer := by
      rintro y ⟨x, hx, rfl⟩
      exact hbuffer (D x) ⟨⟨x, hx⟩, rfl⟩
    late_exact := by intro z hz; rfl
    late_clean := hclean
  }
  obtain ⟨S', hempty⟩ := exists_nonsingular_stage N hN horN (markedBoundary N V) γ hnonNull S
  have hlate' (z : Fin 3 → ℝ) (hz : z ∈ Circle) :
      (S'.map (S'.param (z, 1)) : E × E × ℝ) = inclusion N (γ₀ z) := by
    rw [S'.late_exact z hz]
    exact hlate z hz
  obtain ⟨k, hk, hkN, hkLate, hkProper, hkBuffer, _⟩ :=
    exists_actual_embedded_annulus_of_empty_double_locus N hN
      S'.map S'.param S'.param_pl S'.image_side S'.proper hempty
      γ₀ hγ₀ hlate' V S'.boundary_buffer_range
  exact ⟨k, hk, hkN, hkLate, hkProper, hkBuffer⟩

/-- Marked early-region form, used when descending to the two actual
boundary faces of the original slab. -/
theorem exists_embedded_annulus_from_actual_normal_map_in_region
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ (D : FiniteSurfaceMap (double 3 N).space)
      (κ : (Fin 3 → ℝ) × ℝ → Plane),
      ∀ hκ : IsPLHomeomorphOn κ Cylinder D.domain,
      MapsTo (⇑D) D.domain (copyCarrier N) →
      D.domain ∩ (⇑D) ⁻¹' boundaryWall N = frontier D.domain →
      (∀ x ∈ D.domain, ∃ U ∈ 𝓝[D.domain] x, InjOn (⇑D) U) →
      (∀ y, (D.domain ∩ (⇑D) ⁻¹' {y}).encard ≤ 2) →
      (∀ y ∈ doublePointSet (⇑D) D.domain,
        ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) (double 3 N).space, y ∈ e.source ∧
          HasPLNormalDoubleCrossingAt (e ∘ D) (D.domain ∩ (⇑D) ⁻¹' e.source)
            (e '' (e.source ∩ boundaryWall N)) (e y)) →
      (∀ z ∈ Circle, D.domain ∩ (⇑D) ⁻¹' {D (κ (z, 1))} = {κ (z, 1)}) →
      ¬ (AnnularEssentialLoop.levelMap hκ D.carrierMap 1).Nullhomotopic →
      ∀ (V : Set E),
      (∀ z ∈ range D.boundary, markedBoundary N V ∈ 𝓝[boundaryWall N] z) →
      ∀ (R : Set E),
      IsClopen (((↑) : ↥(markedBoundary N V ∩ boundaryWall N) → (double 3 N).space) ⁻¹'
        markedBoundary N R) →
      MapsTo (D ∘ κ) (Circle ×ˢ ({0} : Set ℝ)) (markedBoundary N R) →
      ∀ (γ₀ : (Fin 3 → ℝ) → E), MapsTo γ₀ Circle N.space →
      (∀ z ∈ Circle, (D (κ (z, 1)) : E × E × ℝ) = inclusion N (γ₀ z)) →
      ∃ k : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
        (∀ z ∈ Circle, k (z, 1) = γ₀ z) ∧
        (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
        MapsTo k (Circle ×ˢ ({0, 1} : Set ℝ)) ((boundaryComplex 3 N).space ∩ V) ∧
        MapsTo k (Circle ×ˢ ({0} : Set ℝ)) ((boundaryComplex 3 N).space ∩ R) := by
  letI := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D κ hκ hcopy hproper hloc hcard hnormal hclean hnonNull V hbuffer R hRegion hearly γ₀ hγ₀ hlate
  let γ := AnnularEssentialLoop.levelMap hκ D.carrierMap 1
  let S : Stage (boundaryWall N) (markedBoundary N V) (copyCarrier N) γ := {
    map := D
    param := κ
    param_pl := hκ
    image_side := hcopy
    proper := hproper
    locallyInjective := hloc
    fiber_le_two := hcard
    normal := hnormal
    boundary_buffer := by
      rintro y ⟨x, hx, rfl⟩
      exact hbuffer (D x) ⟨⟨x, hx⟩, rfl⟩
    late_exact := by intro z hz; rfl
    late_clean := hclean
  }
  obtain ⟨S', hS'early, hempty⟩ := exists_nonsingular_stage_in_region N hN horN
    (markedBoundary N V) (markedBoundary N R) γ hRegion hnonNull S hearly
  have hlate' (z : Fin 3 → ℝ) (hz : z ∈ Circle) :
      (S'.map (S'.param (z, 1)) : E × E × ℝ) = inclusion N (γ₀ z) := by
    rw [S'.late_exact z hz]
    exact hlate z hz
  obtain ⟨k, hk, hkN, hkLate, hkProper, hkBuffer, hkValues⟩ :=
    exists_actual_embedded_annulus_of_empty_double_locus N hN
      S'.map S'.param S'.param_pl S'.image_side S'.proper hempty
      γ₀ hγ₀ hlate' V S'.boundary_buffer_range
  refine ⟨k, hk, hkN, hkLate, hkProper, hkBuffer, ?_⟩
  intro p hp
  have hpC : p ∈ Cylinder := ⟨hp.1, by rw [hp.2]; exact ⟨le_rfl, zero_le_one⟩⟩
  have hmember := hS'early hp
  change (S'.map (S'.param p) : E × E × ℝ) ∈
    inclusion N '' ((boundaryComplex 3 N).space ∩ R) at hmember
  obtain ⟨x, hx, hxeq⟩ := hmember
  have hsame : x = k p := (inclusion_isPLHomeomorphOn N).bijOn.injOn
    (boundaryComplex_space_subset 3 N hx.1) (hkN hpC)
    (hxeq.trans (hkValues p hpC).symm)
  rw [← hsame]
  exact hx

end RauzyN4.AnnularElimination
