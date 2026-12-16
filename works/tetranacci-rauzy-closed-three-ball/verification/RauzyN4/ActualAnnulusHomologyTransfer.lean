import RauzyN4.ActualAnnulusDetectorTransfer
import RauzyN4.AnnularHomologicalGraphCycle
import RauzyN4.SurfaceDetectedNonseparation

/-!
The new middle annulus retains the actual rational homology detector
in the original late surface.  Everything is transported inside the
same literal trace annulus.  A loop is explicitly pulled back through
the new level homotopy equivalence; the moving basepoint track cancels
in the one-chain quotient.  No new detected circle is assumed.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnulusHomologyTransfer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

open AnnularHomologicalGraphCycle ActualAnnulusDetectorTransfer

private theorem pathClass_map_homotopy_after
    {k A B X : Type} [Field k]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    {F G : C(A, B)} (H : F.Homotopy G) (f : C(B, X))
    {a : A} (p : Path a a) :
    pathClass (k := k) ((p.map F.continuous).map f.continuous) =
      pathClass (k := k) ((p.map G.continuous).map f.continuous) := by
  have h := pathClass_homotopic (k := k)
    ((Path.Homotopic.map_trans_evalAt H p).map f)
  rw [Path.map_trans, Path.map_trans, pathClass_trans, pathClass_trans] at h
  apply add_right_cancel
  exact h.trans (add_comm _ _)

/-- The loop is the actual image of the old loop under the chosen
homotopy inverse.  This preserves nonzero homology in any target. -/
theorem exists_detected_loop_of_homotopyEquiv
    {k A B X : Type} [Field k]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (e : A ≃ₕ B) (f : C(B, X)) {b : B} (q : Path b b)
    (hq : fieldLoopHomologyClass (k := k) (q.map f.continuous) ≠ 0) :
    ∃ (a : A) (r : Path a a),
      fieldLoopHomologyClass (k := k) (r.map (f.comp e.toFun).continuous) ≠ 0 := by
  refine ⟨e.invFun b, q.map e.invFun.continuous, ?_⟩
  intro hzero
  obtain ⟨H⟩ := e.right_inv
  have h := pathClass_map_homotopy_after (k := k) H f q
  have hleft : ((q.map (e.toFun.comp e.invFun).continuous).map f.continuous) =
      (q.map e.invFun.continuous).map (f.comp e.toFun).continuous := by
    apply Path.ext
    rfl
  have hright : ((q.map (ContinuousMap.id B).continuous).map f.continuous) =
      q.map f.continuous := by
    apply Path.ext
    rfl
  rw [hleft, hright] at h
  exact hq ((pathClass_eq_zero_iff _).mp
    (h.symm.trans ((pathClass_eq_zero_iff _).mpr hzero)))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev I : Set ℝ := Icc (0 : ℝ) 1
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ I

private theorem circle_sphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

private theorem original_late_in_trace
    (S : RelativeAnnulusSeam.Coordinates C) :
    f '' (Circle ×ˢ {(1 : ℝ)}) ⊆ S.trace1.space := by
  rw [← S.core1_eq]
  apply (image_mono ?_).trans S.trace1_product.image_eq.subset
  rintro ⟨z, t⟩ ⟨hz, ht⟩
  have he : t = S.core1Level := ht
  refine ⟨hz, ?_⟩
  rw [he]
  exact ⟨S.core1Level_mem.1.le, S.core1Level_mem.2.le⟩

/-- The original late parameter takes values in the same actual
late trace used by the new product. -/
def originalLateTraceMap
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    (S : RelativeAnnulusSeam.Coordinates C) : C(Circle, S.trace1.space) where
  toFun z := ⟨f ((z : Fin 3 → ℝ), 1),
    original_late_in_trace S ⟨((z : Fin 3 → ℝ), 1), ⟨z.property, rfl⟩, rfl⟩⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_subtype_val.comp
      (levelMap hf (⟨1, by norm_num⟩ : unitInterval)).continuous

/-- The literal upper rim of the internally produced middle annulus. -/
def lateCircle (P : ActualCenteredAnnulusProduct.Data S) : Set E :=
  P.parameter '' (Circle ×ˢ {(1 : ℝ)})

theorem lateCircle_parameter (P : ActualCenteredAnnulusProduct.Data S) :
    IsPLHomeomorphOn (fun z => P.parameter (z, 1)) Circle (lateCircle P) :=
  (circle_sphere.isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ)).trans
    (P.parameter_product.restrict
      (circle_sphere.isPolyhedron.prod (isHPolytope_singleton (1 : ℝ)).isPolyhedron)
      (by
        rintro ⟨z, t⟩ ⟨hz, ht⟩
        have he : t = 1 := ht
        exact ⟨hz, he.symm ▸ ⟨zero_le_one, le_rfl⟩⟩))

theorem lateCircle_isPLSphere (P : ActualCenteredAnnulusProduct.Data S) :
    IsPLSphere 1 (lateCircle P) :=
  circle_sphere.of_isPLHomeomorphOn (lateCircle_parameter P)

theorem lateCircle_subset_trace (P : ActualCenteredAnnulusProduct.Data S) :
    lateCircle P ⊆ S.trace1.space := by
  rintro x ⟨⟨z, t⟩, ⟨hz, ht⟩, rfl⟩
  have he : t = 1 := ht
  subst t
  have hx := P.late_product.bijOn.mapsTo
    (show (z, (1 / 2 : ℝ)) ∈ Cylinder from ⟨hz, by norm_num⟩)
  change P.map (P.parameter (z, 1), 1 / 2) ∈ S.trace1.space at hx
  rwa [P.middle _ (P.parameter_product.bijOn.mapsTo ⟨hz, by norm_num⟩)] at hx

def lateCircleMap (P : ActualCenteredAnnulusProduct.Data S) : C(Circle, lateCircle P) :=
  ⟨(lateCircle_parameter P).homeomorph, (lateCircle_parameter P).homeomorph.continuous⟩

def newLateTraceMap (P : ActualCenteredAnnulusProduct.Data S) : C(Circle, S.trace1.space) :=
  (ContinuousMap.inclusion (lateCircle_subset_trace P)).comp (lateCircleMap P)

theorem newLateTraceMap_eq_level (P : ActualCenteredAnnulusProduct.Data S) :
    newLateTraceMap P = levelMap P.late_product ⟨1 / 2, by norm_num⟩ := by
  apply ContinuousMap.ext
  intro z
  apply Subtype.ext
  change P.parameter ((z : Fin 3 → ℝ), 1) =
    P.map (P.parameter ((z : Fin 3 → ℝ), 1), 1 / 2)
  exact (P.middle _ (P.parameter_product.bijOn.mapsTo ⟨z.property, by norm_num⟩)).symm

/-- A nonzero original late loop in any target produces an actual
loop on the new literal rim with nonzero homology in that same target. -/
theorem exists_new_late_homology_detector
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {S : RelativeAnnulusSeam.Coordinates C} (P : ActualCenteredAnnulusProduct.Data S)
    {X : Type} [TopologicalSpace X] (F : C(S.trace1.space, X))
    {z : Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ)
      (q.map (F.comp (originalLateTraceMap C hf S)).continuous) ≠ 0) :
    ∃ (y : lateCircle P) (r : Path y y),
      fieldLoopHomologyClass (k := ℚ)
        (r.map (F.comp (ContinuousMap.inclusion (lateCircle_subset_trace P))).continuous) ≠ 0 := by
  let e := AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv
    (annulusHomeomorph P.late_product) ⟨1 / 2, by norm_num⟩
  have he : e.toFun = newLateTraceMap P :=
    (AnnularPrismFiberHomotopy.markedLevelHomotopyEquiv_toFun
      (annulusHomeomorph P.late_product) ⟨1 / 2, by norm_num⟩).trans
      (newLateTraceMap_eq_level P).symm
  have hq' : fieldLoopHomologyClass (k := ℚ)
      ((q.map (originalLateTraceMap C hf S).continuous).map F.continuous) ≠ 0 := by
    have hp : (q.map (originalLateTraceMap C hf S).continuous).map F.continuous =
        q.map (F.comp (originalLateTraceMap C hf S)).continuous := by
      apply Path.ext
      rfl
    rwa [hp]
  obtain ⟨a, r, hr⟩ := exists_detected_loop_of_homotopyEquiv e F
    (q.map (originalLateTraceMap C hf S).continuous) hq'
  have hrNew := Eq.mp (congrArg (fun m : C(Circle, S.trace1.space) =>
    fieldLoopHomologyClass (k := ℚ) (r.map (F.comp m).continuous) ≠ 0) he) hr
  refine ⟨lateCircleMap P a, r.map (lateCircleMap P).continuous, ?_⟩
  have hp : (r.map (lateCircleMap P).continuous).map
      (F.comp (ContinuousMap.inclusion (lateCircle_subset_trace P))).continuous =
        r.map (F.comp (newLateTraceMap P)).continuous := by
    apply Path.ext
    rfl
  rw [hp]
  exact hrNew

/-- The global hierarchy can use the new literal late rim.  When
the old late surface has at most one boundary component, the original
detector internally proves that its actual complement is connected. -/
theorem new_late_complement_isPreconnected
    (C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U)
    (hf : IsPLHomeomorphOn f Cylinder (f '' Cylinder))
    {S : RelativeAnnulusSeam.Coordinates C} (P : ActualCenteredAnnulusProduct.Data S)
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsCombinatorialManifoldWithBoundary 2 B) (hBo : IsOrientable 2 B)
    (hBc : IsPreconnected B.space) (hBbc : IsPreconnected (boundaryComplex 2 B).space)
    (hTB : S.trace1.space ⊆ B.space)
    (haway : Disjoint S.trace1.space (boundaryComplex 2 B).space)
    {X : Type} [TopologicalSpace X] (F : C(B.space, X))
    {z : Circle} (q : Path z z)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map
      ((F.comp (ContinuousMap.inclusion hTB)).comp
        (originalLateTraceMap C hf S)).continuous) ≠ 0) :
    IsPreconnected (B.space \ lateCircle P) := by
  obtain ⟨y, r, hr⟩ := exists_new_late_homology_detector C hf P
    (F.comp (ContinuousMap.inclusion hTB)) q hq
  let hJB : lateCircle P ⊆ B.space := (lateCircle_subset_trace P).trans hTB
  have he : (F.comp (ContinuousMap.inclusion hTB)).comp
      (ContinuousMap.inclusion (lateCircle_subset_trace P)) =
        F.comp (⟨Set.inclusion hJB, continuous_inclusion hJB⟩ : C(lateCircle P, B.space)) := by
    apply ContinuousMap.ext
    intro x
    rfl
  rw [he] at hr
  exact SurfaceDetectedNonseparation.isPreconnected_complement_of_detected_circle
    B hB hBo hBc hBbc (lateCircle_isPLSphere P) hJB
    (haway.mono_left (lateCircle_subset_trace P)) F r hr

end RauzyN4.ActualAnnulusHomologyTransfer
