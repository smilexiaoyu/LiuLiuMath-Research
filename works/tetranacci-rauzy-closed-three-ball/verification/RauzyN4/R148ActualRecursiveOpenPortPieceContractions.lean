import RauzyN4.R148ActualRecursiveOpenDiskPorts
import RauzyN4.R148ActualRecursiveOpenPortLocalPaths
import RauzyN4.PathDiskExtension
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
UNVERIFIED_BY_NATIVE_WORKER

Each literal iterated closed port piece, restricted to the actual open port,
has a genuine radial contraction in that SAME restriction.  The disk
coordinates are the boundary-fixed original root model, the whole actual
root-piece map, and the entire g iterate.  The complete open model disk is
in the cut by the actual geometric theorem in OpenDiskPorts.  Positive
times of the radial contraction lie in that disk; time zero retains the
original point, including every retained perimeter point.

Contractibility, simple connectedness, and actual continuous singular disk
fillings with literal whole circle trace are consequences for each cut.
No full-G simple connectedness, finite component count, open-side 1LC,
collar, tameness, or three-ball conclusion is asserted.
-/

noncomputable section
open Set Topology
namespace RauzyN4.R148ActualRecursiveOpenPortPieceContractions

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

open R148ActualRecursivePortAffine
open R148ActualRecursiveOpenPortGeometry
open R148ActualRecursivePortRootIdentifications

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G
abbrev ModelPlane := R148RootBoundaryPunctureHomology.Plane2
abbrev ModelDisk : Set ModelPlane := R148RootBoundaryPunctureHomology.unitDisk

def modelOpenDisk : Set ↥ModelDisk :=
  {u | (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1}

def modelCentre : ↥ModelDisk := ⟨0, by simp [ModelDisk,
  R148RootBoundaryPunctureHomology.unitDisk]⟩

/- The norm estimate is on every point of the WHOLE closed model disk. -/
theorem radial_model_norm_le (t : unitInterval) (u : ↥ModelDisk) :
    ‖(1 - (t : ℝ)) • (u : ModelPlane)‖ ≤ 1 - (t : ℝ) := by
  have hu : ‖(u : ModelPlane)‖ ≤ 1 := by
    simpa only [ModelDisk, R148RootBoundaryPunctureHomology.unitDisk,
      Metric.mem_closedBall, dist_zero_right] using u.property
  have ht : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.property.2
  calc
    ‖(1 - (t : ℝ)) • (u : ModelPlane)‖ =
        (1 - (t : ℝ)) * ‖(u : ModelPlane)‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht]
    _ ≤ (1 - (t : ℝ)) * 1 := mul_le_mul_of_nonneg_left hu ht
    _ = 1 - (t : ℝ) := mul_one _

def radialModelPoint (t : unitInterval) (u : ↥ModelDisk) : ↥ModelDisk :=
  ⟨(1 - (t : ℝ)) • (u : ModelPlane), by
    change (1 - (t : ℝ)) • (u : ModelPlane) ∈ Metric.closedBall (0 : ModelPlane) 1
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (radial_model_norm_le t u).trans (sub_le_self _ t.property.1)⟩

@[simp] theorem radialModelPoint_zero (u : ↥ModelDisk) : radialModelPoint 0 u = u := by
  apply Subtype.ext
  simp [radialModelPoint]

@[simp] theorem radialModelPoint_one (u : ↥ModelDisk) :
    radialModelPoint 1 u = modelCentre := by
  apply Subtype.ext
  simp [radialModelPoint, modelCentre]

theorem radialModelPoint_positive (t : unitInterval) (ht : 0 < (t : ℝ))
    (u : ↥ModelDisk) : radialModelPoint t u ∈ modelOpenDisk := by
  change (1 - (t : ℝ)) • (u : ModelPlane) ∈ Metric.ball (0 : ModelPlane) 1
  rw [Metric.mem_ball, dist_zero_right]
  exact (radial_model_norm_le t u).trans_lt (sub_lt_self _ ht)

/- A subset of the closed disk containing the ENTIRE open disk is radially
   invariant.  It need not contain all, or any prescribed portion, of the
   perimeter.  The actual application below constructs this premise. -/
def radialDomainCentre (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S) : ↥S :=
  ⟨modelCentre, hopen (by simp [modelOpenDisk, modelCentre])⟩

theorem radialModelPoint_mem_domain (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S)
    (t : unitInterval) (u : ↥S) : radialModelPoint t (u : ↥ModelDisk) ∈ S := by
  by_cases ht : (t : ℝ) = 0
  · have ht0 : t = 0 := Subtype.ext ht
    subst t
    simpa only [radialModelPoint_zero] using u.property
  · exact hopen (radialModelPoint_positive t
      (lt_of_le_of_ne t.property.1 (Ne.symm ht)) (u : ↥ModelDisk))

def radialDomainHomotopy (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S) :
    (ContinuousMap.id ↥S).Homotopy
      (ContinuousMap.const ↥S (radialDomainCentre S hopen)) where
  toFun tx :=
    ⟨radialModelPoint tx.1 (tx.2 : ↥ModelDisk),
      radialModelPoint_mem_domain S hopen tx.1 tx.2⟩
  continuous_toFun :=
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))).subtype_mk
        _).subtype_mk _
  map_zero_left u := Subtype.ext (radialModelPoint_zero (u : ↥ModelDisk))
  map_one_left u := Subtype.ext (radialModelPoint_one (u : ↥ModelDisk))

theorem radialDomainHomotopy_value (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S)
    (t : unitInterval) (u : ↥S) :
    ((radialDomainHomotopy S hopen (t, u) : ↥ModelDisk) : ModelPlane) =
      (1 - (t : ℝ)) • ((u : ↥ModelDisk) : ModelPlane) := rfl

theorem radialDomainHomotopy_fixed (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S)
    (t : unitInterval) :
    radialDomainHomotopy S hopen (t, radialDomainCentre S hopen) =
      radialDomainCentre S hopen := by
  apply Subtype.ext
  apply Subtype.ext
  change (1 - (t : ℝ)) • (0 : ModelPlane) = 0
  simp

theorem radialDomain_contractible (S : Set ↥ModelDisk) (hopen : modelOpenDisk ⊆ S) :
    ContractibleSpace ↥S :=
  (contractible_iff_id_nullhomotopic ↥S).mpr
    ⟨radialDomainCentre S hopen, ⟨radialDomainHomotopy S hopen⟩⟩

def wholePieceCarrier (j : ℕ) (i : Fin 4) : Set stablePlane :=
  (g^[j]) '' portPiece i

def actualCut (j : ℕ) (i : Fin 4) : Set stablePlane := wholePieceCarrier j i ∩ PortG

/- CC's boundary-fixed coordinates, not the unrelated bare root disk
   choice, make the model open disk exactly the intrinsic open root. -/
def wholeDiskPieceHomeomorph (j : ℕ) (i : Fin 4) : ↥ModelDisk ≃ₜ ↥(wholePieceCarrier j i) :=
  (R148RootBoundaryPunctureHomology.boundaryFixedModel (pieceRoot i)).homeomorph.symm.trans
    ((wholeRootPieceHomeomorph i).trans
      (((g ^ j).image (portPiece i)).trans
        (Homeomorph.setCongr (by
          simp only [R148ActualRecursiveOpenPortLocalPaths.g_pow_coe, wholePieceCarrier]))))

theorem wholeDiskPieceHomeomorph_value (j : ℕ) (i : Fin 4) (u : ↥ModelDisk) :
    (wholeDiskPieceHomeomorph j i u : stablePlane) =
      R148ActualRecursiveOpenDiskPorts.iteratedDiskPieceMap j i u := by
  change (g ^ j) (wholeRootPieceHomeomorph i
    ((R148RootBoundaryPunctureHomology.boundaryFixedModel (pieceRoot i)).homeomorph.symm u)
      : stablePlane) = (g^[j]) _
  exact R148ActualRecursiveOpenPortLocalPaths.g_pow_apply j _

def cutDiskDomain (j : ℕ) (i : Fin 4) : Set ↥ModelDisk :=
  {u | (wholeDiskPieceHomeomorph j i u : stablePlane) ∈ PortG}

/-- The full open-disk inclusion is the actual geometric DM theorem, with
every iterate and every point quantified.  No certificate is supplied. -/
theorem modelOpenDisk_subset_cutDiskDomain (j : ℕ) (i : Fin 4) :
    modelOpenDisk ⊆ cutDiskDomain j i := by
  intro u hu
  change (wholeDiskPieceHomeomorph j i u : stablePlane) ∈ PortG
  rw [wholeDiskPieceHomeomorph_value]
  exact R148ActualRecursiveOpenDiskPorts.mapped_whole_openDisk_subset_open_port j i
    ⟨u, hu, rfl⟩

/- The cut coordinate homeomorphism is value-preserving and onto the
   ENTIRE literal intersection, including all retained rim points. -/
def actualCutDiskHomeomorph (j : ℕ) (i : Fin 4) :
    ↥(cutDiskDomain j i) ≃ₜ ↥(actualCut j i) := by
  let E := wholeDiskPieceHomeomorph j i
  exact
    { toFun := fun u => ⟨(E (u : ↥ModelDisk) : stablePlane),
        ⟨(E (u : ↥ModelDisk)).property, u.property⟩⟩
      invFun := fun x => ⟨E.symm ⟨(x : stablePlane), x.property.1⟩, by
        change (E (E.symm ⟨(x : stablePlane), x.property.1⟩) : stablePlane) ∈ PortG
        simpa only [Homeomorph.apply_symm_apply] using x.property.2⟩
      left_inv := fun u => by
        apply Subtype.ext
        exact E.symm_apply_apply (u : ↥ModelDisk)
      right_inv := fun x => by
        apply Subtype.ext
        exact congrArg (fun y : ↥(wholePieceCarrier j i) => (y : stablePlane))
          (E.apply_symm_apply ⟨(x : stablePlane), x.property.1⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp (E.continuous.comp continuous_subtype_val)).subtype_mk _
      continuous_invFun :=
        (E.symm.continuous.comp
          (continuous_subtype_val.subtype_mk (fun x => x.property.1))).subtype_mk
            (fun x => by
              change (E (E.symm ⟨(x : stablePlane), x.property.1⟩) : stablePlane) ∈ PortG
              simpa only [Homeomorph.apply_symm_apply] using x.property.2) }

theorem actualCutDiskHomeomorph_value (j : ℕ) (i : Fin 4)
    (u : ↥(cutDiskDomain j i)) :
    (actualCutDiskHomeomorph j i u : stablePlane) =
      R148ActualRecursiveOpenDiskPorts.iteratedDiskPieceMap j i (u : ↥ModelDisk) :=
  wholeDiskPieceHomeomorph_value j i (u : ↥ModelDisk)

def actualCutCentre (j : ℕ) (i : Fin 4) : ↥(actualCut j i) :=
  actualCutDiskHomeomorph j i
    (radialDomainCentre (cutDiskDomain j i) (modelOpenDisk_subset_cutDiskDomain j i))

theorem actualCutCentre_value (j : ℕ) (i : Fin 4) :
    (actualCutCentre j i : stablePlane) =
      R148ActualRecursiveOpenDiskPorts.iteratedDiskPieceMap j i modelCentre :=
  actualCutDiskHomeomorph_value j i _

/-- A genuine whole-domain radial contraction in this SAME actual cut. -/
def actualCutContraction (j : ℕ) (i : Fin 4) :
    (ContinuousMap.id ↥(actualCut j i)).Homotopy
      (ContinuousMap.const ↥(actualCut j i) (actualCutCentre j i)) := by
  let E := actualCutDiskHomeomorph j i
  let H := radialDomainHomotopy (cutDiskDomain j i) (modelOpenDisk_subset_cutDiskDomain j i)
  refine
    { toFun := fun tx => E (H (tx.1, E.symm tx.2))
      continuous_toFun := E.continuous.comp
        (H.continuous.comp (continuous_fst.prodMk (E.symm.continuous.comp continuous_snd)))
      map_zero_left := ?_
      map_one_left := ?_ }
  · intro x
    exact (congrArg E (H.map_zero_left (E.symm x))).trans (E.apply_symm_apply x)
  · intro x
    exact congrArg E (H.map_one_left (E.symm x))

theorem actualCutContraction_zero (j : ℕ) (i : Fin 4) (x : ↥(actualCut j i)) :
    actualCutContraction j i (0, x) = x :=
  (actualCutContraction j i).map_zero_left x

theorem actualCutContraction_one (j : ℕ) (i : Fin 4) (x : ↥(actualCut j i)) :
    actualCutContraction j i (1, x) = actualCutCentre j i :=
  (actualCutContraction j i).map_one_left x

theorem actualCutContraction_fixed (j : ℕ) (i : Fin 4) (t : unitInterval) :
    actualCutContraction j i (t, actualCutCentre j i) = actualCutCentre j i := by
  let E := actualCutDiskHomeomorph j i
  let H := radialDomainHomotopy (cutDiskDomain j i) (modelOpenDisk_subset_cutDiskDomain j i)
  let c := radialDomainCentre (cutDiskDomain j i) (modelOpenDisk_subset_cutDiskDomain j i)
  change E (H (t, E.symm (E c))) = E c
  rw [Homeomorph.symm_apply_apply]
  exact congrArg E (radialDomainHomotopy_fixed _ _ t)

/-- At every positive time, even a retained rim point has moved into the
WHOLE open-disk image.  The full same-cut membership also follows by type. -/
theorem actualCutContraction_positive_openDisk (j : ℕ) (i : Fin 4)
    (t : unitInterval) (ht : 0 < (t : ℝ)) (x : ↥(actualCut j i)) :
    (actualCutContraction j i (t, x) : stablePlane) ∈
      R148ActualRecursiveOpenDiskPorts.iteratedDiskPieceMap j i '' modelOpenDisk := by
  let u : ↥(cutDiskDomain j i) := (actualCutDiskHomeomorph j i).symm x
  refine ⟨radialModelPoint t (u : ↥ModelDisk), radialModelPoint_positive t ht _, ?_⟩
  change R148ActualRecursiveOpenDiskPorts.iteratedDiskPieceMap j i
      (radialModelPoint t (u : ↥ModelDisk)) =
    (wholeDiskPieceHomeomorph j i (radialModelPoint t (u : ↥ModelDisk)) : stablePlane)
  exact (wholeDiskPieceHomeomorph_value j i _).symm

theorem actual_iterated_cut_contractible (j : ℕ) (i : Fin 4) :
    ContractibleSpace ↥(actualCut j i) :=
  (contractible_iff_id_nullhomotopic ↥(actualCut j i)).mpr
    ⟨actualCutCentre j i, ⟨actualCutContraction j i⟩⟩

theorem actual_iterated_cut_simplyConnected (j : ℕ) (i : Fin 4) :
    SimplyConnectedSpace ↥(actualCut j i) := by
  letI : ContractibleSpace ↥(actualCut j i) := actual_iterated_cut_contractible j i
  infer_instance

/-- The type is the original displayed intersection, not merely an
isomorphic or chosen subset.  All j and all four actual i are covered. -/
theorem actual_all_iterated_open_pieces_contractible (j : ℕ) (i : Fin 4) :
    ContractibleSpace ↥(((g^[j]) '' portPiece i) ∩ PortG) :=
  actual_iterated_cut_contractible j i

theorem actual_all_iterated_open_pieces_simplyConnected (j : ℕ) (i : Fin 4) :
    SimplyConnectedSpace ↥(((g^[j]) '' portPiece i) ∩ PortG) :=
  actual_iterated_cut_simplyConnected j i

/-- Actual singular disk filling in the SAME literal cut.  The entire
supplied original circle map is the restriction, including all parameters. -/
theorem actual_iterated_cut_circle_filling (j : ℕ) (i : Fin 4)
    (f : C(PathDisk.Sphere, stablePlane)) (hf : ∀ z, f z ∈ actualCut j i) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      ∀ z, F z ∈ actualCut j i := by
  let fc : C(PathDisk.Sphere, ↥(actualCut j i)) :=
    ⟨fun z => ⟨f z, hf z⟩, f.continuous.subtype_mk _⟩
  let H := actualCutContraction j i
  let J : fc.Homotopy (ContinuousMap.const PathDisk.Sphere (actualCutCentre j i)) :=
    { toFun := fun tx => H (tx.1, fc tx.2)
      continuous_toFun :=
        H.continuous.comp (continuous_fst.prodMk (fc.continuous.comp continuous_snd))
      map_zero_left := fun z => H.map_zero_left (fc z)
      map_one_left := fun z => H.map_one_left (fc z) }
  have hnull : fc.Nullhomotopic := ⟨actualCutCentre j i, ⟨J⟩⟩
  obtain ⟨U, hU⟩ :=
    DifferentialGeometry.Topology.exists_continuous_closedBall_of_nullhomotopic (E := ℂ) hnull
  let F : C(PathDisk.Disk, stablePlane) :=
    ⟨fun z => (U z : stablePlane), continuous_subtype_val.comp U.continuous⟩
  refine ⟨F, ?_, fun z => (U z).property⟩
  apply ContinuousMap.ext
  intro z
  change (U (ContinuousMap.inclusion Metric.sphere_subset_closedBall z) : stablePlane) = f z
  exact congrArg (fun q : C(PathDisk.Sphere, ↥(actualCut j i)) => (q z : stablePlane)) hU

theorem actual_iterated_cut_circle_filling_range (j : ℕ) (i : Fin 4)
    (f : C(PathDisk.Sphere, stablePlane)) (hf : range f ⊆ actualCut j i) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ actualCut j i := by
  obtain ⟨F, htrace, hF⟩ := actual_iterated_cut_circle_filling j i f
    (fun z => hf ⟨z, rfl⟩)
  refine ⟨F, htrace, ?_⟩
  rintro y ⟨z, rfl⟩
  exact hF z

end RauzyN4.R148ActualRecursiveOpenPortPieceContractions
