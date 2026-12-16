import RauzyN4.R148ActualSecondMacroPairNDR
import RauzyN4.R148ActualSecondMacroCellCoreZero
import RauzyN4.R148ActualSecondMacroWholePredecessorContacts
import RauzyN4.R148ActualClosedSidesSimplyConnected
import RauzyN4.R148ClosedNDRFundamentalGroupPushout
import RauzyN4.OriginalRootStrongContraction
import RauzyN4.ControlledCircleFilling
import Mathlib.Tactic

/-!
Actual whole-support bridge for the two complete second-macro new cells.

This source is downstream of the verified actual pair NDR.  It restricts
that concrete NDR to the literal subtype of the
two-cell union, applies the genuine CX closed-cover fundamental-group
pushout, and transports the result through the literal stable/Euclidean
homeomorphism.  The later-core factorization and the disk statements keep
their values in the complete whole support.

No NDR or simple-connectivity premise is introduced by this file.  The
target cores are the actual global interior stopping cores; the disk is
not claimed to remain in the cut `interior P0` or a prescribed local ball.
-/

noncomputable section
open Set Topology
open scoped ContinuousMap unitInterval
open CategoryTheory CategoryTheory.Limits

namespace RauzyN4.R148ActualSecondMacroSupportCoreZero

open OriginalStopping
open R148ActualEuclideanBoundarySphere
open R148ActualSphereCompactification
open R148ActualSecondMacroLiteralCells
open R148ActualSecondMacroWholePredecessorContacts
open R148ActualSecondMacroCompleteContactAtlas
open R148ActualSecondMacroCellCoreZero
open R148ActualClosedSidesSimplyConnected
open R148ActualCofinalStoppingCores
open R148ActualCofinalCoreFundamentalGroups
open R148EUActualSecondPairAmbientRetracts
open R148ActualSecondMacroPairNDR
open R148ClosedNDRMayerVietoris
open R148ClosedNDRFundamentalGroupPushout
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.OriginalExtensor

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

abbrev Space3 := R148ActualEuclideanBoundarySphere.Space3

/-- The literal Euclidean carrier of the two complete new cells. -/
def pairEuclideanSupport : Set Space3 :=
  pairEuclideanCell 0 ∪ pairEuclideanCell 1

theorem pairEuclideanSupport_eq_image :
    pairEuclideanSupport = planeEuclideanHomeomorph '' secondNewSupport := by
  rw [second_new_support_eq_two_whole_cells]
  ext x
  constructor
  · intro hx
    rcases hx with hx | hx
    · rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, Set.mem_iUnion.mpr ⟨0, hy⟩, rfl⟩
    · rcases hx with ⟨y, hy, rfl⟩
      exact ⟨y, Set.mem_iUnion.mpr ⟨1, hy⟩, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion.mp hy with ⟨i, hi⟩
    fin_cases i
    · exact Or.inl ⟨y, hi, rfl⟩
    · exact Or.inr ⟨y, hi, rfl⟩

/-- The requested literal Euclidean/stable support homeomorphism. -/
def pairEuclideanSupportHomeomorph :
    ↥secondNewSupport ≃ₜ ↥pairEuclideanSupport :=
  (planeEuclideanHomeomorph.image secondNewSupport).trans
    (Homeomorph.setCongr pairEuclideanSupport_eq_image.symm)

@[simp] theorem pairEuclideanSupportHomeomorph_value
    (x : secondNewSupport) :
    (pairEuclideanSupportHomeomorph x : Space3) =
      planeEuclideanHomeomorph (x : stablePlane) := rfl

theorem pairEuclideanCell_simplyConnectedSpace (i : Fin 2) :
    SimplyConnectedSpace ↥(pairEuclideanCell i) := by
  letI : SimplyConnectedSpace ↥(planeCell (secondNewCell i)) :=
    originalStoppingCell_simplyConnectedSpace (secondNewCell i)
  exact (pairEuclideanCellHomeomorph i).symm.toHomotopyEquiv.simplyConnectedSpace

theorem pairEuclideanSeam_simplyConnectedSpace :
    SimplyConnectedSpace ↥pairEuclideanSeam := by
  letI : ContractibleSpace (rootContact 2) := original_roots_contractible 2
  exact pairEuclideanSeamHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- Pull the actual NDR back to the subtype of the actual union. -/
def supportLeft : Set (↥pairEuclideanSupport) :=
  {x | (x : Space3) ∈ pairEuclideanCell 0}

def supportRight : Set (↥pairEuclideanSupport) :=
  {x | (x : Space3) ∈ pairEuclideanCell 1}

def supportSeam : Set (↥pairEuclideanSupport) := supportLeft ∩ supportRight

theorem supportLeft_isClosed : IsClosed supportLeft := by
  change IsClosed (Subtype.val ⁻¹' pairEuclideanCell 0)
  exact (pairEuclideanCell_isClosed 0).preimage continuous_subtype_val

theorem supportRight_isClosed : IsClosed supportRight := by
  change IsClosed (Subtype.val ⁻¹' pairEuclideanCell 1)
  exact (pairEuclideanCell_isClosed 1).preimage continuous_subtype_val

theorem support_cover : supportLeft ∪ supportRight = (Set.univ : Set (↥pairEuclideanSupport)) := by
  apply Set.eq_univ_iff_forall.mpr
  intro x
  rcases x.property with hx | hx
  · exact Or.inl hx
  · exact Or.inr hx

def supportLeftToCell :
    C(↥supportLeft, ↥(pairEuclideanCell 0)) where
  toFun x := ⟨x.val.val, x.property⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun x => x.property)

def supportRightToCell :
    C(↥supportRight, ↥(pairEuclideanCell 1)) where
  toFun x := ⟨x.val.val, x.property⟩
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun x => x.property)

def supportLeftHomeomorph :
    ↥supportLeft ≃ₜ ↥(pairEuclideanCell 0) where
  toFun := supportLeftToCell
  invFun x := ⟨⟨x.val, Or.inl x.property⟩, x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := supportLeftToCell.continuous
  continuous_invFun := by
    have hc : Continuous (fun x : ↥(pairEuclideanCell 0) => x.val) :=
      continuous_subtype_val
    have hU : Continuous (fun x : ↥(pairEuclideanCell 0) =>
        (⟨x.val, Or.inl x.property⟩ : ↥pairEuclideanSupport)) :=
      hc.subtype_mk _
    exact hU.subtype_mk (fun x => x.property)

def supportRightHomeomorph :
    ↥supportRight ≃ₜ ↥(pairEuclideanCell 1) where
  toFun := supportRightToCell
  invFun x := ⟨⟨x.val, Or.inr x.property⟩, x.property⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := supportRightToCell.continuous
  continuous_invFun := by
    have hc : Continuous (fun x : ↥(pairEuclideanCell 1) => x.val) :=
      continuous_subtype_val
    have hU : Continuous (fun x : ↥(pairEuclideanCell 1) =>
        (⟨x.val, Or.inr x.property⟩ : ↥pairEuclideanSupport)) :=
      hc.subtype_mk _
    exact hU.subtype_mk (fun x => x.property)

def supportSeamHomeomorph :
    ↥supportSeam ≃ₜ ↥pairEuclideanSeam where
  toFun x := ⟨x.val.val, ⟨x.property.1, x.property.2⟩⟩
  invFun x := ⟨⟨x.val, Or.inl x.property.1⟩, ⟨x.property.1, x.property.2⟩⟩
  left_inv x := by rfl
  right_inv x := by rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk
    (fun x => ⟨x.property.1,x.property.2⟩)
  continuous_invFun := by
    have hc : Continuous (fun x : ↥pairEuclideanSeam => x.val) :=
      continuous_subtype_val
    have hU : Continuous (fun x : ↥pairEuclideanSeam =>
        (⟨x.val, Or.inl x.property.1⟩ : ↥pairEuclideanSupport)) :=
      hc.subtype_mk _
    exact hU.subtype_mk (fun x => ⟨x.property.1, x.property.2⟩)

theorem supportLeft_simplyConnectedSpace :
    SimplyConnectedSpace ↥supportLeft := by
  letI : SimplyConnectedSpace ↥(pairEuclideanCell 0) :=
    pairEuclideanCell_simplyConnectedSpace 0
  exact supportLeftHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem supportRight_simplyConnectedSpace :
    SimplyConnectedSpace ↥supportRight := by
  letI : SimplyConnectedSpace ↥(pairEuclideanCell 1) :=
    pairEuclideanCell_simplyConnectedSpace 1
  exact supportRightHomeomorph.toHomotopyEquiv.simplyConnectedSpace

theorem supportSeam_simplyConnectedSpace :
    SimplyConnectedSpace ↥supportSeam := by
  letI : SimplyConnectedSpace ↥pairEuclideanSeam :=
    pairEuclideanSeam_simplyConnectedSpace
  exact supportSeamHomeomorph.toHomotopyEquiv.simplyConnectedSpace

def supportLift :
    C(I × ↥supportLeft, I × ↥(pairEuclideanCell 0)) where
  toFun z := (z.1, supportLeftToCell z.2)
  continuous_toFun := continuous_fst.prodMk
    (supportLeftToCell.continuous.comp continuous_snd)

def supportDeform :
    C(I × ↥supportLeft, ↥supportLeft) where
  toFun z :=
    ⟨⟨(actualSecondPairNDR.deform (supportLift z)).val,
      Or.inl (actualSecondPairNDR.deform (supportLift z)).property⟩,
      (actualSecondPairNDR.deform (supportLift z)).property⟩
  continuous_toFun :=
    ((continuous_subtype_val.comp
      (actualSecondPairNDR.deform.continuous.comp supportLift.continuous)).subtype_mk _).subtype_mk _

def supportRestrictedNDR :
    ClosedNDRData supportLeft supportRight where
  control := actualSecondPairNDR.control.comp supportLeftToCell
  deform := supportDeform
  control_zero_iff := by
    intro x
    change actualSecondPairNDR.control (supportLeftToCell x) = 0 ↔
      (x : Space3) ∈ pairEuclideanCell 1
    exact actualSecondPairNDR.control_zero_iff (supportLeftToCell x)
  deform_zero := by
    intro x
    apply Subtype.ext
    apply Subtype.ext
    change (actualSecondPairNDR.deform (0, supportLeftToCell x) : Space3) = (x : Space3)
    exact congrArg Subtype.val (actualSecondPairNDR.deform_zero (supportLeftToCell x))
  deform_fixed := by
    intro x hx t
    apply Subtype.ext
    apply Subtype.ext
    change (actualSecondPairNDR.deform (t, supportLeftToCell x) : Space3) = (x : Space3)
    exact congrArg Subtype.val
      (actualSecondPairNDR.deform_fixed (supportLeftToCell x) hx t)
  deform_one := by
    intro x hx
    change (actualSecondPairNDR.deform (1, supportLeftToCell x) : Space3) ∈
      pairEuclideanCell 1
    apply actualSecondPairNDR.deform_one
    change (actualSecondPairNDR.control (supportLeftToCell x) : ℝ) < 1 at hx
    exact hx

/-- A pushout of the two actual closed whole cells has no ambient loops.
The constant-one endomorphism is compared with the identity through the
actual CX pushout universal property; no side-to-ambient assumption is used.
-/
private theorem groupPushout_ambient_subsingleton
    {G₀ G₁ G₂ G₃ : GrpCat}
    {f : G₀ ⟶ G₁} {g : G₀ ⟶ G₂} {l : G₁ ⟶ G₃} {r : G₂ ⟶ G₃}
    (h : IsPushout f g l r)
    [Subsingleton G₁] [Subsingleton G₂] :
    Subsingleton G₃ := by
  let c : G₃ ⟶ G₃ := (1 : G₃ ⟶ G₃)
  have hl : l ≫ (𝟙 G₃) = l ≫ c := by
    apply GrpCat.ext
    intro a
    change l.hom a = 1
    rw [show a = 1 from Subsingleton.elim a 1]
    exact l.hom.map_one
  have hr : r ≫ (𝟙 G₃) = r ≫ c := by
    apply GrpCat.ext
    intro a
    change r.hom a = 1
    rw [show a = 1 from Subsingleton.elim a 1]
    exact r.hom.map_one
  have heq : (𝟙 G₃) = c := h.hom_ext hl hr
  refine ⟨fun a b => ?_⟩
  have ha := congrArg (fun k : G₃ ⟶ G₃ => k.hom a) heq
  have hb := congrArg (fun k : G₃ ⟶ G₃ => k.hom b) heq
  have ha' : a = 1 := by simpa [c] using ha
  have hb' : b = 1 := by simpa [c] using hb
  exact ha'.trans hb'.symm

theorem pairEuclideanSupport_simplyConnectedSpace :
    SimplyConnectedSpace ↥pairEuclideanSupport := by
  letI : SimplyConnectedSpace ↥supportLeft := supportLeft_simplyConnectedSpace
  letI : SimplyConnectedSpace ↥supportRight := supportRight_simplyConnectedSpace
  letI : SimplyConnectedSpace ↥(supportLeft ∩ supportRight) :=
    supportSeam_simplyConnectedSpace
  letI : PathConnectedSpace ↥supportLeft := inferInstance
  letI : PathConnectedSpace ↥supportRight := inferInstance
  letI : PathConnectedSpace ↥(supportLeft ∩ supportRight) := inferInstance
  obtain ⟨s, hs⟩ := pairEuclideanSeam_nonempty
  let x : ↥pairEuclideanSupport := ⟨s, Or.inl hs.1⟩
  have hx : x ∈ supportLeft ∩ supportRight := by
    exact ⟨hs.1, hs.2⟩
  have hpush := closed_ndr_fundamentalGroup_isPushout
    supportLeft supportRight supportRestrictedNDR
    supportLeft_isClosed supportRight_isClosed support_cover x hx
  letI : Subsingleton
      (FundamentalGroup ↥supportLeft
        (leftBasepoint supportLeft x hx.1)) :=
    (simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      ↥supportLeft (leftBasepoint supportLeft x hx.1)).mp
      supportLeft_simplyConnectedSpace
  letI : Subsingleton
      (FundamentalGroup ↥supportRight
        (rightBasepoint supportRight x hx.2)) :=
    (simplyConnectedSpace_iff_fundamentalGroup_subsingleton
      ↥supportRight (rightBasepoint supportRight x hx.2)).mp
      supportRight_simplyConnectedSpace
  have hPC0 : IsPathConnected (pairEuclideanCell 0) := by
    letI : SimplyConnectedSpace ↥(pairEuclideanCell 0) :=
      pairEuclideanCell_simplyConnectedSpace 0
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hPC1 : IsPathConnected (pairEuclideanCell 1) := by
    letI : SimplyConnectedSpace ↥(pairEuclideanCell 1) :=
      pairEuclideanCell_simplyConnectedSpace 1
    exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  letI : PathConnectedSpace ↥pairEuclideanSupport :=
    isPathConnected_iff_pathConnectedSpace.mp
      (hPC0.union hPC1 pairEuclideanSeam_nonempty)
  letI : Subsingleton (FundamentalGroup (↥pairEuclideanSupport) x) :=
    groupPushout_ambient_subsingleton hpush
  exact (simplyConnectedSpace_iff_fundamentalGroup_subsingleton
    ↥pairEuclideanSupport x).mpr inferInstance

theorem second_new_support_simplyConnectedSpace :
    SimplyConnectedSpace ↥secondNewSupport := by
  letI : SimplyConnectedSpace ↥pairEuclideanSupport :=
    pairEuclideanSupport_simplyConnectedSpace
  exact pairEuclideanSupportHomeomorph.toHomotopyEquiv.simplyConnectedSpace

/-- Both complete new cells, hence their whole selected support, enter all
late stopping cores at one level chosen before every cut and class. -/
theorem second_new_support_in_all_later_cores :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r →
      secondNewSupport ⊆ interior (stoppingCore r) := by
  obtain ⟨N, hN⟩ := second_new_whole_cells_in_all_later_cores
  refine ⟨N, ?_⟩
  intro r hr x hx
  rw [second_new_support_eq_two_whole_cells] at hx
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  exact hN r hr i hi

def secondNewSupportOpen (P0 : Set stablePlane) : Set stablePlane :=
  secondNewSupport ∩ interior P0

private theorem based_group_map_comp
    {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {x : X} {y : Y} {z : Z}
    (f : C(X,Y)) (g : C(Y,Z)) (hf : f x = y) (hg : g y = z) :
    (FundamentalGroup.mapOfEq g hg).comp (FundamentalGroup.mapOfEq f hf) =
      FundamentalGroup.mapOfEq (g.comp f) ((congrArg g hf).trans hg) := by
  subst y
  subst z
  ext p
  simp only [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply,
    Path.Homotopic.Quotient.cast_rfl_rfl, Path.Homotopic.Quotient.map_comp]

private theorem based_group_map_congr
    {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {x : X} {y : Y} (f g : C(X,Y)) (hf : f x = y) (hg : g x = y)
    (hfg : f = g) :
    FundamentalGroup.mapOfEq f hf = FundamentalGroup.mapOfEq g hg := by
  subst g
  rfl

theorem second_new_support_open_core_map_eq_one
    (P0 : Set stablePlane) (r : ℕ)
    (hSupport : secondNewSupport ⊆ interior (stoppingCore r))
    (hCut : secondNewSupportOpen P0 ⊆ interior (stoppingCore r))
    (x : stablePlane) (hx : x ∈ secondNewSupportOpen P0)
    (hxCore : x ∈ interior (stoppingCore r))
    (g : FundamentalGroup ↥(secondNewSupportOpen P0) ⟨x, hx⟩) :
    FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut)
      (show (ContinuousMap.inclusion hCut)
          (⟨x, hx⟩ : secondNewSupportOpen P0) =
        (⟨x, hxCore⟩ : CoreInside r) from Subtype.ext rfl) g = 1 := by
  let f : C(↥(secondNewSupportOpen P0), ↥secondNewSupport) :=
    ContinuousMap.inclusion inter_subset_left
  let j : C(↥secondNewSupport, CoreInside r) :=
    ContinuousMap.inclusion hSupport
  have hf : f (⟨x, hx⟩ : secondNewSupportOpen P0) =
      (⟨x, hx.1⟩ : secondNewSupport) := Subtype.ext rfl
  have hj : j (⟨x, hx.1⟩ : secondNewSupport) =
      (⟨x, hxCore⟩ : CoreInside r) := Subtype.ext rfl
  have hk : (ContinuousMap.inclusion hCut)
      (⟨x, hx⟩ : secondNewSupportOpen P0) =
      (⟨x, hxCore⟩ : CoreInside r) := Subtype.ext rfl
  letI : SimplyConnectedSpace ↥secondNewSupport :=
    second_new_support_simplyConnectedSpace
  have hmid : FundamentalGroup.mapOfEq f hf g = 1 := Subsingleton.elim _ _
  have hmaps :
      (FundamentalGroup.mapOfEq j hj).comp
          (FundamentalGroup.mapOfEq f hf) =
        FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut) hk := by
    rw [based_group_map_comp]
    apply based_group_map_congr
    apply ContinuousMap.ext
    intro z
    exact Subtype.ext rfl
  rw [← hmaps, MonoidHom.comp_apply, hmid, map_one]

theorem second_new_support_open_core_maps_zero_uniformly :
    ∃ N : ℕ, ∀ r : ℕ, N ≤ r → ∀ P0 : Set stablePlane,
      ∃ hCut : secondNewSupportOpen P0 ⊆ interior (stoppingCore r),
        ∀ x : stablePlane, ∀ hx : x ∈ secondNewSupportOpen P0,
          ∀ hxCore : x ∈ interior (stoppingCore r),
            ∀ g : FundamentalGroup ↥(secondNewSupportOpen P0) ⟨x, hx⟩,
              FundamentalGroup.mapOfEq (ContinuousMap.inclusion hCut)
                (show (ContinuousMap.inclusion hCut)
                    (⟨x, hx⟩ : secondNewSupportOpen P0) =
                  (⟨x, hxCore⟩ : CoreInside r) from Subtype.ext rfl) g = 1 := by
  obtain ⟨N, hN⟩ := second_new_support_in_all_later_cores
  refine ⟨N, ?_⟩
  intro r hr P0
  have hSupport : secondNewSupport ⊆ interior (stoppingCore r) := hN r hr
  have hCut : secondNewSupportOpen P0 ⊆ interior (stoppingCore r) :=
    inter_subset_left.trans hSupport
  refine ⟨hCut, ?_⟩
  intro x hx hxCore g
  exact second_new_support_open_core_map_eq_one P0 r hSupport hCut x hx hxCore g

/-- A circle in the full open cut fills in the SAME complete two-cell
support.  The filling is not asserted to remain in `interior P0`. -/
theorem second_new_support_open_circle_fills_in_whole_support
    (P0 : Set stablePlane) (f : C(PathDisk.Sphere, stablePlane))
    (hf : range f ⊆ secondNewSupportOpen P0) :
    ∃ F : C(PathDisk.Disk, stablePlane),
      F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
      range F ⊆ secondNewSupport := by
  let fSupport : C(PathDisk.Sphere, ↥secondNewSupport) :=
    ⟨fun z => ⟨f z, (hf ⟨z, rfl⟩).1⟩,
      f.continuous.subtype_mk (fun z => (hf ⟨z, rfl⟩).1)⟩
  letI : SimplyConnectedSpace ↥secondNewSupport :=
    second_new_support_simplyConnectedSpace
  have h := SimplyConnectedSpace.paths_homotopic
    (ControlledCircle.spherePath fSupport) (Path.refl _)
  let FSupport := PathDisk.filling h
  let valMap : C(↥secondNewSupport, stablePlane) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨valMap.comp FSupport, ?_, ?_⟩
  · apply ContinuousMap.ext
    intro z
    obtain ⟨t, rfl⟩ := ControlledCircle.boundaryPoint_surjective z
    change ((PathDisk.filling h)
      (ContinuousMap.inclusion Metric.sphere_subset_closedBall
        (PathDisk.boundaryPoint t))).val = f (PathDisk.boundaryPoint t)
    rw [PathDisk.filling_parameter]
    rfl
  · rintro x ⟨z, rfl⟩
    exact (FSupport z).property

theorem second_new_support_open_exact_disks_in_all_later_cores :
    ∃ N : ℕ, ∀ P0 : Set stablePlane,
      ∀ f : C(PathDisk.Sphere, stablePlane),
        range f ⊆ secondNewSupportOpen P0 →
          ∃ F : C(PathDisk.Disk, stablePlane),
            F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall) = f ∧
            range F ⊆ secondNewSupport ∧
            ∀ r : ℕ, N ≤ r → range F ⊆ interior (stoppingCore r) := by
  obtain ⟨N, hN⟩ := second_new_support_in_all_later_cores
  refine ⟨N, ?_⟩
  intro P0 f hf
  obtain ⟨F, hboundary, hwhole⟩ :=
    second_new_support_open_circle_fills_in_whole_support P0 f hf
  exact ⟨F, hboundary, hwhole, fun r hr => hwhole.trans (hN r hr)⟩

end RauzyN4.R148ActualSecondMacroSupportCoreZero
