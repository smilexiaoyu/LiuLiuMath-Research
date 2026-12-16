import RauzyN4.OriginalOrderedMemberRetractions

/-! Retractions onto entire original neighboring interfaces, fixing every
interface point. Compactness of the homotopy parameter gives a genuine open
neighborhood of the punctured interface on which the WHOLE homotopy avoids
the marker. This does not assert that this neighborhood is invariant under
the homotopy, nor assert Mayer-Vietoris or a good-cover theorem. -/
noncomputable section
open Set Topology
open scoped unitInterval
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

variable (D : Plan) (hD : D ∈ plans)
variable (a b : Index D) (hab : a ≠ b) (ha : D.adjacent a b)

def Plan.interface (a b : Index D) : Set R4 := placed (D.cell a) ∩ placed (D.cell b)

theorem Plan.interface_compact (a b : Index D) : IsCompact (D.interface a b) :=
  (placed_compact (D.cell a)).of_isClosed_subset
    ((placed_compact (D.cell a)).isClosed.inter (placed_compact (D.cell b)).isClosed)
    inter_subset_left

include hD hab ha in
theorem Plan.interface_tietze : TietzeExtension.{0,0} (D.interface a b) := by
  obtain ⟨_,e,_⟩ := D.adjacent_marked_arc (all_plans_checked D hD) a b hab ha
  letI : TietzeExtension.{0,0} ReversingZipper.Interval := ExtensorModels.interval_tietze
  exact ExtensorModels.homeomorph_transfer e.symm

def Plan.interfaceRetraction : C(R4,D.interface a b) := by
  letI := D.interface_tietze hD a b hab ha
  exact Classical.choose (compact_absolute_retraction (D.interface a b)
    (D.interface_compact a b))

@[simp] theorem Plan.interfaceRetraction_fixed (z : D.interface a b) :
    D.interfaceRetraction hD a b hab ha z.val = z := by
  letI := D.interface_tietze hD a b hab ha
  exact Classical.choose_spec (compact_absolute_retraction (D.interface a b)
    (D.interface_compact a b)) z

def Plan.interfaceInMember (z : D.interface a b) : placed (D.cell a) :=
  ⟨z.val,z.property.1⟩

def Plan.memberToInterface : C(placed (D.cell a),placed (D.cell a)) where
  toFun y := D.interfaceInMember a b (D.interfaceRetraction hD a b hab ha y.val)
  continuous_toFun := by
    unfold Plan.interfaceInMember
    fun_prop

def Plan.interfaceStrongHomotopy :
    (ContinuousMap.id (placed (D.cell a))).Homotopy
      (D.memberToInterface hD a b hab ha) where
  toFun tx := D.memberRetraction hD a
    ((1 - (tx.1 : ℝ)) • tx.2.val + (tx.1 : ℝ) •
      (D.interfaceRetraction hD a b hab ha tx.2.val).val)
  continuous_toFun := by fun_prop
  map_zero_left y := by simp
  map_one_left y := by
    change D.memberRetraction hD a ((1 - (1 : ℝ)) • y.val + (1 : ℝ) •
      (D.interfaceInMember a b (D.interfaceRetraction hD a b hab ha y.val)).val) = _
    simp [Plan.memberToInterface]

@[simp] theorem Plan.interfaceStrongHomotopy_fixed (t : I) (z : D.interface a b) :
    D.interfaceStrongHomotopy hD a b hab ha (t,D.interfaceInMember a b z) =
      D.interfaceInMember a b z := by
  change D.memberRetraction hD a
    ((1 - (t : ℝ)) • z.val + (t : ℝ) •
      (D.interfaceRetraction hD a b hab ha z.val).val) = D.interfaceInMember a b z
  rw [D.interfaceRetraction_fixed,← add_smul,sub_add_cancel,one_smul]
  exact D.memberRetraction_fixed hD a (D.interfaceInMember a b z)

def Plan.avoidingInterfaceNeighborhood : Set (placed (D.cell a)) :=
  {y | ∀ t : I, D.interfaceStrongHomotopy hD a b hab ha (t,y) ≠ D.memberPoint hD a}

theorem Plan.avoidingInterfaceNeighborhood_isOpen :
    IsOpen (D.avoidingInterfaceNeighborhood hD a b hab ha) := by
  let H := D.interfaceStrongHomotopy hD a b hab ha
  have hc : IsClosed (H ⁻¹' {D.memberPoint hD a}) :=
    isClosed_singleton.preimage H.continuous
  have hp : IsClosed (Prod.snd '' (H ⁻¹' {D.memberPoint hD a})) :=
    isClosedMap_snd_of_compactSpace _ hc
  have he : D.avoidingInterfaceNeighborhood hD a b hab ha =
      (Prod.snd '' (H ⁻¹' {D.memberPoint hD a}))ᶜ := by
    ext y
    simp [Plan.avoidingInterfaceNeighborhood,H,Set.mem_image,Prod.exists]
  rw [he]
  exact hp.isOpen_compl

theorem Plan.punctured_interface_in_neighborhood (z : D.interface a b)
    (hz : z.val ≠ D.marker) :
    D.interfaceInMember a b z ∈ D.avoidingInterfaceNeighborhood hD a b hab ha := by
  intro t ht
  rw [D.interfaceStrongHomotopy_fixed] at ht
  exact hz (congrArg Subtype.val ht)

theorem Plan.avoidingInterfaceNeighborhood_subset_puncture :
    D.avoidingInterfaceNeighborhood hD a b hab ha ⊆
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a))) := by
  intro y hy
  have h := hy 0
  change y ≠ D.memberPoint hD a
  intro he
  apply h
  exact ((D.interfaceStrongHomotopy hD a b hab ha).map_zero_left y).trans he

def Plan.avoidingNeighborhoodInclusion :
    C(D.avoidingInterfaceNeighborhood hD a b hab ha,
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a)))) where
  toFun y := ⟨y.val,D.avoidingInterfaceNeighborhood_subset_puncture hD a b hab ha y.property⟩
  continuous_toFun := by fun_prop

def Plan.avoidingNeighborhoodEndpoint :
    C(D.avoidingInterfaceNeighborhood hD a b hab ha,
      ({D.memberPoint hD a}ᶜ : Set (placed (D.cell a)))) where
  toFun y := ⟨D.interfaceStrongHomotopy hD a b hab ha (1,y.val),y.property 1⟩
  continuous_toFun := by fun_prop

/-- An actual continuous homotopy into the deleted full member, with its
whole parameter avoiding the original marker. -/
def Plan.avoidingNeighborhoodHomotopy :
    (D.avoidingNeighborhoodInclusion hD a b hab ha).Homotopy
      (D.avoidingNeighborhoodEndpoint hD a b hab ha) where
  toFun ty := ⟨D.interfaceStrongHomotopy hD a b hab ha (ty.1,ty.2.val),ty.2.property ty.1⟩
  continuous_toFun := by fun_prop
  map_zero_left y := by
    apply Subtype.ext
    exact (D.interfaceStrongHomotopy hD a b hab ha).map_zero_left y.val
  map_one_left y := rfl

def Plan.avoidingNeighborhoodInterfaceMap :
    C(D.avoidingInterfaceNeighborhood hD a b hab ha,
      ↥(D.interface a b \ {D.marker})) where
  toFun y := ⟨(D.interfaceStrongHomotopy hD a b hab ha (1,y.val)).val,by
    have he : (D.interfaceStrongHomotopy hD a b hab ha (1,y.val)).val =
        (D.interfaceRetraction hD a b hab ha y.val.val).val :=
      congrArg Subtype.val ((D.interfaceStrongHomotopy hD a b hab ha).map_one_left y.val)
    refine ⟨?_,?_⟩
    · rw [he]
      exact (D.interfaceRetraction hD a b hab ha y.val.val).property
    · intro h
      exact y.property 1 (Subtype.ext h)⟩
  continuous_toFun := by fun_prop

theorem Plan.avoidingNeighborhoodEndpoint_interface (y : D.avoidingInterfaceNeighborhood hD a b hab ha) :
    (D.avoidingNeighborhoodEndpoint hD a b hab ha y).val.val =
      (D.avoidingNeighborhoodInterfaceMap hD a b hab ha y).val := rfl

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
