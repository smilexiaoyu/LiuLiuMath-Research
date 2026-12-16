import RauzyN4.FiniteComplementSeparation
import Mathlib.Topology.Connected.PathConnected

/-! The finite label set is the ACTUAL connected-component quotient of the
original complement, not a supplied list of ends. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalComplementComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {X : Type*} [TopologicalSpace X] (U : Set X)
abbrev Index := ConnectedComponents ↥Uᶜ
def representative (i : Index U) : ↥Uᶜ :=
  Classical.choose (ConnectedComponents.surjective_coe i)
theorem representative_class (i : Index U) :
    ConnectedComponents.mk (representative U i)=i :=
  Classical.choose_spec (ConnectedComponents.surjective_coe i)
def piece (i : Index U) : Set X := Subtype.val '' connectedComponent (representative U i)

theorem piece_subset_complement (i : Index U) : piece U i⊆Uᶜ := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property

theorem representative_mem_piece (i : Index U) : (representative U i).val∈piece U i :=
  ⟨representative U i,mem_connectedComponent,rfl⟩

theorem piece_connected (i : Index U) : IsConnected (piece U i) :=
  isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn

theorem piece_class (i : Index U) (x : ↥Uᶜ) : x.val∈piece U i ↔ ConnectedComponents.mk x=i := by
  constructor
  · rintro ⟨y,hy,he⟩
    have hxy : y=x := Subtype.ext he
    subst y
    exact ConnectedComponents.coe_eq_coe'.mpr hy |>.trans (representative_class U i)
  · intro h
    refine ⟨x,?_,rfl⟩
    exact ConnectedComponents.coe_eq_coe'.mp (h.trans (representative_class U i).symm)

theorem pieces_disjoint : Pairwise fun i j => Disjoint (piece U i) (piece U j) := by
  intro i j hij
  apply disjoint_left.mpr
  intro x hxi hxj
  let xx : ↥Uᶜ := ⟨x,piece_subset_complement U i hxi⟩
  exact hij ((piece_class U i xx).mp hxi |>.symm.trans ((piece_class U j xx).mp hxj))

theorem pieces_cover : ⋃i,piece U i=Uᶜ := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact piece_subset_complement U i hi
  · intro hx
    let xx : ↥Uᶜ := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨ConnectedComponents.mk xx,(piece_class U _ xx).mpr rfl⟩

theorem finite_index_of_finite_path_components [Finite (ZerothHomotopy ↥Uᶜ)] : Finite (Index U) :=
  Finite.of_surjective ZerothHomotopy.toConnectedComponents ZerothHomotopy.toConnectedComponents_surjective

variable [CompactSpace X] [T2Space X]

theorem piece_compact (hU : IsOpen U) (i : Index U) : IsCompact (piece U i) := by
  letI : CompactSpace ↥Uᶜ := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  exact isClosed_connectedComponent.isCompact.image continuous_subtype_val

theorem piece_closed (hU : IsOpen U) (i : Index U) : IsClosed (piece U i) :=
  (piece_compact U hU i).isClosed

theorem disjoint_neighborhoods (hU : IsOpen U) [Finite (Index U)] :
    ∃ V : Index U→Set X, (∀i,IsOpen (V i) ∧ piece U i⊆V i) ∧
      Pairwise fun i j => Disjoint (V i) (V j) :=
  FiniteComplementSeparation.finite_disjoint_open_neighborhoods (piece U) (piece_closed U hU) (pieces_disjoint U)

end RauzyN4.OriginalComplementComponents
