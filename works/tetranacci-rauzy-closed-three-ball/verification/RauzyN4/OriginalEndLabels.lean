import Mathlib.SetTheory.Cardinal.Finite
import RauzyN4.OriginalEndResolution

/-! The zeroth-homotopy transition is induced by the LITERAL inclusion of
original tail remainders. Its identity-on-labels formula is proved, not
chosen by transporting arbitrary bijections. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalEndLabels
open OriginalEndResolution
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable {U : Set X} (R : Resolution U I)

def remainder (Q : Set X) : Set X := U\R.core Q

theorem piece_subset (Q : Set X) (i : I) : R.pieces Q i⊆remainder R Q :=
  (subset_iUnion (R.pieces Q) i).trans (R.cover Q).subset

def pointLabel (Q : Set X) (x : remainder R Q) : I :=
  Classical.choose (mem_iUnion.mp ((R.cover Q).symm.subset x.property))
theorem pointLabel_mem (Q : Set X) (x : remainder R Q) : x.val∈R.pieces Q (pointLabel R Q x) :=
  Classical.choose_spec (mem_iUnion.mp ((R.cover Q).symm.subset x.property))

theorem pointLabel_eq_of_mem (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U)
    (x : remainder R Q) (i : I) (hx : x.val∈R.pieces Q i) : pointLabel R Q x=i := by
  by_contra h
  exact disjoint_left.mp (R.disjoint_pieces Q hQ hQU h) (pointLabel_mem R Q x) hx

theorem label_path_invariant (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U)
    {x y : remainder R Q} (p : Path x y) : pointLabel R Q x=pointLabel R Q y := by
  have hj : y.val∈pathComponentIn (remainder R Q) x.val :=
    ⟨p.map continuous_subtype_val,fun t => (p t).property⟩
  change y.val∈pathComponentIn (U\R.core Q) x.val at hj
  rw [R.exact_component Q hQ hQU (pointLabel R Q x) x.val (pointLabel_mem R Q x)] at hj
  exact (pointLabel_eq_of_mem R Q hQ hQU y _ hj).symm

def componentLabel (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) :
    ZerothHomotopy (remainder R Q)→I :=
  ZerothHomotopy.lift (pointLabel R Q) (fun {_ _} p => label_path_invariant R Q hQ hQU p)
@[simp] theorem componentLabel_mk (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) (x : remainder R Q) :
    componentLabel R Q hQ hQU (ZerothHomotopy.mk x)=pointLabel R Q x := rfl

def anchor (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) (i : I) : remainder R Q :=
  ⟨Classical.choose (R.connected_pieces Q hQ hQU i).nonempty,
    piece_subset R Q i (Classical.choose_spec (R.connected_pieces Q hQ hQU i).nonempty)⟩
theorem anchor_in_piece (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) (i : I) :
    (anchor R Q hQ hQU i).val∈R.pieces Q i :=
  Classical.choose_spec (R.connected_pieces Q hQ hQU i).nonempty

def componentEquiv (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) :
    ZerothHomotopy (remainder R Q) ≃ I where
  toFun := componentLabel R Q hQ hQU
  invFun i := ZerothHomotopy.mk (anchor R Q hQ hQU i)
  left_inv z := by
    obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z
    apply Quotient.sound
    have h := (R.connected_pieces Q hQ hQU (pointLabel R Q x)).joinedIn
      (anchor R Q hQ hQU (pointLabel R Q x)).val (anchor_in_piece R Q hQ hQU _)
      x.val (pointLabel_mem R Q x)
    exact (joinedIn_iff_joined (anchor R Q hQ hQU _).property x.property).mp
      (h.mono (piece_subset R Q _))
  right_inv i := pointLabel_eq_of_mem R Q hQ hQU (anchor R Q hQ hQU i) i (anchor_in_piece R Q hQ hQU i)

theorem componentEquiv_original_point (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U)
    (i : I) (x : remainder R Q) (hx : x.val∈R.pieces Q i) :
    componentEquiv R Q hQ hQU (ZerothHomotopy.mk x)=i := pointLabel_eq_of_mem R Q hQ hQU x i hx

def remainderSubset {Q T : Set X} (hQT : Q⊆T) : remainder R T⊆remainder R Q :=
  fun x hx => ⟨hx.1,fun h => hx.2 (R.core_mono hQT h)⟩

def transition {Q T : Set X} (hQT : Q⊆T) :
    ZerothHomotopy (remainder R T)→ZerothHomotopy (remainder R Q) :=
  ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (Set.inclusion (remainderSubset R hQT) x))
    (fun {_ _} p => Quotient.sound ⟨p.map (continuous_inclusion (remainderSubset R hQT))⟩)

@[simp] theorem transition_mk {Q T : Set X} (hQT : Q⊆T) (x : remainder R T) :
    transition R hQT (ZerothHomotopy.mk x)=
      ZerothHomotopy.mk (Set.inclusion (remainderSubset R hQT) x) := rfl

/-- Exact identity-on-original-labels for the real inclusion-induced map. -/
theorem original_transition_preserves_label (Q T : Set X) (hQ : IsCompact Q) (hQU : Q⊆U)
    (hT : IsCompact T) (hTU : T⊆U) (hQT : Q⊆T) (z : ZerothHomotopy (remainder R T)) :
    componentEquiv R Q hQ hQU (transition R hQT z)=componentEquiv R T hT hTU z := by
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective z
  exact pointLabel_eq_of_mem R Q hQ hQU
    (Set.inclusion (remainderSubset R hQT) x) (pointLabel R T x)
    (R.pieces_antitone hQT _ (pointLabel_mem R T x))

theorem original_transition_bijective (Q T : Set X) (hQ : IsCompact Q) (hQU : Q⊆U)
    (hT : IsCompact T) (hTU : T⊆U) (hQT : Q⊆T) :
    Function.Bijective (transition R hQT) := by
  have he := original_transition_preserves_label R Q T hQ hQU hT hTU hQT
  constructor
  · intro x y hxy
    apply (componentEquiv R T hT hTU).injective
    rw [← he x,← he y,hxy]
  · intro y
    let z := (componentEquiv R T hT hTU).symm (componentEquiv R Q hQ hQU y)
    refine ⟨z,?_⟩
    apply (componentEquiv R Q hQ hQU).injective
    rw [he]
    exact (componentEquiv R T hT hTU).apply_symm_apply _

theorem exact_component_count (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) :
    Nat.card (ZerothHomotopy (remainder R Q))=Nat.card I := Nat.card_congr (componentEquiv R Q hQ hQU)

end RauzyN4.OriginalEndLabels
