import RauzyN4.OriginalCircleCornerConnectivity
import RauzyN4.PuncturedConnectedUnions

/-! Connected punctured circle skeleta at every genuine original scale.
The full carriers are not assumed to be noncut or disks. -/
noncomputable section
open Set Topology Relation
namespace RauzyN4.Noncut
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

def circleExpansion (i : Fin 10) (A : Fin 3 → Set R4) : Fin 4 → Set R4 :=
  Fin.cases (coreCircleSet i) (fun k => branchAffine (pairLabel (coreEdge i k)) '' A k)

def circleSkeleton : ℕ → Fin 10 → Set R4
  | 0,i => coreCircleSet i
  | n+1,i => ⋃ a : Fin 4, circleExpansion i (fun k => circleSkeleton n (coreNext i k)) a

theorem coreCircle_subset_skeleton (n : ℕ) (i : Fin 10) :
    coreCircleSet i ⊆ circleSkeleton n i := by
  cases n with
  | zero => exact Subset.rfl
  | succ n => exact subset_iUnion_of_subset (0 : Fin 4) Subset.rfl

theorem skeleton_subset_core (n : ℕ) (i : Fin 10) : circleSkeleton n i ⊆ coreSet i := by
  induction n generalizing i with
  | zero => exact coreCircle_subset i
  | succ n ih =>
    apply iUnion_subset
    intro a
    refine Fin.cases (coreCircle_subset i) (fun k => ?_) a
    rintro x ⟨y,hy,rfl⟩
    exact coreChild_subset i k ⟨y,ih _ hy,rfl⟩

theorem slot_subset_expansion (n : ℕ) (i : Fin 10) (a : Fin 4) :
    slotCircleSet i a ⊆ circleExpansion i (fun k => circleSkeleton n (coreNext i k)) a := by
  refine Fin.cases Subset.rfl (fun k => ?_) a
  rw [slot_succ]
  exact image_mono (coreCircle_subset_skeleton n _)

theorem skeleton_connected_and_punctured (n : ℕ) (i : Fin 10) :
    IsConnected (circleSkeleton n i) ∧ ∀ p : R4, IsConnected (circleSkeleton n i \ {p}) := by
  induction n generalizing i with
  | zero =>
    exact ⟨(isPathConnected_range (coreCircle i).curve.continuous).isConnected,
      fun p => (coreCircle_puncture i p).isConnected⟩
  | succ n ih =>
    let D := circleExpansion i (fun k => circleSkeleton n (coreNext i k))
    have hd (a : Fin 4) : IsConnected (D a) ∧ ∀ p : R4, IsConnected (D a \ {p}) := by
      refine Fin.cases ?_ (fun k => ?_) a
      · exact ⟨(isPathConnected_range (coreCircle i).curve.continuous).isConnected,
          fun p => (coreCircle_puncture i p).isConnected⟩
      · have h := ih (coreNext i k)
        exact ⟨h.1.image _ (continuous_branchAffine _).continuousOn,
          image_puncture_connected h.1 h.2 (continuous_branchAffine _)
            ((branchAffine_injOn _).mono ((skeleton_subset_core n _).trans (pairSet_plane _)))⟩
    constructor
    · exact enlarge_union_connected (fun a => slotCircleSet i a \ {(0 : R4)}) D
        (fun a => (hd a).1) (fun a x hx => slot_subset_expansion n i a hx.1)
        (slot_puncture_reachable i 0)
    · intro p
      change IsConnected ((⋃ a, D a) \ {p})
      have he : (⋃ a, D a) \ {p} = ⋃ a, D a \ {p} := by ext x; simp only [mem_sdiff,mem_iUnion]; aesop
      rw [he]
      exact enlarge_union_connected (fun a => slotCircleSet i a \ {p}) (fun a => D a \ {p})
        (fun a => (hd a).2 p) (fun a => sdiff_subset_sdiff_left (slot_subset_expansion n i a))
        (slot_puncture_reachable i p)

def circleLeaf : (n : ℕ) → Fin 10 → (Fin n → Fin 3) → Set R4
  | 0,i,_ => coreCircleSet i
  | n+1,i,w => branchAffine (pairLabel (coreEdge i (w 0))) ''
      circleLeaf n (coreNext i (w 0)) (Fin.tail w)

theorem leaf_subset_word (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) :
    circleLeaf n i w ⊆ coreWordSet n i w := by
  induction n generalizing i with
  | zero => exact coreCircle_subset i
  | succ n ih => exact image_mono (ih _ _)

theorem leaf_subset_skeleton (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) :
    circleLeaf n i w ⊆ circleSkeleton n i := by
  induction n generalizing i with
  | zero => exact Subset.rfl
  | succ n ih =>
    apply subset_iUnion_of_subset (w 0).succ
    exact image_mono (ih _ _)

theorem leaf_connected_and_punctured (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) :
    IsConnected (circleLeaf n i w) ∧ ∀ p : R4, IsConnected (circleLeaf n i w \ {p}) := by
  induction n generalizing i with
  | zero =>
    exact ⟨(isPathConnected_range (coreCircle i).curve.continuous).isConnected,
      fun p => (coreCircle_puncture i p).isConnected⟩
  | succ n ih =>
    have h := ih (coreNext i (w 0)) (Fin.tail w)
    exact ⟨h.1.image _ (continuous_branchAffine _).continuousOn,
      image_puncture_connected h.1 h.2 (continuous_branchAffine _)
        ((branchAffine_injOn _).mono ((leaf_subset_word n _ _).trans
          ((coreWordSet_subset n _ _).trans (pairSet_plane _))))⟩

end RauzyN4.Noncut
