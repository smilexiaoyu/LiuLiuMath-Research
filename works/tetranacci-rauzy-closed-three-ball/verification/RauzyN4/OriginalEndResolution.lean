import RauzyN4.OriginalFiniteTails

/-! An actual cofinal, MONOTONE compact-core family and fixed-label tails.
For every later compact enlargement the label transition is the identity.
No manifold-boundary, product-end or stabilization of pi1 is asserted. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalEndResolution
open OriginalTailNoSplit OriginalComplementComponents OriginalFiniteTails
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

theorem region_antitone (U : Set X) {K L : Set X} (hKL : K⊆L) (i : Index U) :
    region U L i⊆region U K i := connectedComponentIn_mono _ (compl_subset_compl.mpr hKL)
theorem filled_monotone (U : Set X) : Monotone (filledCore U) := by
  intro K L hKL x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hy
  exact hx (mem_iUnion.mpr ⟨i,region_antitone U hKL i hi⟩)
theorem tail_antitone (U : Set X) {K L : Set X} (hKL : K⊆L) (i : Index U) :
    tail U L i⊆tail U K i := inter_subset_inter_left U (region_antitone U hKL i)

/-- The accumulation witness belongs to the original complement label, not
to a different branch which happens to meet the same convenient buffer. -/
theorem tail_accumulates_original_label (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U)
    (b : U) (hsep : separator U hU b⊆K) (i : Index U) :
    (closure (tail U K i)∩piece U i).Nonempty := by
  obtain ⟨z,⟨hzt,hza⟩,hzr⟩ := tail_accumulates_complement U hU hcU K hK hKU b hsep i
  obtain ⟨j,hj⟩ := mem_iUnion.mp ((pieces_cover U).symm.subset hza)
  have hzj := piece_in_region U K hKU j hj
  have he : j=i := by
    by_contra h
    exact disjoint_left.mp (regions_disjoint U hU K hKU b hsep h) hzj hzr
  exact ⟨z,hzt,he ▸ hj⟩

theorem tail_escapes_every_compact (U : Set X) (hU : IsOpen U) (hcU : IsConnected U)
    [Finite (Index U)] (K : Set X) (hK : IsCompact K) (hKU : K⊆U)
    (b : U) (hsep : separator U hU b⊆K) (i : Index U)
    (L : Set X) (hL : IsCompact L) (hLU : L⊆U) :
    (tail U K i \ L).Nonempty := by
  obtain ⟨z,hzt,hza⟩ := tail_accumulates_original_label U hU hcU K hK hKU b hsep i
  by_contra hn
  have hsub : tail U K i⊆L := by
    intro x hx
    by_contra hnx
    exact hn ⟨x,hx,hnx⟩
  have hcl : closure (tail U K i)⊆L := closure_minimal hsub hL.isClosed
  exact piece_subset_complement U i hza (hLU (hcl hzt))

/-- This structure is an OUTPUT of the geometric construction below, not an
assumed end or compactification witness. Inputs are arbitrary compact Q⊆U. -/
structure Resolution (U : Set X) (I : Type*) where
  core : Set X→Set X
  pieces : Set X→I→Set X
  core_mono : Monotone core
  pieces_antitone : ∀ {Q R}, Q⊆R → ∀i,pieces R i⊆pieces Q i
  compact_core : ∀ Q, IsCompact Q → Q⊆U → IsCompact (core Q)
  core_inside : ∀ Q, IsCompact Q → Q⊆U → core Q⊆U
  prescribed_core_kept : ∀ Q, Q⊆core Q
  cover : ∀ Q, ⋃i,pieces Q i=U\core Q
  open_pieces : ∀ Q, IsCompact Q → Q⊆U → ∀i,IsOpen (pieces Q i)
  connected_pieces : ∀ Q, IsCompact Q → Q⊆U → ∀i,IsPathConnected (pieces Q i)
  disjoint_pieces : ∀ Q, IsCompact Q → Q⊆U → Pairwise fun i j => Disjoint (pieces Q i) (pieces Q j)
  exact_component : ∀ Q, IsCompact Q → Q⊆U → ∀i x,x∈pieces Q i →
    pathComponentIn (U\core Q) x=pieces Q i
  escaping_pieces : ∀ Q, IsCompact Q → Q⊆U → ∀i L,IsCompact L → L⊆U →
    (pieces Q i\L).Nonempty

variable (U : Set X) (hU : IsOpen U) (hcU : IsConnected U) [Finite (Index U)] (b : U)

def preparedCore (Q : Set X) : Set X := separator U hU b∪Q
def endCore (Q : Set X) : Set X := filledCore U (preparedCore U hU b Q)
def endTail (Q : Set X) (i : Index U) : Set X := tail U (preparedCore U hU b Q) i

def resolution : Resolution U (Index U) where
  core := endCore U hU b
  pieces := endTail U hU b
  core_mono := by
    intro Q R hQR
    exact filled_monotone U (union_subset_union_right _ hQR)
  pieces_antitone := fun hQR i => tail_antitone U (union_subset_union_right _ hQR) i
  compact_core := fun Q hQ _ => filled_compact U _ ((separator_compact U hU b).union hQ)
  core_inside := fun Q _ hQU => filled_inside U _ (union_subset (separator_inside U hU b) hQU)
  prescribed_core_kept := fun Q => subset_union_right.trans (core_subset_filled U _)
  cover := fun Q => tails_cover U _
  open_pieces := fun Q hQ _ i => tail_open U hU _ ((separator_compact U hU b).union hQ) i
  connected_pieces := fun Q hQ hQU i => tail_pathConnected U hU hcU _
    ((separator_compact U hU b).union hQ) (union_subset (separator_inside U hU b) hQU) b subset_union_left i
  disjoint_pieces := by
    intro Q hQ hQU i j hij
    exact (regions_disjoint U hU _ (union_subset (separator_inside U hU b) hQU) b subset_union_left hij).mono
      inter_subset_left inter_subset_left
  exact_component := fun Q hQ hQU i x hx => tail_component U hU hcU _
    ((separator_compact U hU b).union hQ) (union_subset (separator_inside U hU b) hQU) b subset_union_left i hx
  escaping_pieces := fun Q hQ hQU i L hL hLU => tail_escapes_every_compact U hU hcU _
    ((separator_compact U hU b).union hQ) (union_subset (separator_inside U hU b) hQU) b subset_union_left i L hL hLU

theorem actual_label_accumulation (hcU : IsConnected U) (Q : Set X) (hQ : IsCompact Q) (hQU : Q⊆U) (i : Index U) :
    (closure (endTail U hU b Q i)∩piece U i).Nonempty :=
  tail_accumulates_original_label U hU hcU _ ((separator_compact U hU b).union hQ)
    (union_subset (separator_inside U hU b) hQU) b subset_union_left i

end RauzyN4.OriginalEndResolution
