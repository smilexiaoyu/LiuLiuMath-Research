import RauzyN4.OriginalTailNoSplit
import RauzyN4.OriginalComplementComponents

/-! Cofinal compact filling with a fixed finite set of ORIGINAL complement
labels. Filling removes only components which do not approach the original
complement; it does not assert a collar, product end, or manifold boundary. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalFiniteTails
open OriginalTailNoSplit OriginalComplementComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable (U : Set X) (hU : IsOpen U) (hcU : IsConnected U) [Finite (Index U)]

def neighborhoods : Index U→Set X := Classical.choose (disjoint_neighborhoods U hU)
theorem neighborhoods_open (i : Index U) : IsOpen (neighborhoods U hU i) :=
  (Classical.choose_spec (disjoint_neighborhoods U hU)).1 i |>.1
theorem piece_in_neighborhood (i : Index U) : piece U i⊆neighborhoods U hU i :=
  (Classical.choose_spec (disjoint_neighborhoods U hU)).1 i |>.2
theorem neighborhoods_disjoint : Pairwise fun i j =>
    Disjoint (neighborhoods U hU i) (neighborhoods U hU j) :=
  (Classical.choose_spec (disjoint_neighborhoods U hU)).2

def separator (b : U) : Set X := (⋃i,neighborhoods U hU i)ᶜ∪{b.val}
theorem separator_compact (b : U) : IsCompact (separator U hU b) :=
  ((isOpen_iUnion (neighborhoods_open U hU)).isClosed_compl.union isClosed_singleton).isCompact
theorem separator_inside (b : U) : separator U hU b⊆U := by
  rintro x (hx|hx)
  · by_contra hn
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((pieces_cover U).symm.subset hn)
    exact hx (mem_iUnion.mpr ⟨i,piece_in_neighborhood U hU i hi⟩)
  · have he : x=b.val := Set.mem_singleton_iff.mp hx
    exact he ▸ b.property
theorem base_in_separator (b : U) : b.val∈separator U hU b := Or.inr (Set.mem_singleton _)

def region (K : Set X) (i : Index U) : Set X :=
  connectedComponentIn Kᶜ (representative U i).val
def tail (K : Set X) (i : Index U) : Set X := region U K i∩U
def filledCore (K : Set X) : Set X := (⋃i,region U K i)ᶜ

variable (K : Set X)

theorem representative_outside_core (K : Set X) (hKU : K⊆U) (i : Index U) : (representative U i).val∈Kᶜ :=
  fun h => (representative U i).property (hKU h)

theorem piece_in_region (K : Set X) (hKU : K⊆U) (i : Index U) : piece U i⊆region U K i :=
  (piece_connected U i).isPreconnected.subset_connectedComponentIn
    (representative_mem_piece U i)
    (fun x hx hk => piece_subset_complement U i hx (hKU hk))

theorem region_open (K : Set X) (hK : IsCompact K) (i : Index U) : IsOpen (region U K i) := hK.isClosed.isOpen_compl.connectedComponentIn
theorem region_connected (K : Set X) (hKU : K⊆U) (i : Index U) : IsConnected (region U K i) :=
  isConnected_connectedComponentIn_iff.mpr (representative_outside_core U K hKU i)

theorem region_in_neighborhood (K : Set X) (hKU : K⊆U) (b : U) (hsep : separator U hU b⊆K) (i : Index U) :
    region U K i⊆neighborhoods U hU i := by
  let V := neighborhoods U hU
  let R : Set X := ⋃j : {j:Index U // j≠i},V j.val
  have hr : IsOpen R := isOpen_iUnion (fun j => neighborhoods_open U hU j.val)
  have hd : Disjoint (V i) R := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp hy
    exact disjoint_left.mp (neighborhoods_disjoint U hU j.property.symm) hx hj
  have hsub : region U K i⊆V i∪R := by
    intro x hx
    have hxK : x∉K := connectedComponentIn_subset _ _ hx
    have hv : x∈⋃j,V j := by
      by_contra hn
      exact hxK (hsep (Or.inl hn))
    obtain ⟨j,hj⟩ := mem_iUnion.mp hv
    by_cases he:j=i
    · exact Or.inl (he ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
  exact (region_connected U K hKU i).isPreconnected.subset_left_of_subset_union
    (neighborhoods_open U hU i) hr hd hsub
    ⟨(representative U i).val,mem_connectedComponentIn (representative_outside_core U K hKU i),
      piece_in_neighborhood U hU i (representative_mem_piece U i)⟩

theorem regions_disjoint (K : Set X) (hKU : K⊆U) (b : U) (hsep : separator U hU b⊆K) :
    Pairwise fun i j => Disjoint (region U K i) (region U K j) := by
  intro i j hij
  exact (neighborhoods_disjoint U hU hij).mono
    (region_in_neighborhood U hU K hKU b hsep i) (region_in_neighborhood U hU K hKU b hsep j)

theorem filled_compact (K : Set X) (hK : IsCompact K) : IsCompact (filledCore U K) :=
  (isOpen_iUnion (region_open U K hK)).isClosed_compl.isCompact
theorem core_subset_filled : K⊆filledCore U K := by
  intro x hx hi
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi
  exact connectedComponentIn_subset _ _ hi hx
theorem filled_inside (K : Set X) (hKU : K⊆U) : filledCore U K⊆U := by
  intro x hx
  by_contra hn
  obtain ⟨i,hi⟩ := mem_iUnion.mp ((pieces_cover U).symm.subset hn)
  exact hx (mem_iUnion.mpr ⟨i,piece_in_region U K hKU i hi⟩)

theorem tail_open (hU : IsOpen U) (K : Set X) (hK : IsCompact K) (i : Index U) : IsOpen (tail U K i) := (region_open U K hK i).inter hU
theorem tail_pathConnected (hU : IsOpen U) (hcU : IsConnected U)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) (b : U) (hsep : separator U hU b⊆K) (i : Index U) :
    IsPathConnected (tail U K i) :=
  original_tail_isPathConnected U K hU hcU hK.isClosed hKU
    ⟨b.val,hsep (base_in_separator U hU b)⟩ (representative U i)

theorem tails_cover : ⋃i,tail U K i=U\filledCore U K := by
  ext x
  simp only [tail,filledCore,mem_iUnion,mem_inter_iff,mem_sdiff,mem_compl_iff,not_not]
  aesop
theorem tail_subset_remainder (i : Index U) : tail U K i⊆U\filledCore U K :=
  (subset_iUnion (tail U K) i).trans (tails_cover U K).subset

theorem tail_component (hU : IsOpen U) (hcU : IsConnected U)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) (b : U) (hsep : separator U hU b⊆K)
    (i : Index U) {x : X} (hx : x∈tail U K i) :
    pathComponentIn (U\filledCore U K) x=tail U K i := by
  apply Subset.antisymm
  · let R : Set X := ⋃j : {j:Index U // j≠i},tail U K j.val
    have hr : IsOpen R := isOpen_iUnion (fun j => tail_open U hU K hK j.val)
    have hd : Disjoint (tail U K i) R := by
      apply disjoint_left.mpr
      intro y hy ht
      obtain ⟨j,hj⟩ := mem_iUnion.mp ht
      exact disjoint_left.mp (regions_disjoint U hU K hKU b hsep j.property.symm) hy.1 hj.1
    have hcov : U\filledCore U K⊆tail U K i∪R := by
      intro y hy
      obtain ⟨j,hj⟩ := mem_iUnion.mp ((tails_cover U K).symm.subset hy)
      by_cases he:j=i
      · exact Or.inl (he ▸ hj)
      · exact Or.inr (mem_iUnion.mpr ⟨⟨j,he⟩,hj⟩)
    exact (isPathConnected_pathComponentIn (tail_subset_remainder U K i hx)).isConnected.isPreconnected.subset_left_of_subset_union
      (tail_open U hU K hK i) hr hd (pathComponentIn_subset.trans hcov)
      ⟨x,mem_pathComponentIn_self (tail_subset_remainder U K i hx),hx⟩
  · exact (tail_pathConnected U hU hcU K hK hKU b hsep i).subset_pathComponentIn hx
      (tail_subset_remainder U K i)

/-- Every labelled tail genuinely approaches the original complement. It
is NOT an accidental bounded component of the chosen exhaustion stage. -/
theorem tail_accumulates_complement (hU : IsOpen U) (hcU : IsConnected U)
    (K : Set X) (hK : IsCompact K) (hKU : K⊆U) (b : U) (hsep : separator U hU b⊆K) (i : Index U) :
    (closure (tail U K i)∩Uᶜ∩region U K i).Nonempty := by
  have hc := region_connected U K hKU i
  obtain ⟨x,hx⟩ := (tail_pathConnected U hU hcU K hK hKU b hsep i).nonempty
  have hcov : region U K i⊆Uᶜ∪closure (tail U K i) := by
    intro y hy
    by_cases hu:y∈U
    · exact Or.inr (subset_closure ⟨hy,hu⟩)
    · exact Or.inl hu
  obtain ⟨z,hz,hza,hzt⟩ := isPreconnected_closed_iff.mp hc.isPreconnected
    Uᶜ (closure (tail U K i)) hU.isClosed_compl isClosed_closure hcov
    ⟨(representative U i).val,mem_connectedComponentIn (representative_outside_core U K hKU i),
      (representative U i).property⟩ ⟨x,hx.1,subset_closure hx⟩
  exact ⟨z,⟨hzt,hza⟩,hz⟩

end RauzyN4.OriginalFiniteTails
