import Mathlib

/-! V6's positive-coface open-cover lemma. A label is required to have a
true common point, but is NOT required to be the complete hit set of any
point. Common coarse/fine membership retains ONE actual fine occurrence
and its own parent, not three separately chosen pairwise witnesses. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coface
set_option maxHeartbeats 3000000
variable {X ι κ : Type*} [PseudoMetricSpace X] [Fintype ι] [Fintype κ]

abbrev Label (K : ι → Set X) := {S : Finset ι // S.Nonempty ∧ ∃ x,∀ i ∈ S,x ∈ K i}

def openSet (K : ι → Set X) (S : Finset ι) : Set X := {x | ∀ i,x ∈ K i → i ∈ S}
def carrier (K : ι → Set X) (S : Finset ι) : Set X := ⋃ i ∈ S,K i

theorem openSet_isOpen (K : ι → Set X) (hK : ∀ i,IsClosed (K i)) (S : Finset ι) :
    IsOpen (openSet K S) := by
  have he : openSet K S=(⋃ i : {i : ι // i ∉ S},K i.val)ᶜ := by
    ext x
    simp only [openSet,Set.mem_ofPred_eq,Set.mem_compl_iff,Set.mem_iUnion]
    constructor
    · rintro hx ⟨i,hi⟩
      exact i.property (hx i hi)
    · intro hx i hi
      by_contra hnot
      exact hx ⟨⟨i,hnot⟩,hi⟩
  rw [he]
  exact (isClosed_iUnion_of_finite (fun i : {i : ι // i ∉ S} => hK i.val)).isOpen_compl

theorem openSet_subset_carrier (K : ι → Set X) (hcover : ∀ x,∃ i,x ∈ K i) (S : Finset ι) :
    openSet K S ⊆ carrier K S := by
  intro x hx
  obtain ⟨i,hi⟩ := hcover x
  exact mem_iUnion₂.mpr ⟨i,hx i hi,hi⟩

theorem labels_cover (K : ι → Set X) (hcover : ∀ x,∃ i,x ∈ K i) (x : X) :
    ∃ S : Label K,x ∈ openSet K S.val := by
  classical
  let S := Finset.univ.filter (fun i => x ∈ K i)
  have hn : S.Nonempty := by
    obtain ⟨i,hi⟩ := hcover x
    exact ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
  refine ⟨⟨S,hn,x,?_⟩,?_⟩
  · intro i hi
    exact (Finset.mem_filter.mp hi).2
  · intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩

/-- The existential witness comes from a true common intersection, not from
a clique test on the pairwise incidence graph. -/
theorem carrier_diameter (K : ι → Set X) (S : Label K) {δ : ℝ}
    (hdiam : ∀ i,∀ x ∈ K i,∀ y ∈ K i,dist x y ≤ δ) :
    ∀ x ∈ carrier K S.val,∀ y ∈ carrier K S.val,dist x y ≤ 2*δ := by
  obtain ⟨z,hz⟩ := S.property.2
  intro x hx y hy
  obtain ⟨i,hi,hxi⟩ := mem_iUnion₂.mp hx
  obtain ⟨j,hj,hyj⟩ := mem_iUnion₂.mp hy
  have hxz := hdiam i x hxi z (hz i hi)
  have hzy := hdiam j z (hz j hj) y hyj
  have ht := dist_triangle x z y
  linarith

/-- Arbitrarily many mixed labels sharing the SAME actual point admit a
single fine block and its preserved parent inside ALL corresponding labels. -/
theorem common_fine_parent (K : ι → Set X) (L : κ → Set X) (parent : κ → ι)
    (hcover : ∀ x,∃ j,x ∈ L j) (hparent : ∀ j,L j ⊆ K (parent j))
    {I J : Type*} (coarse : I → Finset ι) (fine : J → Finset κ) (x : X)
    (hc : ∀ i,x ∈ openSet K (coarse i)) (hf : ∀ j,x ∈ openSet L (fine j)) :
    ∃ q : κ,x ∈ L q ∧ (∀ j,q ∈ fine j) ∧ (∀ i,parent q ∈ coarse i) := by
  obtain ⟨q,hq⟩ := hcover x
  exact ⟨q,hq,fun j => hf j q hq,fun i => hc i (parent q) (hparent q hq)⟩

/-- On compact X the positive labels have a Lebesgue number. The proof never
needs an algorithm deciding which of their open sets are empty. -/
theorem lebesgue_labels [CompactSpace X]
    (K : ι → Set X) (hK : ∀ i,IsClosed (K i)) (hcover : ∀ x,∃ i,x ∈ K i) :
    ∃ η>0,∀ x : X,∃ S : Label K,Metric.ball x η ⊆ openSet K S.val := by
  have hcov : (Set.univ : Set X) ⊆ ⋃ S : Label K,openSet K S.val := by
    intro x _
    obtain ⟨S,hS⟩ := labels_cover K hcover x
    exact mem_iUnion.mpr ⟨S,hS⟩
  obtain ⟨η,hη,h⟩ := lebesgue_number_lemma_of_metric isCompact_univ
    (fun S : Label K => openSet_isOpen K hK S.val) hcov
  exact ⟨η,hη,fun x => h x (mem_univ x)⟩

end RauzyN4.Coface
