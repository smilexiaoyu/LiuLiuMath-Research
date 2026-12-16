import RauzyN4.FrozenCompletionBoundaryApproachGoal
import RauzyN4.ActualCompletionBoundaryComponents

/-! A produced finite family of disjoint open neighborhoods with EXACT traces
on the actual added boundary. No collars or product structures are asserted. -/
noncomputable section
open Set Topology
namespace RauzyN4.FiniteBoundarySeparation
open CompletionGluing CompletionBoundaryCharts CompletionBoundarySurfaceGoal
open CompletionBoundaryDecompositionGoal ActualCompletionBoundarySurface
open ActualCompletionBoundaryComponents
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Finite compact separation, keeping all of the original prescribed sets. -/
theorem finite_compact_separation
    {Y : Type} [TopologicalSpace Y] [T2Space Y] [RegularSpace Y]
    {I : Type} [Finite I] (F : I → Set Y) (hF : ∀ i, IsCompact (F i))
    (hd : Pairwise (fun i j => Disjoint (F i) (F j)))
    (N : Set Y) (hN : IsOpen N) (hFN : ∀ i, F i ⊆ N) :
    ∃ V : I → Set Y,
      (∀ i, IsOpen (V i) ∧ F i ⊆ V i ∧ V i ⊆ N ∧
        V i ∩ (⋃ j, F j) = F i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) := by
  classical
  let other (i : I) : Set Y := ⋃ j, ⋃ (_ : j ≠ i), F j
  have hother (i : I) : IsClosed (other i) :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => (hF j).isClosed
  have hsafe (i : I) : F i ⊆ N ∩ (other i)ᶜ := by
    intro y hy
    refine ⟨hFN i hy,?_⟩
    intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    obtain ⟨hji,hyj⟩ := mem_iUnion.mp hj
    exact Set.disjoint_left.mp (hd hji) hyj hy
  have hw (i : I) : ∃ W : Set Y,
      IsOpen W ∧ F i ⊆ W ∧ closure W ⊆ N ∩ (other i)ᶜ :=
    (hF i).exists_isOpen_closure_subset
      ((hN.inter (hother i).isOpen_compl).mem_nhdsSet.mpr (hsafe i))
  choose W hW hFW hcl using hw
  let blocked (i : I) : Set Y := ⋃ j, ⋃ (_ : j ≠ i), closure (W j)
  let V (i : I) : Set Y := W i ∩ (blocked i)ᶜ
  have hblock (i : I) : IsClosed (blocked i) :=
    isClosed_iUnion_of_finite fun j => isClosed_iUnion_of_finite fun _ => isClosed_closure
  have hFV (i : I) : F i ⊆ V i := by
    intro y hy
    refine ⟨hFW i hy,?_⟩
    intro hm
    obtain ⟨j,hj⟩ := mem_iUnion.mp hm
    obtain ⟨hji,hyj⟩ := mem_iUnion.mp hj
    exact (hcl j hyj).2 (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hji.symm,hy⟩⟩)
  have hVN (i : I) : V i ⊆ N :=
    fun y hy => (hcl i (subset_closure hy.1)).1
  have hpair : Pairwise (fun i j => Disjoint (V i) (V j)) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro y hyi hyj
    exact hyi.2 (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hij.symm,subset_closure hyj.1⟩⟩)
  refine ⟨V,?_,hpair⟩
  intro i
  refine ⟨(hW i).inter (hblock i).isOpen_compl,hFV i,hVN i,?_⟩
  ext y
  constructor
  · intro hy
    obtain ⟨j,hyj⟩ := mem_iUnion.mp hy.2
    by_cases hji : j = i
    · exact hji ▸ hyj
    · exact False.elim (Set.disjoint_left.mp (hpair hji) (hFV j hyj) hy.1)
  · intro hy
    exact ⟨hFV i hy,mem_iUnion.mpr ⟨i,hy⟩⟩

/-- The labels are the actual finite connected components of the produced
surface boundary; every trace is an exact equality, not just containment. -/
theorem actual_boundary_neighborhoods {X : Type} [TopologicalSpace X]
    (c : Completion X) (bc : BoundaryCharts halfInterior c)
    (N : Set c.Carrier) (hN : IsOpen N) (hb : c.coreᶜ ⊆ N) :
    ∃ V : ComponentIndex c → Set c.Carrier,
      (∀ i, IsOpen (V i) ∧ V i ⊆ N ∧ V i ∩ c.coreᶜ = componentImage c i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      c.coreᶜ ⊆ ⋃ i, V i := by
  letI := boundary_components_finite c bc
  obtain ⟨V,hV,hd⟩ := finite_compact_separation (componentImage c)
    (componentImage_compact c bc) (componentImages_disjoint c) N hN
    (fun i => (Set.subset_iUnion (componentImage c) i).trans
      ((componentImages_cover c).subset.trans hb))
  refine ⟨V,?_,hd,?_⟩
  · intro i
    exact ⟨(hV i).1,(hV i).2.2.1,by
      rw [← componentImages_cover c]
      exact (hV i).2.2.2⟩
  · rw [← componentImages_cover c]
    exact iUnion_mono fun i => (hV i).2.1

end RauzyN4.FiniteBoundarySeparation
