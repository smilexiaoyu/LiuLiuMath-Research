import RauzyN4.BoundaryGlobalPaths
import Mathlib.Topology.Compactness.LocallyCompact

/-! Compact connected hulls inside an actual open path-connected region.
Unlike the older Euclidean closed-ball construction, the small carriers here
are closures of path-connected open neighborhoods. No manifold is assumed. -/
noncomputable section
open Set Topology Filter
namespace RauzyN4.R148CompactConnectedHull
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [LocallyPathConnectedSpace X]

theorem exists_small_connected_closure {W : Set X} (hW : IsOpen W)
    (x : X) (hx : x ∈ W) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsPathConnected V ∧
      IsCompact (closure V) ∧ closure V ⊆ W := by
  obtain ⟨L,hL,hxL,hLW⟩ := exists_compact_between isCompact_singleton hW
    (singleton_subset_iff.mpr hx)
  obtain ⟨V,⟨hV,hxV,hVc⟩,hVL⟩ := (isOpen_isPathConnected_basis x).mem_iff.mp
    (isOpen_interior.mem_nhds (hxL (mem_singleton x)))
  exact ⟨V,hV,hxV,hVc,isClosed_closure.isCompact,
    (closure_minimal (hVL.trans interior_subset) hL.isClosed).trans hLW⟩

/-- The complete compact set D and every chosen connecting path remain in W. -/
theorem exists_connected_hull {W D : Set X} (hW : IsOpen W)
    (hpath : IsPathConnected W) (hD : IsCompact D) (hDW : D ⊆ W)
    {a : X} (ha : a ∈ W) :
    ∃ Q : Set X, IsCompact Q ∧ IsConnected Q ∧ D ⊆ Q ∧ a ∈ Q ∧ Q ⊆ W := by
  classical
  have hn (x : D) := exists_small_connected_closure hW x.val (hDW x.property)
  choose N hNo hxN hNc hNk hNW using hn
  have hp (x : D) : ∃ γ : Path a x.val, ∀ t, γ t ∈ W :=
    hpath.joinedIn a ha x.val (hDW x.property)
  choose γ hγ using hp
  let K (x : D) : Set X := closure (N x) ∪ range (γ x)
  have hk (x : D) : IsCompact (K x) :=
    (hNk x).union (isCompact_range (γ x).continuous)
  have hc (x : D) : IsConnected (K x) :=
    (hNc x).isConnected.closure.union
      ⟨x.val,subset_closure (hxN x),1,(γ x).target⟩
      (isConnected_range (γ x).continuous)
  have hka (x : D) : a ∈ K x := Or.inr ⟨0,(γ x).source⟩
  have hkw (x : D) : K x ⊆ W := by
    rintro y (hy | ⟨t,rfl⟩)
    · exact hNW x hy
    · exact hγ x t
  have hcov : D ⊆ ⋃ x : D, N x := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,hxN ⟨x,hx⟩⟩
  obtain ⟨S,hS⟩ := hD.elim_finite_subcover N hNo hcov
  have hconn (T : Finset D) : IsConnected ({a} ∪ ⋃ x ∈ T, K x) := by
    induction T using Finset.induction_on with
    | empty => simpa using isConnected_singleton (x := a)
    | @insert x T hx ih =>
      have he : ({a} ∪ ⋃ y ∈ insert x T, K y) = ({a} ∪ ⋃ y ∈ T, K y) ∪ K x := by
        ext y
        simp only [mem_union,mem_iUnion,Finset.mem_insert]
        aesop
      rw [he]
      exact ih.union ⟨a,Or.inl rfl,hka x⟩ (hc x)
  refine ⟨{a} ∪ ⋃ x ∈ S, K x,
    isCompact_singleton.union (S.isCompact_biUnion (fun x _ => hk x)),
    hconn S,?_,Or.inl rfl,?_⟩
  · intro x hx
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hS hx)
    exact Or.inr (mem_iUnion₂.mpr ⟨y,hy,Or.inl (subset_closure hxy)⟩)
  · rintro x (rfl | hx)
    · exact ha
    · obtain ⟨y,_,hy⟩ := mem_iUnion₂.mp hx
      exact hkw y hy

end RauzyN4.R148CompactConnectedHull
