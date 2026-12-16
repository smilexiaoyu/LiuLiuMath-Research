import RauzyN4.R148HomologicalPathIntersection
import RauzyN4.R148BoundaryAbsoluteHomology
import RauzyN4.R148BoundaryOpenPunctureH0

/-! Actual routing around finitely many disjoint complete closed obstacles.
No disk chart, collar, or planar embedding is used. The genuine H0/MV
intersection theorem retains the actual paths and original open sets. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148FiniteClosedObstacleRouting
open R148HomologicalPathIntersection R148BoundaryAbsoluteHomology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {X : Type} [TopologicalSpace X] [LocallyPathConnectedSpace X]
variable {ι : Type*}

def obstacles (K : ι → Set X) (s : Finset ι) : Set X := ⋃ i ∈ s, K i

@[simp] theorem obstacles_empty (K : ι → Set X) : obstacles K ∅ = ∅ := by
  simp [obstacles]

@[simp] theorem obstacles_insert [DecidableEq ι] (K : ι → Set X)
    (i : ι) (s : Finset ι) : obstacles K (insert i s) = K i ∪ obstacles K s := by
  simp [obstacles]

theorem obstacles_closed (K : ι → Set X) (s : Finset ι)
    (hK : ∀ i ∈ s, IsClosed (K i)) : IsClosed (obstacles K s) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [obstacles_insert]
    exact (hK i (Finset.mem_insert_self _ _)).union
      (ih (fun j hj => hK j (Finset.mem_insert_of_mem hj)))

/-- Removing complete compact cells is not inferred from removing their
centers. Pairwise disjointness supplies the actual two-open-set cover at each step. -/
theorem avoiding_finite_closed_obstacles
    (hH : Subsingleton (integralSingularHomology 1 X))
    (V : Set X) (hV : IsOpen V) (hVc : IsPathConnected V)
    (K : ι → Set X) (s : Finset ι)
    (hK : ∀ i ∈ s, IsClosed (K i))
    (hKV : ∀ i ∈ s, K i ⊆ V)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j))
    (hcomp : ∀ i ∈ s, IsPathConnected (K i)ᶜ)
    (a b : X) (ha : a ∈ V \ obstacles K s) (hb : b ∈ V \ obstacles K s) :
    JoinedIn (V \ obstacles K s) a b := by
  classical
  have aux : ∀ (s : Finset ι),
      (∀ i ∈ s, IsClosed (K i)) → (∀ i ∈ s, K i ⊆ V) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j)) →
      (∀ i ∈ s, IsPathConnected (K i)ᶜ) →
      ∀ a b, a ∈ V \ obstacles K s → b ∈ V \ obstacles K s →
        JoinedIn (V \ obstacles K s) a b := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _ _ _ _ a b ha hb
      simpa using hVc.joinedIn a ha.1 b hb.1
    | @insert i s hi ih =>
      intro hK hKV hdis hcomp a b ha hb
      have hclosed : IsClosed (obstacles K s) :=
        obstacles_closed K s (fun j hj => hK j (Finset.mem_insert_of_mem hj))
      let P := V \ obstacles K s
      have hP : IsOpen P := hV.sdiff hclosed
      have hiK : IsClosed (K i) := hK i (Finset.mem_insert_self _ _)
      have hsub : K i ⊆ P := by
        intro x hx
        refine ⟨hKV i (Finset.mem_insert_self _ _) hx, ?_⟩
        intro hs
        obtain ⟨j,hj,hxj⟩ := mem_iUnion₂.mp hs
        have hne : i ≠ j := fun he => hi (he.symm ▸ hj)
        exact disjoint_left.mp (hdis i (Finset.mem_insert_self _ _)
          j (Finset.mem_insert_of_mem hj) hne) hx hxj
      have hcover (x : X) : x ∈ P ∨ x ∈ (K i)ᶜ := by
        by_cases hx : x ∈ K i
        · exact Or.inl (hsub hx)
        · exact Or.inr hx
      have haP : a ∈ P := ⟨ha.1, fun hs => ha.2
        ((obstacles_insert K i s).symm ▸ Or.inr hs)⟩
      have hbP : b ∈ P := ⟨hb.1, fun hs => hb.2
        ((obstacles_insert K i s).symm ▸ Or.inr hs)⟩
      have haI : a ∈ (K i)ᶜ := fun hx => ha.2
        ((obstacles_insert K i s).symm ▸ Or.inl hx)
      have hbI : b ∈ (K i)ᶜ := fun hx => hb.2
        ((obstacles_insert K i s).symm ▸ Or.inl hx)
      have hp := ih (fun j hj => hK j (Finset.mem_insert_of_mem hj))
        (fun j hj => hKV j (Finset.mem_insert_of_mem hj))
        (fun j hj k hk hne => hdis j (Finset.mem_insert_of_mem hj)
          k (Finset.mem_insert_of_mem hk) hne)
        (fun j hj => hcomp j (Finset.mem_insert_of_mem hj)) a b haP hbP
      have hq := (hcomp i (Finset.mem_insert_self _ _)).joinedIn a haI b hbI
      have h := joinedIn_inter_of_H1_zero P (K i)ᶜ hP hiK.isOpen_compl hcover hH
        haP hbP haI hbI hp hq
      apply h.mono
      intro x hx
      refine ⟨hx.1.1, ?_⟩
      rw [obstacles_insert]
      exact fun hm => hm.elim hx.2 hx.1.2
  exact aux s hK hKV hdis hcomp a b ha hb

/-- Instantiated on the unchanged whole original boundary, not a reference sphere. -/
theorem original_avoiding_finite_closed_cells
    (V : Set BoundarySpace) (hV : IsOpen V) (hVc : IsPathConnected V)
    (K : ι → Set BoundarySpace) (s : Finset ι)
    (hK : ∀ i ∈ s, IsClosed (K i)) (hKV : ∀ i ∈ s, K i ⊆ V)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (K i) (K j))
    (hcomp : ∀ i ∈ s, IsPathConnected (K i)ᶜ)
    (a b : BoundarySpace) (ha : a ∈ V \ obstacles K s)
    (hb : b ∈ V \ obstacles K s) : JoinedIn (V \ obstacles K s) a b := by
  letI := boundarySpace_locallyPathConnectedSpace
  have hH : Subsingleton (integralSingularHomology 1 BoundarySpace) :=
    ModuleCat.subsingleton_of_isZero
      (boundaryIntegerH1IsZero.of_iso (integerCoefficientIso 1 BoundarySpace))
  exact avoiding_finite_closed_obstacles hH V hV hVc K s hK hKV hdis hcomp a b ha hb

end RauzyN4.R148FiniteClosedObstacleRouting
