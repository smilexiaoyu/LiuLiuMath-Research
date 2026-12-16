import RauzyN4.RootBoundary
import RauzyN4.PeriodicGeometry

/-! Exact original root-contact nerve. The finite table certifies nonemptiness,
not the disk/arc homeomorphism types of the intersections. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def rootAt : Fin 12 → Z4 := ![![-1,0,0,1],![-1,0,1,0],![-1,1,0,0],![0,-1,0,1],![0,-1,1,0],![0,0,-1,1],![0,0,1,-1],![0,1,-1,0],![0,1,0,-1],![1,-1,0,0],![1,0,-1,0],![1,0,0,-1]]

theorem rootAt_mem (i : Fin 12) : rootAt i ∈ twelveRoots := by revert i; decide

theorem rootAt_injective : Function.Injective rootAt := by decide

theorem rootAt_range : Finset.univ.image rootAt=twelveRoots := by decide

def rootFamily (U : Finset (Fin 12)) : Finset Z4 := insert 0 (U.image rootAt)

def rootJointSet (U : Finset (Fin 12)) : Set R4 := jointSet (rootFamily U)

theorem rootFamily_zero (U : Finset (Fin 12)) : (0 : Z4) ∈ rootFamily U := by simp [rootFamily]

theorem rootFamily_a3 (U : Finset (Fin 12)) : ∀ q ∈ rootFamily U,IsA3 q := by
  intro q hq
  rcases Finset.mem_insert.mp hq with rfl|hq
  · decide
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem i))).1

theorem rootFamily_nontrivial {U : Finset (Fin 12)} (hU : U.Nonempty) : (rootFamily U).Nontrivial := by
  obtain ⟨i,hi⟩ := hU
  refine ⟨0,rootFamily_zero U,rootAt i,?_,?_⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩)
  · exact (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem i))).2.symm

def rootIndices (a : Fin 4 → Bool) : Finset (Fin 12) :=
  Finset.univ.filter (fun i => rootAt i ∈ periodicStar a)

def allowedRootFamilies : Finset (Finset (Fin 12)) :=
  (nontrivialPeriods.biUnion (fun a => (rootIndices a).powerset)).erase ∅

theorem allowedRootFamilies_card : allowedRootFamilies.card=86 := by decide

theorem root_family_card_distribution :
    (allowedRootFamilies.filter (fun U => U.card=1)).card=12 ∧
    (allowedRootFamilies.filter (fun U => U.card=2)).card=36 ∧
    (allowedRootFamilies.filter (fun U => U.card=3)).card=32 ∧
    (allowedRootFamilies.filter (fun U => U.card=4)).card=6 := by decide

/-- Complete finite incidence for all twelve original root contacts. -/
theorem root_joint_nonempty_iff {U : Finset (Fin 12)} (hU : U.Nonempty) :
    (rootJointSet U).Nonempty ↔ U ∈ allowedRootFamilies := by
  constructor
  · intro hN
    obtain ⟨a,ha,hsub,_⟩ := normalized_family_has_star (rootFamily_zero U) (rootFamily_a3 U)
      hN (rootFamily_nontrivial hU)
    apply Finset.mem_erase.mpr
    refine ⟨hU.ne_empty,Finset.mem_biUnion.mpr ⟨a,ha,?_⟩⟩
    apply Finset.mem_powerset.mpr
    intro i hi
    simp only [rootIndices,Finset.mem_filter,Finset.mem_univ,true_and]
    exact hsub (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  · intro hgood
    obtain ⟨a,ha,hs⟩ := Finset.mem_biUnion.mp (Finset.mem_erase.mp hgood).2
    have hsub := Finset.mem_powerset.mp hs
    refine ⟨periodicPoint a,?_⟩
    intro q hq
    apply periodicStar_common_point a (Finset.mem_filter.mp ha).2.2
    rcases Finset.mem_insert.mp hq with rfl|hq
    · exact periodicStar_zero a
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_filter.mp (hsub hi)).2

theorem nontrivial_period_has_other_tile : ∀ a : Fin 4 → Bool,a ∈ nontrivialPeriods →
    ∃ q ∈ periodicStar a,q ≠ 0 := by decide

/-- All fourteen distinct periodic witnesses lie on the actual relative
boundary of the original tile; not merely on a plotted approximant. -/
theorem periodicPoint_on_frontier {a : Fin 4 → Bool} (ha : a ∈ nontrivialPeriods) :
    (⟨periodicPoint a,periodicPoint_mem_plane a⟩ : stablePlane) ∈ frontier (planeTranslate 0) := by
  have hz := (Finset.mem_filter.mp ha).2.2
  obtain ⟨q,hq,hn⟩ := nontrivial_period_has_other_tile a ha
  have hm := periodicStar_common_point a hz q hq
  have ha3 := periodicStar_a3 a q hq
  rw [frontier,(planeTranslate_isClosed 0).closure_eq]
  refine ⟨?_,?_⟩
  · change periodicPoint a ∈ translatedTile 0
    rw [translatedTile_zero]
    exact periodicPoint_mem_tile a hz
  · intro hi
    have hh := original_translates_avoid_interior ha3 (show IsA3 0 by decide) hn
    exact Set.disjoint_left.mp hh hm hi

end RauzyN4
