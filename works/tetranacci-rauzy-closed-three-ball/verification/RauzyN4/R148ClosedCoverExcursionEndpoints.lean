import RauzyN4.OriginalStoppingCylinders
import Mathlib.Topology.Path
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.IntermediateValue

/-!
The first, complete-parameter step of the written closed-cover E1 proof.

For an actual path in A union B, the closure of every excursion outside A
stays in closed B.  If a genuine excursion component is the open interval
(a,b), maximal connectedness forces BOTH endpoints into A intersection B.
The final theorem specializes this to a whole original stopping cell and a
literal old set.  No simple connectivity, ANR, ULC, path-segmentation or
filling certificate is a caller input.  Finite segmentation and local
open-side zero maps are not asserted here.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ClosedCoverExcursionEndpoints

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

variable {X : Type*} [TopologicalSpace X] {x y : X}

private theorem excursion_closure_in_second
    (γ : Path x y) (A B : Set X) (hB : IsClosed B)
    (hcover : ∀ t : unitInterval, γ t ∈ A ∪ B) :
    closure ((γ ⁻¹' A)ᶜ) ⊆ γ ⁻¹' B := by
  apply closure_minimal _ (hB.preimage γ.continuous)
  intro t ht
  exact (hcover t).resolve_left ht

/-- Every parameter of the entire CLOSED excursion interval is in B;
endpoints are included by continuity and closedness, not sampled. -/
theorem closed_cover_full_excursion_interval
    (γ : Path x y) (A B : Set X) (hB : IsClosed B)
    (hcover : ∀ t : unitInterval, γ t ∈ A ∪ B)
    (a b : unitInterval) (hab : a < b)
    (hout : ∀ t ∈ Ioo a b, γ t ∉ A) :
    ∀ t ∈ Icc a b, γ t ∈ B := by
  have hsub : Ioo a b ⊆ (γ ⁻¹' A)ᶜ := hout
  have hclosed := (closure_mono hsub).trans
    (excursion_closure_in_second γ A B hB hcover)
  rw [closure_Ioo hab.ne] at hclosed
  exact hclosed

/-- Every frontier parameter of the whole excursion domain maps to the
actual closed intersection A intersection B. -/
theorem closed_cover_excursion_frontier
    (γ : Path x y) (A B : Set X) (hA : IsClosed A) (hB : IsClosed B)
    (hcover : ∀ t : unitInterval, γ t ∈ A ∪ B) :
    ∀ t ∈ frontier ((γ ⁻¹' A)ᶜ), γ t ∈ A ∩ B := by
  intro t ht
  have hpre : IsClosed (γ ⁻¹' A) := hA.preimage γ.continuous
  have hfirst : t ∈ closure (γ ⁻¹' A) :=
    frontier_subset_closure (by simpa only [frontier_compl] using ht)
  refine ⟨?_, excursion_closure_in_second γ A B hB hcover
    (frontier_subset_closure ht)⟩
  change t ∈ γ ⁻¹' A
  rwa [hpre.closure_eq] at hfirst

/-- A maximal genuine open-interval excursion has its two exact endpoints
in A intersection B and its complete closed parameter interval in B. -/
theorem closed_cover_excursion_component_endpoints
    (γ : Path x y) (A B : Set X) (hB : IsClosed B)
    (hcover : ∀ t : unitInterval, γ t ∈ A ∪ B)
    (a b z : unitInterval) (hab : a < b) (hz : γ z ∉ A)
    (hcomponent : connectedComponentIn ((γ ⁻¹' A)ᶜ) z = Ioo a b) :
    γ a ∈ A ∩ B ∧ γ b ∈ A ∩ B ∧
      ∀ t ∈ Icc a b, γ t ∈ B := by
  let O : Set unitInterval := (γ ⁻¹' A)ᶜ
  have hzO : z ∈ O := hz
  have hcomp : connectedComponentIn O z = Ioo a b := hcomponent
  have hzab : z ∈ Ioo a b := hcomp ▸ mem_connectedComponentIn hzO
  have hout : ∀ t ∈ Ioo a b, γ t ∉ A := by
    intro t ht
    exact connectedComponentIn_subset O z (hcomp.symm ▸ ht)
  have haA : γ a ∈ A := by
    by_contra ha
    have hsub : Ico a b ⊆ O := by
      intro t ht
      by_cases hta : t = a
      · subst t
        exact ha
      · exact hout t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
    have hmax : Ico a b ⊆ connectedComponentIn O z :=
      isPreconnected_Ico.subset_connectedComponentIn ⟨hzab.1.le, hzab.2⟩ hsub
    have hh : a ∈ Ioo a b := hcomp ▸ hmax ⟨le_rfl, hab⟩
    exact (lt_irrefl a) hh.1
  have hbA : γ b ∈ A := by
    by_contra hb
    have hsub : Ioc a b ⊆ O := by
      intro t ht
      by_cases htb : t = b
      · subst t
        exact hb
      · exact hout t ⟨ht.1, lt_of_le_of_ne ht.2 htb⟩
    have hmax : Ioc a b ⊆ connectedComponentIn O z :=
      isPreconnected_Ioc.subset_connectedComponentIn ⟨hzab.1, hzab.2.le⟩ hsub
    have hh : b ∈ Ioo a b := hcomp ▸ hmax ⟨hab, le_rfl⟩
    exact (lt_irrefl b) hh.2
  have hall := closed_cover_full_excursion_interval γ A B hB hcover a b hab hout
  exact ⟨⟨haA, hall a ⟨le_rfl, hab.le⟩⟩,
    ⟨hbA, hall b ⟨hab.le, le_rfl⟩⟩, hall⟩

/-- Literal specialization to an original complete stopping cell and the
actual old set P.  The path carries membership in their whole union; no
sampled cover or caller closed-cell certificate is used. -/
theorem actual_stopping_cell_excursion_component_endpoints
    (blocks : OriginalStopping.Blocks) (P : Set stablePlane)
    (x y : ↥(P ∪ OriginalStopping.planeCell blocks)) (γ : Path x y)
    (a b z : unitInterval) (hab : a < b)
    (hz : (γ z : stablePlane) ∉ P)
    (hcomponent : connectedComponentIn
      (((fun t : unitInterval => (γ t : stablePlane)) ⁻¹' P)ᶜ) z = Ioo a b) :
    (γ a : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
    (γ b : stablePlane) ∈ P ∩ OriginalStopping.planeCell blocks ∧
      ∀ t ∈ Icc a b, (γ t : stablePlane) ∈ OriginalStopping.planeCell blocks := by
  have hB : IsClosed (OriginalStopping.planeCell blocks) := by
    rw [← OriginalStopping.planeCell_regular_closed blocks]
    exact isClosed_closure
  let γ' : Path (x : stablePlane) (y : stablePlane) :=
    γ.map continuous_subtype_val
  exact closed_cover_excursion_component_endpoints γ' P
    (OriginalStopping.planeCell blocks) hB (fun t => (γ t).property)
    a b z hab hz hcomponent

end RauzyN4.R148ClosedCoverExcursionEndpoints
