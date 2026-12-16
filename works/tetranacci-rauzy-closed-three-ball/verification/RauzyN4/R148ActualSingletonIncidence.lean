import RauzyN4.PerimeterSeams
import RauzyN4.R148ExteriorSingletonStars

/-!
Exact incidence of the six frozen singleton points with the actual A3
lattice tiling.  Archive labels are converted by `toNative` before any
geometric assertion.  No assertion about non-A3 observers is needed.
-/
noncomputable section
namespace RauzyN4.R148ActualSingletonIncidence
set_option autoImplicit false
set_option maxHeartbeats 12000000
set_option maxRecDepth 100000

open R148CarryCoordinates R148ExteriorSingletonStars

/-- The six actual tile labels in one frozen complete singleton star. -/
def nativeStar (s : Fin 6) : Finset Z4 :=
  (starMembers s).image toNative

/-- The genuine common point singled out by the balanced contact. -/
def singletonPoint (s : Fin 6) : R4 :=
  balancedPoint (toNative (singletonRoot s))

/-- Incidence always means incidence in the A3 lattice tiling. -/
def actualIncident (x : R4) (q : Z4) : Prop :=
  IsA3 q ∧ x ∈ translatedTile q

/-- Six exact finite set equalities, checked in the kernel. -/
theorem nativeStar_eq_periodicStar (s : Fin 6) :
    nativeStar s = periodicStar (positiveMask (toNative (singletonRoot s))) := by
  fin_cases s <;> decide +kernel

theorem singletonRoot_native_range :
    (Finset.univ.image (fun s : Fin 6 => toNative (singletonRoot s))) =
      sixBalanced := by
  decide +kernel

theorem nativeStar_a3 {s : Fin 6} {q : Z4} (hq : q ∈ nativeStar s) :
    IsA3 q := by
  rw [nativeStar_eq_periodicStar] at hq
  exact periodicStar_a3 _ q hq

theorem nativeStar_mem_iff (s : Fin 6) (q : Z4) :
    q ∈ nativeStar s ↔ ∃ i : Fin 6, toNative (starLabel s i) = q := by
  simp only [nativeStar, starMembers, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨a, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨starLabel s i, ⟨i, rfl⟩, h⟩

/-- Complete real tile incidence, with precisely the lattice hypothesis
required by the established periodic-star classification. -/
theorem singletonPoint_mem_tile_iff (s : Fin 6) {q : Z4} (hq : IsA3 q) :
    singletonPoint s ∈ translatedTile q ↔ q ∈ nativeStar s := by
  rw [nativeStar_eq_periodicStar]
  exact periodicPoint_tile_iff
    (balanced_mask_nontrivial (singletonRoot_native_balanced s)) hq

theorem singletonPoint_actual_incident_iff (s : Fin 6) (q : Z4) :
    actualIncident (singletonPoint s) q ↔ q ∈ nativeStar s := by
  constructor
  · rintro ⟨hq, hx⟩
    exact (singletonPoint_mem_tile_iff s hq).mp hx
  · intro hq
    exact ⟨nativeStar_a3 hq, (singletonPoint_mem_tile_iff s (nativeStar_a3 hq)).mpr hq⟩

theorem singletonPoint_complete_incidence (s : Fin 6) :
    {q | actualIncident (singletonPoint s) q} = (nativeStar s : Set Z4) := by
  ext q
  exact singletonPoint_actual_incident_iff s q

end RauzyN4.R148ActualSingletonIncidence
