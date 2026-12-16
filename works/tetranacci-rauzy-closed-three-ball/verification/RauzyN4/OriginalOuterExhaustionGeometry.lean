import RauzyN4.OriginalOuterSystem
import RauzyN4.OriginalLayerSeparation
import Mathlib.Topology.Compactness.SigmaCompact

/-! The compatible outer-filled system is a genuine compact exhaustion
of each ORIGINAL closed end, in its relative topology.  The same fixed
root window works at every stage.  Only the protected root remains on
the ambient boundary; all other points become interior at the next step. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.OriginalOuterExhaustionGeometry
open SphericalCoreDomains OriginalPLSurfaceCore OriginalSurfaceCoreExhaustion
open OriginalComplementComponents OriginalLayerPolyhedron OriginalRelativeLayerSource
open OriginalClosedSideGeometry OriginalIncompressibleEndSurfaces
open OriginalOuterFilledCore OriginalOuterSystem OriginalLayerSeparation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
variable {hp : p ∉ O} {m : ℕ}

def fixedWindow (d : System O hO p hp m) : Set R3Coordinates :=
  rootWindow (sequence O hO p hp (d.stage 0))

theorem fixedWindow_open (d : System O hO p hp m) : IsOpen (fixedWindow d) :=
  rootWindow_open _

theorem root_in_fixedWindow (d : System O hO p hp m) (i : Index O) :
    rootCoordinates (sequence O hO p hp m) i ⊆ fixedWindow d :=
  rootWindow_contains_root _ _
    (OriginalLayerExhaustion.strict_nested O hO p hp d.stage_zero_after) i

/-- Every stage agrees with the same original closed end on one common,
explicit open neighborhood of the original early root. -/
theorem fixed_root_germ (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    (d.core j i).carrier ∩ fixedWindow d =
      endCoordinates (sequence O hO p hp m) i ∩ fixedWindow d := by
  apply coordinate_expansion_fixed_window _ _ i _ (d.core j i).inside
  intro x hx
  exact d.contains j i (OriginalLayerExhaustion.layer_mono_later O hO p hp m
    (d.stage_strict.monotone (Nat.zero_le j)) i hx)

theorem away_root_inside_next (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    (d.core j i).carrier \ rootCoordinates (sequence O hO p hp m) i ⊆
      interior (d.core (j + 1) i).carrier :=
  enlargements_away_root_strict _ _ _
    (OriginalLayerExhaustion.strict_nested O hO p hp (d.support_before_next j)) i
    _ _ ((d.step j).support i) (d.contains (j + 1) i)

theorem coordinate_relative_nested (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    (Subtype.val : endCoordinates (sequence O hO p hp m) i → R3Coordinates) ⁻¹'
      (d.core j i).carrier ⊆
    interior ((Subtype.val : endCoordinates (sequence O hO p hp m) i → R3Coordinates) ⁻¹'
      (d.core (j + 1) i).carrier) := by
  apply relative_interior_of_root_window _ _ _
    (rootCoordinates (sequence O hO p hp m) i) (fixedWindow d)
    (root_in_fixedWindow d i) (fixedWindow_open d) (away_root_inside_next d j i)
  exact (fixed_root_germ d (j + 1) i).symm.subset.trans inter_subset_left

theorem original_away_root_inside_next (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    d.original j i \ surface (sequence O hO p hp m) i ⊆ interior (d.original (j + 1) i) := by
  rintro x ⟨⟨y, hy, rfl⟩, hroot⟩
  have hn : y ∉ rootCoordinates (sequence O hO p hp m) i :=
    fun h => hroot ⟨y, h, rfl⟩
  have hyi := away_root_inside_next d j i ⟨hy, hn⟩
  have hopen : IsOpen (coordinateChart p '' interior (d.core (j + 1) i).carrier) :=
    (coordinateChart_open p).isOpenMap _ isOpen_interior
  exact interior_maximal (image_mono interior_subset) hopen ⟨y, hyi, rfl⟩

def originalWindow (d : System O hO p hp m) : Set SphereThree :=
  coordinateChart p '' fixedWindow d

theorem originalWindow_open (d : System O hO p hp m) : IsOpen (originalWindow d) :=
  (coordinateChart_open p).isOpenMap _ (fixedWindow_open d)

theorem original_root_in_window (d : System O hO p hp m) (i : Index O) :
    surface (sequence O hO p hp m) i ⊆ originalWindow d := by
  rintro x ⟨y, hy, rfl⟩
  exact ⟨y, root_in_fixedWindow d i hy, rfl⟩

theorem original_window_in_core (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    closedEndBranch (sequence O hO p hp m) i ∩ originalWindow d ⊆ d.original j i := by
  rintro x ⟨he, y, hy, rfl⟩
  exact ⟨y, ((fixed_root_germ d j i).symm.subset ⟨he, hy⟩).1, rfl⟩

theorem original_fixed_root_germ (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    d.original j i ∩ originalWindow d =
      closedEndBranch (sequence O hO p hp m) i ∩ originalWindow d := by
  apply Subset.antisymm
  · exact inter_subset_inter_left _ (original_inside _ i (d.core j i))
  · intro x hx
    exact ⟨original_window_in_core d j i hx, hx.2⟩

/-- The full original carrier, including its early root, is interior
to the next carrier in the topology of the same ORIGINAL closed end. -/
theorem original_relative_nested (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    (Subtype.val : closedEndBranch (sequence O hO p hp m) i → SphereThree) ⁻¹'
      d.original j i ⊆
    interior ((Subtype.val : closedEndBranch (sequence O hO p hp m) i → SphereThree) ⁻¹'
      d.original (j + 1) i) :=
  relative_interior_of_root_window _ _ _ (surface (sequence O hO p hp m) i) (originalWindow d)
    (original_root_in_window d i) (originalWindow_open d)
    (original_away_root_inside_next d j i) (original_window_in_core d (j + 1) i)

theorem compact_relative_carrier {X : Type*} [TopologicalSpace X]
    (E A : Set X) (hA : IsCompact A) (hAE : A ⊆ E) :
    IsCompact ((Subtype.val : E → X) ⁻¹' A) := by
  letI : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let f : A → E := fun x => ⟨x.val, hAE x.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  have he : range f = (Subtype.val : E → X) ⁻¹' A := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact y.property
    · intro hx
      exact ⟨⟨x.val, hx⟩, rfl⟩
  rw [← he]
  exact isCompact_range hf

theorem original_isCompact (d : System O hO p hp m) (j : ℕ) (i : Index O) :
    IsCompact (d.original j i) :=
  (isPolyhedron_space (d.core j i).complex).isCompact.image (coordinateChart_open p).continuous

/-- A standard mathlib compact exhaustion of the literal original closed
end. Every set is exactly the constructed core, in the original subtype. -/
def originalCompactExhaustion (d : System O hO p hp m) (i : Index O) :
    CompactExhaustion (closedEndBranch (sequence O hO p hp m) i) where
  toFun j := (Subtype.val : closedEndBranch (sequence O hO p hp m) i → SphereThree) ⁻¹'
    d.original j i
  isCompact' j := compact_relative_carrier _ _ (original_isCompact d j i)
    (original_inside _ i (d.core j i))
  subset_interior_succ' j := original_relative_nested d j i
  iUnion_eq' := by
    ext x
    simp only [mem_iUnion, mem_preimage, mem_univ, iff_true]
    exact mem_iUnion.mp ((d.original_union i).symm.subset x.property)

theorem originalCompactExhaustion_literal (d : System O hO p hp m) (i : Index O) (j : ℕ) :
    originalCompactExhaustion d i j =
      (Subtype.val : closedEndBranch (sequence O hO p hp m) i → SphereThree) ⁻¹'
        (coordinateChart p '' (d.core j i).carrier) := rfl

end RauzyN4.OriginalOuterExhaustionGeometry
