import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryExtension
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing

/-!
Research candidate; native elaboration and foundation audit are pending.

Two actual PL disks with the same entire geometric rim admit a PL disk
homeomorphism fixing that rim pointwise.  Gluing it to the identity on
the retained polyhedron produces an actual PL homeomorphism from the
old union to the new union.  No agreement of disk parameters is assumed.

The produced ambient function is a homeomorphism only on the stated
old union.  No ambient homeomorphism, displacement estimate, or small
discarded old disk is claimed.  The whole discarded disk maps into the
actual replacement disk, and the entire retained part stays fixed.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSameRimDiskReplacementMap

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Produce the complete old-to-new PL map from the actual two disk
parameters and their common geometric rim; every retained point is fixed. -/
theorem exists_same_rim_disk_replacement_map
    {P Q F J : Set E} (hP : IsPolyhedron P)
    {q f : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hfJ : f '' stdSimplexBoundary 2 = J)
    (hPQ : P ∩ Q = J) (hPF : P ∩ F = J) :
    ∃ g : E → E, IsPLHomeomorphOn g (P ∪ Q) (P ∪ F) ∧
      EqOn g id P ∧ MapsTo g Q F := by
  have hQ : IsPolyhedron Q := (show IsPLBall 2 Q from ⟨q, hq⟩).isPolyhedron
  have hJ : IsPolyhedron J := by
    rw [← hPQ]
    exact hP.inter hQ
  have hid : IsPLHomeomorphOn (id : E → E)
      (q '' stdSimplexBoundary 2) (f '' stdSimplexBoundary 2) := by
    rw [hqJ, hfJ]
    exact hJ.isPLHomeomorphOn_id
  obtain ⟨r, hr, hrim⟩ :=
    exists_isPLHomeomorphOn_of_stdSimplexBoundary (n := 1) hq hf hid
  have hfix : EqOn r id J := fun x hx => hrim (hqJ.symm.subset hx)
  have hagree : EqOn (id : E → E) r (P ∩ Q) :=
    fun x hx => (hfix (hPQ.subset hx)).symm
  have hsurj : SurjOn (id : E → E) (P ∩ Q) (P ∩ F) := by
    intro y hy
    exact ⟨y, hPQ.symm.subset (hPF.subset hy), rfl⟩
  obtain ⟨g, hg, hgP, hgQ⟩ := exists_isPLHomeomorphOn_union
    hP hQ hP.isPLHomeomorphOn_id hr hagree hsurj
  refine ⟨g, hg, hgP, ?_⟩
  intro x hx
  rw [hgQ hx]
  exact hr.bijOn.mapsTo hx

end RauzyN4.BingSameRimDiskReplacementMap
