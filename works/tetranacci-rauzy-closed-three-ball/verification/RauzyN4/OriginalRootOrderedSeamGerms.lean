import RauzyN4.OriginalRootRecurrentOrderedSeams
import RauzyN4.OriginalMarkedSeamPunctures

/-! Actual marked-open germ and local-homology transport to the 58 ordered
carrier representatives. Fifty are linear seam orders and eight cyclic;
these are occurrence representatives, NOT 58 distinct topological germs.
The proper punctured intersections are computed without presupposing that
any individual punctured member is acyclic or a manifold sector. -/
noncomputable section
open Set CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
open Coloured.Common Coloured.Common.Cofaces Coloured.Common.Cofaces.Faces
open Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000

variable (D : Plan) (hd : D.Checks)
variable {r : Fin 12} {n : ℕ} {x : rootContact r}
  (P : Position r n x) (he : P.index = D.row.id)

def Plan.modelOpen : Set (carrier D.row.value.members) :=
  D.carrierChart P he ⁻¹' rootEnvelopeOpen r n x

theorem Plan.modelOpen_isOpen : IsOpen (D.modelOpen P he) :=
  (rootEnvelopeOpen_isOpen r n x).preimage (D.carrierChart P he).continuous

theorem Plan.point_in_modelOpen : D.point hd ∈ D.modelOpen P he := by
  have hh := D.carrierChart_marker hd P he
  exact (congrArg (fun z : rootGermEnvelope r n x =>
    z.val ∈ rootGermOpen r n x) hh).mpr (rootGermOpen_self r n x)

def Plan.openChart : D.modelOpen P he ≃ₜ rootGermOpen r n x :=
  ((D.carrierChart P he).subtype (fun _ => Iff.rfl)).trans
    (rootOpenFromEnvelope r n x)

theorem Plan.openChart_marker :
    D.openChart P he ⟨D.point hd,D.point_in_modelOpen hd P he⟩ =
      ⟨x,rootGermOpen_self r n x⟩ := by
  apply Subtype.ext
  exact congrArg (fun z : rootGermEnvelope r n x => z.val) (D.carrierChart_marker hd P he)

def Plan.originalLocalHomologyIso (d : ℕ) :
    OriginalIntegralHomology.rootLocalHomology r x d ≅ integralLocalHomology d (D.point hd) := by
  have hrow : Table.row P.index = D.row.value := he ▸ D.row.binding
  let e : K P.index ≃ₜ carrier D.row.value.members :=
    Homeomorph.setCongr (congrArg (fun R : Row => carrier R.members) hrow)
  have hpoint : e P.normalizedPoint = D.point hd :=
    Subtype.ext (D.normalized_marker hd P he)
  have J := P.originalLocalHomologyIso d ≪≫
    integralLocalHomologyHomeomorphIso d e P.normalizedPoint
  rw [hpoint] at J
  exact J

theorem original_high_hit_ordered_pointed_germ (r : Fin 12) (x : rootContact r)
    (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ D : Plan, ∃ hD : D ∈ plans,
      ∃ U : Set (rootContact r), ∃ V : Set (carrier D.row.value.members),
        ∃ hx : x ∈ U, ∃ hq : D.point (all_plans_checked D hD) ∈ V,
          IsOpen U ∧ IsOpen V ∧ ∃ e : V ≃ₜ U,
            e ⟨D.point (all_plans_checked D hD),hq⟩ = ⟨x,hx⟩ := by
  obtain ⟨k,D,hD,P,he⟩ := original_high_hit_ordered_position r x n h
  have hd := all_plans_checked D hD
  exact ⟨D,hD,rootGermOpen r (n+4+k.val) x,D.modelOpen P he,
    rootGermOpen_self r (n+4+k.val) x,D.point_in_modelOpen hd P he,
    rootGermOpen_isOpen r (n+4+k.val) x,D.modelOpen_isOpen P he,
    D.openChart P he,D.openChart_marker hd P he⟩

theorem original_high_hit_ordered_local_homology (r : Fin 12) (x : rootContact r)
    (n : ℕ) (h : 3 ≤ (rootHitSet r n x).card) :
    ∃ D : Plan, ∃ hD : D ∈ plans, ∀ d : ℕ,
      Nonempty (OriginalIntegralHomology.rootLocalHomology r x d ≅
        integralLocalHomology d (D.point (all_plans_checked D hD))) := by
  obtain ⟨k,D,hD,P,he⟩ := original_high_hit_ordered_position r x n h
  exact ⟨D,hD,fun d => ⟨D.originalLocalHomologyIso (all_plans_checked D hD) P he d⟩⟩

end RauzyN4.PunctureGeometry.CompleteHitTower.SeamOrder
