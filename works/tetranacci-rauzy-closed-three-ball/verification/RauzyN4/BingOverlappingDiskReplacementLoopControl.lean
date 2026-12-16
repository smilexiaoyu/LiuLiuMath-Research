import RauzyN4.BingSameRimDiskReplacementMap
import RauzyN4.BingDiskAttachmentLoopReduction

/-!
Research candidate; native elaboration and foundation audit are pending.

Actual disk replacement preserves relative free-loop control on every
open inner domain containing the whole replacement disk.  The outer
domain need only contain the inner one.  A loop is assumed null only in
that stated ambient outer domain; the old sphere's stated control then
supplies its old-sphere nullhomotopy.  The actual same-rim map sends that
filling to the new sphere while fixing the retained representative.

For a finite sequence of surgeries with all new disks in one fixed U,
one may use inner V union U and outer W union U.  Repeating surgeries
does not enlarge those sets again.  This theorem itself makes no claim
that arbitrary different work domains form a compatible finite cover.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingOverlappingDiskReplacementLoopControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Preserve the old inner-to-outer free-loop reflection through an
actual same-rim disk replacement whose complete new disk is in the
open inner domain.  Both domains and all literal inclusion maps remain
the same. -/
theorem free_loop_control_survives_same_rim_disk_replacement
    {P Q F J A B : Set E} (hP : IsPolyhedron P)
    {q f : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hfJ : f '' stdSimplexBoundary 2 = J)
    (hPQ : P ∩ Q = J) (hPF : P ∩ F = J)
    (hA : IsOpen A) (hAB : A ⊆ B) (hFA : F ⊆ A)
    (hcontrol : ∀ gamma : C(loopCircle, ↥((P ∪ Q) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAB hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥B)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B))).comp gamma).Nullhomotopic) :
    ∀ gamma : C(loopCircle, ↥((P ∪ F) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAB hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥B)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B))).comp gamma).Nullhomotopic := by
  obtain ⟨g, hg, hgP, hgQ⟩ :=
    BingSameRimDiskReplacementMap.exists_same_rim_disk_replacement_map
      hP hq hf hqJ hfJ hPQ hPF
  have hAF : A ∪ F ⊆ A := fun _ hx => hx.elim id (fun h => hFA h)
  let oldIn : C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
  let oldAmbient : C(↥((P ∪ Q) ∩ A), ↥B) :=
    ⟨Set.inclusion (fun _ hx => hAB hx.2), continuous_inclusion _⟩
  let newIn : C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
  let newAmbient : C(↥((P ∪ F) ∩ A), ↥B) :=
    ⟨Set.inclusion (fun _ hx => hAB hx.2), continuous_inclusion _⟩
  let forgetNew : C(↥((P ∪ F) ∩ B), ↥B) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  have hgB (x : ↥((P ∪ Q) ∩ B)) : g x ∈ (P ∪ F) ∩ B := by
    refine ⟨hg.bijOn.mapsTo x.property.1, ?_⟩
    rcases x.property.1 with hx | hx
    · rw [hgP hx]
      exact x.property.2
    · exact hAB (hFA (hgQ hx))
  let replace : C(↥((P ∪ Q) ∩ B), ↥((P ∪ F) ∩ B)) :=
    ⟨fun x => ⟨g x, hgB x⟩,
      (hg.isPiecewiseAffineOn.continuousOn.mono inter_subset_left).domRestrict.subtype_mk hgB⟩
  intro gamma hnull
  change (newAmbient.comp gamma).Nullhomotopic at hnull
  change (newIn.comp gamma).Nullhomotopic
  obtain ⟨beta, H, hH0, hH1⟩ :=
    BingDiskAttachmentLoopReduction.exists_retained_loop_with_disk_controlled_homotopy
      hP hA hf hfJ hPF gamma
  let betaOld : C(loopCircle, ↥((P ∪ Q) ∩ A)) :=
    ⟨fun z => ⟨beta z, Or.inl (beta z).property.1, hAF (beta z).property.2⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
  let betaNew : C(loopCircle, ↥((P ∪ F) ∩ B)) :=
    ⟨fun z => ⟨beta z, Or.inl (beta z).property.1, hAB (hAF (beta z).property.2)⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
  let Hnew : ContinuousMap.Homotopy (newIn.comp gamma) betaNew :=
    { toFun := fun z => ⟨H z, (H z).property.1, hAB (hAF (H z).property.2)⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hH0 z)
      map_one_left := fun z => Subtype.ext (hH1 z) }
  have hambient : (newAmbient.comp gamma).Homotopic (oldAmbient.comp betaOld) := by
    exact (ContinuousMap.Homotopic.refl forgetNew).comp
      (show (newIn.comp gamma).Homotopic betaNew from ⟨Hnew⟩)
  have hbetaAmbient : (oldAmbient.comp betaOld).Nullhomotopic := by
    obtain ⟨b, hb⟩ := hnull
    exact ⟨b, hambient.symm.trans hb⟩
  have hbetaOld : (oldIn.comp betaOld).Nullhomotopic := hcontrol betaOld hbetaAmbient
  have heq : replace.comp (oldIn.comp betaOld) = betaNew := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact hgP (beta z).property.1
  have hbetaNew : betaNew.Nullhomotopic := by
    rw [← heq]
    exact hbetaOld.comp_right replace
  obtain ⟨b, hb⟩ := hbetaNew
  exact ⟨b, (show (newIn.comp gamma).Homotopic betaNew from ⟨Hnew⟩).trans hb⟩

end RauzyN4.BingOverlappingDiskReplacementLoopControl
