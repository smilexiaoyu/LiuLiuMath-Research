import RauzyN4.BingOverlappingDiskReplacementLoopControl
import RauzyN4.BingClopenNullhomotopyReflection

/-!
Research candidate. Native elaboration and recursive foundation audit pending.

If a work domain is either contained in or disjoint from each of two
fixed loop-control domains, an actual same-rim disk replacement preserves
the exact inner-to-outer free-loop reflection. The discarded old disk
need not lie in the work domain. When the work domain misses the outer
control domain, the retained trace is clopen in the old trace and the
actual old nullhomotopy restricts to it.

This supplies both branches needed by idempotent one-color saturation.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSaturatedDiskReplacementLoopControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Whole-or-disjoint work-domain compatibility preserves loop control
without any smallness or containment assumption on the discarded disk. -/
theorem free_loop_control_survives_saturated_disk_replacement
    {P Q F J U A B : Set E} (hP : IsPolyhedron P)
    {q f : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hfJ : f '' stdSimplexBoundary 2 = J)
    (hPQ : P ∩ Q = J) (hPF : P ∩ F = J)
    (hA : IsOpen A) (hAB : A ⊆ B) (hFU : F ⊆ U)
    (hUA : U ⊆ A ∨ Disjoint U A) (hUB : U ⊆ B ∨ Disjoint U B)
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
  rcases hUA with hUA | hUAdis
  · exact BingOverlappingDiskReplacementLoopControl.free_loop_control_survives_same_rim_disk_replacement
      hP hq hf hqJ hfJ hPQ hPF hA hAB (hFU.trans hUA) hcontrol
  · intro gamma hnull
    have hgammaP (z : loopCircle) : (gamma z : E) ∈ P :=
      (gamma z).property.1.resolve_right (fun hzF =>
        disjoint_left.mp hUAdis (hFU hzF) (gamma z).property.2)
    let oldGamma : C(loopCircle, ↥((P ∪ Q) ∩ A)) :=
      ⟨fun z => ⟨gamma z, Or.inl (hgammaP z), (gamma z).property.2⟩,
        (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
    let oldIn : C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B)) :=
      ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
    let newIn : C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B)) :=
      ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
    have hold : (oldIn.comp oldGamma).Nullhomotopic := hcontrol oldGamma hnull
    change (newIn.comp gamma).Nullhomotopic
    rcases hUB with hUB | hUBdis
    · obtain ⟨g, hg, hgP, hgQ⟩ :=
        BingSameRimDiskReplacementMap.exists_same_rim_disk_replacement_map
          hP hq hf hqJ hfJ hPQ hPF
      have hgB (x : ↥((P ∪ Q) ∩ B)) : g x ∈ (P ∪ F) ∩ B := by
        refine ⟨hg.bijOn.mapsTo x.property.1, ?_⟩
        rcases x.property.1 with hxP | hxQ
        · rw [hgP hxP]
          exact x.property.2
        · exact hUB (hFU (hgQ hxQ))
      let replace : C(↥((P ∪ Q) ∩ B), ↥((P ∪ F) ∩ B)) :=
        ⟨fun x => ⟨g x, hgB x⟩,
          (hg.isPiecewiseAffineOn.continuousOn.mono inter_subset_left).domRestrict.subtype_mk hgB⟩
      have heq : replace.comp (oldIn.comp oldGamma) = newIn.comp gamma := by
        apply ContinuousMap.ext
        intro z
        apply Subtype.ext
        exact hgP (hgammaP z)
      rw [← heq]
      exact hold.comp_right replace
    · have hJB : Disjoint J B := by
        apply disjoint_left.mpr
        intro x hxJ hxB
        have hxF : x ∈ F := (hPF.symm.subset hxJ).2
        exact disjoint_left.mp hUBdis (hFU hxF) hxB
      have htrace : (P ∪ F) ∩ B ⊆ (P ∪ Q) ∩ B := by
        rintro x ⟨hxP | hxF, hxB⟩
        · exact ⟨Or.inl hxP, hxB⟩
        · exact False.elim (disjoint_left.mp hUBdis (hFU hxF) hxB)
      have hrelativeEq :
          ((Subtype.val : ↥((P ∪ Q) ∩ B) → E) ⁻¹' ((P ∪ F) ∩ B)) =
          ((Subtype.val : ↥((P ∪ Q) ∩ B) → E) ⁻¹' Qᶜ) := by
        ext x
        constructor
        · intro hx hxQ
          have hxP : (x : E) ∈ P := hx.1.resolve_right
            (fun hxF => disjoint_left.mp hUBdis (hFU hxF) hx.2)
          exact disjoint_left.mp hJB (hPQ.subset ⟨hxP, hxQ⟩) x.property.2
        · intro hxQ
          exact ⟨Or.inl (x.property.1.resolve_right hxQ), x.property.2⟩
      have hFclosed : IsClosed F := (show IsPLBall 2 F from ⟨f, hf⟩).isPolyhedron.isClosed
      have hQclosed : IsClosed Q := (show IsPLBall 2 Q from ⟨q, hq⟩).isPolyhedron.isClosed
      have hclopen : IsClopen
          ((Subtype.val : ↥((P ∪ Q) ∩ B) → E) ⁻¹' ((P ∪ F) ∩ B)) := by
        constructor
        · have heq :
              ((Subtype.val : ↥((P ∪ Q) ∩ B) → E) ⁻¹' ((P ∪ F) ∩ B)) =
              ((Subtype.val : ↥((P ∪ Q) ∩ B) → E) ⁻¹' (P ∪ F)) := by
            ext x
            exact ⟨fun hx => hx.1, fun hx => ⟨hx, x.property.2⟩⟩
          rw [heq]
          exact (hP.isClosed.union hFclosed).preimage continuous_subtype_val
        · rw [hrelativeEq]
          exact hQclosed.isOpen_compl.preimage continuous_subtype_val
      have hreflect :=
        BingClopenNullhomotopyReflection.free_loop_nullhomotopic_iff_of_clopen_inclusion
          htrace hclopen (newIn.comp gamma)
      apply hreflect.mp
      exact hold

end RauzyN4.BingSaturatedDiskReplacementLoopControl
