import RauzyN4.BingSameRimDiskReplacementMap
import RauzyN4.BingDiskAttachmentLoopReduction
import RauzyN4.BingClopenNullhomotopyReflection

/-!
Research candidate. Native elaboration and recursive foundation audit pending.

The inner loop domain A, ambient nullity domain M and surface filling
domain B are distinct. Only A is required open. A is contained in M and
B; no relation between M and B is assumed. The ambient nullity domain M
is unchanged through an actual disk replacement, while B may already be
a larger saturated surface-control domain.

Whole-or-disjoint compatibility is required only for A and B. The old
discarded disk need not be small. In the contained-disk branch the loop
homotopy stays in A, hence in the same M, before the old surface filling
is transported into B. The disjoint outer-domain branch uses the actual
clopen retained trace and never sends a filling across a large disk.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDiskReplacementThreeDomainControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Preserve the old inner-to-outer free-loop reflection through an
actual same-rim disk replacement whose complete new disk is in the
open inner domain.  Both domains and all literal inclusion maps remain
the same. -/
private theorem contained_disk_preserves_three_domain_control
    {P Q F J A M B : Set E} (hP : IsPolyhedron P)
    {q f : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hfJ : f '' stdSimplexBoundary 2 = J)
    (hPQ : P ∩ Q = J) (hPF : P ∩ F = J)
    (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B) (hFA : F ⊆ A)
    (hcontrol : ∀ gamma : C(loopCircle, ↥((P ∪ Q) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥M)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B))).comp gamma).Nullhomotopic) :
    ∀ gamma : C(loopCircle, ↥((P ∪ F) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥M)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B))).comp gamma).Nullhomotopic := by
  obtain ⟨g, hg, hgP, hgQ⟩ :=
    BingSameRimDiskReplacementMap.exists_same_rim_disk_replacement_map
      hP hq hf hqJ hfJ hPQ hPF
  have hAF : A ∪ F ⊆ A := fun _ hx => hx.elim id (fun hy => hFA hy)
  let oldIn : C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
  let oldAmbient : C(↥((P ∪ Q) ∩ A), ↥M) :=
    ⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩
  let newIn : C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B)) :=
    ⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩
  let newAmbient : C(↥((P ∪ F) ∩ A), ↥M) :=
    ⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩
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
  let Hambient : ContinuousMap.Homotopy (newAmbient.comp gamma) (oldAmbient.comp betaOld) :=
    { toFun := fun z => ⟨H z, hAM (hAF (H z).property.2)⟩
      continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
      map_zero_left := fun z => Subtype.ext (hH0 z)
      map_one_left := fun z => Subtype.ext (hH1 z) }
  have hambient : (newAmbient.comp gamma).Homotopic (oldAmbient.comp betaOld) := ⟨Hambient⟩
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

/-- Whole-or-disjoint work-domain compatibility preserves loop control
without any smallness or containment assumption on the discarded disk. -/
theorem free_loop_control_survives_three_domain_saturated_disk_replacement
    {P Q F J U A M B : Set E} (hP : IsPolyhedron P)
    {q f : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hqJ : q '' stdSimplexBoundary 2 = J)
    (hfJ : f '' stdSimplexBoundary 2 = J)
    (hPQ : P ∩ Q = J) (hPF : P ∩ F = J)
    (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B) (hFU : F ⊆ U)
    (hUA : U ⊆ A ∨ Disjoint U A) (hUB : U ⊆ B ∨ Disjoint U B)
    (hcontrol : ∀ gamma : C(loopCircle, ↥((P ∪ Q) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥M)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥((P ∪ Q) ∩ B))).comp gamma).Nullhomotopic) :
    ∀ gamma : C(loopCircle, ↥((P ∪ F) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥M)).comp gamma).Nullhomotopic →
      ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥((P ∪ F) ∩ B))).comp gamma).Nullhomotopic := by
  rcases hUA with hUA | hUAdis
  · exact contained_disk_preserves_three_domain_control
      hP hq hf hqJ hfJ hPQ hPF hA hAM hAB (hFU.trans hUA) hcontrol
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


/-- Unconditional ambient nullity is preserved separately from reflection.
Only the inner domain is saturated; the fixed ambient nullity domain M
needs no work-domain saturation or openness. The discarded Q is arbitrary. -/
theorem ambient_loop_nullity_survives_saturated_disk_replacement
    {P Q F J U A M : Set E} (hP : IsPolyhedron P)
    {f : (Fin 3 → ℝ) → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hfJ : f '' stdSimplexBoundary 2 = J) (hPF : P ∩ F = J)
    (hA : IsOpen A) (hAM : A ⊆ M) (hFU : F ⊆ U)
    (hUA : U ⊆ A ∨ Disjoint U A)
    (hnull : ∀ gamma : C(loopCircle, ↥((P ∪ Q) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ Q) ∩ A), ↥M)).comp gamma).Nullhomotopic) :
    ∀ gamma : C(loopCircle, ↥((P ∪ F) ∩ A)),
      ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
        C(↥((P ∪ F) ∩ A), ↥M)).comp gamma).Nullhomotopic := by
  intro gamma
  rcases hUA with hUA | hUAdis
  · have hFA : F ⊆ A := hFU.trans hUA
    have hAF : A ∪ F ⊆ A := fun _ hx => hx.elim id (fun hy => hFA hy)
    obtain ⟨beta, H, hH0, hH1⟩ :=
      BingDiskAttachmentLoopReduction.exists_retained_loop_with_disk_controlled_homotopy
        hP hA hf hfJ hPF gamma
    let betaOld : C(loopCircle, ↥((P ∪ Q) ∩ A)) :=
      ⟨fun z => ⟨beta z, Or.inl (beta z).property.1, hAF (beta z).property.2⟩,
        (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
    let gammaM : C(loopCircle, ↥M) :=
      ⟨fun z => ⟨gamma z, hAM (gamma z).property.2⟩,
        (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
    let betaM : C(loopCircle, ↥M) :=
      ⟨fun z => ⟨beta z, hAM (hAF (beta z).property.2)⟩,
        (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
    let HM : ContinuousMap.Homotopy gammaM betaM :=
      { toFun := fun z => ⟨H z, hAM (hAF (H z).property.2)⟩
        continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk _
        map_zero_left := fun z => Subtype.ext (hH0 z)
        map_one_left := fun z => Subtype.ext (hH1 z) }
    have hn : betaM.Nullhomotopic := hnull betaOld
    change gammaM.Nullhomotopic
    obtain ⟨b, hb⟩ := hn
    exact ⟨b, (show gammaM.Homotopic betaM from ⟨HM⟩).trans hb⟩
  · have hgammaP (z : loopCircle) : (gamma z : E) ∈ P :=
      (gamma z).property.1.resolve_right (fun hzF =>
        disjoint_left.mp hUAdis (hFU hzF) (gamma z).property.2)
    let oldGamma : C(loopCircle, ↥((P ∪ Q) ∩ A)) :=
      ⟨fun z => ⟨gamma z, Or.inl (hgammaP z), (gamma z).property.2⟩,
        (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
    exact hnull oldGamma

end RauzyN4.BingDiskReplacementThreeDomainControl

