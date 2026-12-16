import RauzyN4.BingSeparatingCompressionThreeDomainControl
import RauzyN4.BingClopenNullhomotopyReflection
import RauzyN4.BingDisconnectedOpenSphereCompression
import DifferentialGeometry.Topology.FundamentalGroup.Nullhomotopy
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Tactic

/-!
Research candidate; native elaboration and foundation audit are pending.

Actual finite separating compressions in U retain a closed union R of
their actual discarded old disks. Outside U, the final sphere consists
exactly of old sphere points outside R. Thus its trace in every domain V
disjoint from U is an actual relatively clopen part of the old trace.

Nullhomotopies in the old trace therefore restrict to the retained trace,
and every already valid free-circle reflection into the same V survives.
The clopen condition is paid by the real disk pairs in every compression,
not inferred from mere preconnectedness of the finite outside pieces.

The same constructed terminal sphere additionally preserves all saturated
three-domain free-loop controls with one fixed ambient nullity domain M.
Only the surface filling domain B may be a larger saturated domain.
Each actual compression pays this from
its actual same-rim disks, and the finite descent composes those proofs.
Unconditional ambient nullity in every fixed M is simultaneously preserved
whenever its inner loop domain is saturated. No global approximation-
improving ambient stage is concluded.
-/

noncomputable section
open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFiniteSeparatingCompressionThreeDomainControl

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4400000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

private theorem injective_fundamental_group_of_free_loop_reflection
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y))
    (hreflect : ∀ gamma : C(AddCircle (1 : ℝ), X),
      (f.comp gamma).Nullhomotopic → gamma.Nullhomotopic)
    (x : X) : Function.Injective (FundamentalGroup.map f x) := by
  apply (injective_iff_map_eq_one (FundamentalGroup.map f x)).mpr
  intro g hg
  by_contra hne
  obtain ⟨gamma, hessential, hnull⟩ :=
    exists_non_nullhomotopic_freeLoop_of_nontrivial_fundamentalGroup_kernel f x g hne hg
  exact hessential (hreflect gamma hnull)

/-- Finite actual separating compressions make the same U terminal while
preserving every already valid free-circle reflection in every disjoint V.
The complete clopen trace and closed discarded-side certificate are outputs. -/
theorem exists_terminal_sphere_preserving_all_three_domain_loop_controls
    {ι : Type} (indices : Finset ι) (pieces : ι → Set Space3)
    (S U : Set Space3) (hS : IsPLSphere 2 S) (hU : IsOpen U)
    (hpieces : ∀ i ∈ indices, IsPreconnected (pieces i))
    (houtside : S \ U = ⋃ i ∈ indices, pieces i)
    {a b : Space3} (hsep : Separates S {a} {b}) (haU : a ∉ U) (hbU : b ∉ U) :
    ∃ (T : Set Space3) (kept : Finset ι) (R : Set Space3),
      IsPLSphere 2 T ∧ T ⊆ S ∪ U ∧ kept ⊆ indices ∧
      T \ U = ⋃ i ∈ kept, pieces i ∧
      (∀ i ∈ indices, i ∉ kept → Disjoint (pieces i) T) ∧
      Separates T {a} {b} ∧
      (∀ gamma : C(AddCircle (1 : ℝ), ↥(T ∩ U)),
        ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(T ∩ U), ↥U)).comp gamma).Nullhomotopic ↔ gamma.Nullhomotopic) ∧
      (∀ x : ↥(T ∩ U), Function.Injective
        (FundamentalGroup.map
          (⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
            C(↥(T ∩ U), ↥U)) x)) ∧
      IsClosed R ∧ (∀ x ∈ S \ U, x ∈ T ↔ x ∉ R) ∧
      (∀ (A M B : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B),
        (U ⊆ A ∨ Disjoint U A) → (U ⊆ B ∨ Disjoint U B) →
        (∀ gamma : C(loopCircle, ↥(S ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥M)).comp gamma).Nullhomotopic →
          ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥(S ∩ B))).comp gamma).Nullhomotopic) →
        ∀ gamma : C(loopCircle, ↥(T ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic →
          ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥(T ∩ B))).comp gamma).Nullhomotopic) ∧
      ∀ (A M : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M),
        (U ⊆ A ∨ Disjoint U A) →
        (∀ gamma : C(loopCircle, ↥(S ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥M)).comp gamma).Nullhomotopic) →
        ∀ gamma : C(loopCircle, ↥(T ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic := by
  classical
  let terminal : Set Space3 → Prop := fun T =>
    ∀ gamma : C(AddCircle (1 : ℝ), ↥(T ∩ U)),
      ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
        C(↥(T ∩ U), ↥U)).comp gamma).Nullhomotopic → gamma.Nullhomotopic
  let preserves : Set Space3 → Set Space3 → Prop := fun S₀ T =>
    ∀ (A M B : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B),
      (U ⊆ A ∨ Disjoint U A) → (U ⊆ B ∨ Disjoint U B) →
      (∀ gamma : C(loopCircle, ↥(S₀ ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(S₀ ∩ A), ↥M)).comp gamma).Nullhomotopic →
        ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
          C(↥(S₀ ∩ A), ↥(S₀ ∩ B))).comp gamma).Nullhomotopic) →
      ∀ gamma : C(loopCircle, ↥(T ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic →
        ((⟨Set.inclusion (fun _ hx => ⟨hx.1, hAB hx.2⟩), continuous_inclusion _⟩ :
          C(↥(T ∩ A), ↥(T ∩ B))).comp gamma).Nullhomotopic
  let preservesAmbient : Set Space3 → Set Space3 → Prop := fun S₀ T =>
    ∀ (A M : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M),
      (U ⊆ A ∨ Disjoint U A) →
      (∀ gamma : C(loopCircle, ↥(S₀ ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(S₀ ∩ A), ↥M)).comp gamma).Nullhomotopic) →
      ∀ gamma : C(loopCircle, ↥(T ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic
  have aux : ∀ n : ℕ, ∀ (I : Finset ι) (S₀ : Set Space3),
      I.card = n → IsPLSphere 2 S₀ →
      S₀ \ U = ⋃ i ∈ I, pieces i →
      (∀ i ∈ I, IsPreconnected (pieces i)) → Separates S₀ {a} {b} →
      ∃ (T : Set Space3) (kept : Finset ι) (R : Set Space3),
        IsPLSphere 2 T ∧ T ⊆ S₀ ∪ U ∧ kept ⊆ I ∧
        T \ U = ⋃ i ∈ kept, pieces i ∧
        (∀ i ∈ I, i ∉ kept → Disjoint (pieces i) T) ∧
        Separates T {a} {b} ∧ terminal T ∧ IsClosed R ∧
        (∀ x ∈ S₀ \ U, x ∈ T ↔ x ∉ R) ∧ preserves S₀ T ∧ preservesAmbient S₀ T := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro I S₀ hcard hS₀ hout hconnected hsep₀
      by_cases hterminal : terminal S₀
      · refine ⟨S₀, I, ∅, hS₀, subset_union_left, (fun _ hi => hi), hout,
          ?_, hsep₀, hterminal, isClosed_empty, ?_, ?_, ?_⟩
        · intro i hi hnot
          exact (hnot hi).elim
        · intro x hx
          exact ⟨fun _ h => h, fun _ => hx.1⟩
        · exact fun A M B hA hAM hAB hUA hUB hcontrol => hcontrol
        · exact fun A M hA hAM hUA hnull => hnull
      · simp only [terminal] at hterminal
        push_neg at hterminal
        obtain ⟨gamma, hnull, hnon⟩ := hterminal
        obtain ⟨F, f, hf, hFU, hFS, hJ, hJL, hessential⟩ :=
          BingDisconnectedOpenSphereCompression.exists_proper_pl_disk_of_open_sphere_loop
            hS₀ hU gamma hnull hnon
        obtain ⟨S₁, I₁, R₁, hS₁, hS₁sub, hI₁, hstrict, hout₁, _hwhole₁,
            hremoved₁, hsep₁, hR₁, hretained₁, hpreserve₁, hambient₁⟩ :=
          BingSeparatingCompressionThreeDomainControl.exists_separating_compression_preserving_all_three_domain_loop_controls
            I pieces hS₀ hJ hJL hconnected hout hf rfl hFS hFU hessential hsep₀ haU hbU
        have hless : I₁.card < n := by simpa only [hcard] using hstrict
        obtain ⟨T, kept, R₂, hT, hTsub, hkept, hTout, hremoved, hsepT,
            hTterminal, hR₂, hretained₂, hpreserve₂, hambient₂⟩ :=
          ih I₁.card hless I₁ S₁ rfl hS₁ hout₁
            (fun i hi => hconnected i (hI₁ hi)) hsep₁
        have hcontrol : T ⊆ S₀ ∪ U :=
          hTsub.trans (union_subset hS₁sub subset_union_right)
        have hallRemoved : ∀ i ∈ I, i ∉ kept → Disjoint (pieces i) T := by
          intro i hi hnot
          by_cases hi₁ : i ∈ I₁
          · exact hremoved i hi₁ hnot
          · apply disjoint_left.mpr
            intro x hx hxT
            rcases hTsub hxT with hxS₁ | hxU
            · exact disjoint_left.mp (hremoved₁ i hi hi₁) hx hxS₁
            · exact (hout.symm.subset (mem_iUnion₂.mpr ⟨i, hi, hx⟩)).2 hxU
        have hretained : ∀ x ∈ S₀ \ U, x ∈ T ↔ x ∉ R₁ ∪ R₂ := by
          intro x hx
          constructor
          · intro hxT
            have hxS₁ : x ∈ S₁ := (hTsub hxT).resolve_right hx.2
            have hxR₁ : x ∉ R₁ := (hretained₁ x hx).mp hxS₁
            have hxR₂ : x ∉ R₂ := (hretained₂ x ⟨hxS₁, hx.2⟩).mp hxT
            exact fun h => h.elim hxR₁ hxR₂
          · intro hxR
            have hxS₁ : x ∈ S₁ :=
              (hretained₁ x hx).mpr (fun h => hxR (Or.inl h))
            exact (hretained₂ x ⟨hxS₁, hx.2⟩).mpr (fun h => hxR (Or.inr h))
        refine ⟨T, kept, R₁ ∪ R₂, hT, hcontrol, hkept.trans hI₁, hTout,
          hallRemoved, hsepT, hTterminal, hR₁.union hR₂, hretained, ?_, ?_⟩
        · intro A M B hA hAM hAB hUA hUB hloopControl
          exact hpreserve₂ A M B hA hAM hAB hUA hUB
            (hpreserve₁ A M B hA hAM hAB hUA hUB hloopControl)
        · intro A M hA hAM hUA hnull
          exact hambient₂ A M hA hAM hUA (hambient₁ A M hA hAM hUA hnull)
  obtain ⟨T, kept, R, hT, hTsub, hkept, hTout, hremoved, hsepT,
      hterminal, hR, hretained, hpreserve, hambient⟩ :=
    aux indices.card indices S rfl hS houtside hpieces hsep
  let j : C(↥(T ∩ U), ↥U) :=
    ⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩
  have hreflect (gamma : C(AddCircle (1 : ℝ), ↥(T ∩ U)))
      (hnull : (j.comp gamma).Nullhomotopic) : gamma.Nullhomotopic := hterminal gamma hnull
  refine ⟨T, kept, R, hT, hTsub, hkept, hTout, hremoved, hsepT,
    ?_, ?_, hR, hretained, hpreserve, hambient⟩
  · intro gamma
    exact ⟨hreflect gamma, fun hn => hn.comp_right j⟩
  · intro x
    exact injective_fundamental_group_of_free_loop_reflection j hreflect x

end RauzyN4.BingFiniteSeparatingCompressionThreeDomainControl

