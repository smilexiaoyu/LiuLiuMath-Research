import RauzyN4.BingFiniteSeparatingCompressionThreeDomainControl
import RauzyN4.BingPolyhedralFinitePieces

/-!
Research candidate. Native elaboration and recursive foundation audit pending.

One actual PL sphere is constructed by finite separating compressions in
all domains of a disjoint family. All domains become terminal together.
The same sphere simultaneously preserves every globally saturated
three-domain reflection and every globally saturated unconditional
ambient-nullity statement. The ambient nullity domain M never changes.

Outside pieces for each actual intermediate sphere are freshly extracted
from universal polyhedral-complement data. Neither a replacement chain
nor a terminal sphere is an input. All control-domain quantifiers occur
after the one output sphere has been constructed.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFiniteDisjointThreeDomainAssembly

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

private abbrev Space3 := EuclideanSpace ℝ (Fin 3)

/-- A true common terminal sphere preserves all saturated controls at once. -/
theorem exists_common_terminal_sphere_preserving_all_three_domain_controls
    (n : ℕ) (I : Finset (Fin n)) (U : Fin n → Set Space3)
    (O S : Set Space3) (hS : IsPLSphere 2 S) (hSO : S ⊆ O)
    (hU : ∀ i ∈ I, IsOpen (U i))
    (hUO : ∀ i ∈ I, U i ⊆ O)
    (hdis : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (U j))
    (hpoly : ∀ i ∈ I, ∀ T : Set Space3, IsPLSphere 2 T → T ⊆ O →
      IsPolyhedron (T \ U i))
    {a b : Space3} (hsep : Separates S {a} {b})
    (haU : ∀ i ∈ I, a ∉ U i) (hbU : ∀ i ∈ I, b ∉ U i) :
    ∃ T : Set Space3,
      IsPLSphere 2 T ∧ T ⊆ O ∧ T ⊆ S ∪ ⋃ i ∈ I, U i ∧
      Separates T {a} {b} ∧
      (∀ i ∈ I, ∀ gamma : C(loopCircle, ↥(T ∩ U i)),
        ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
          C(↥(T ∩ U i), ↥(U i))).comp gamma).Nullhomotopic →
          gamma.Nullhomotopic) ∧
      (∀ (A M B : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B),
        (∀ i ∈ I, U i ⊆ A ∨ Disjoint (U i) A) →
        (∀ i ∈ I, U i ⊆ B ∨ Disjoint (U i) B) →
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
        (∀ i ∈ I, U i ⊆ A ∨ Disjoint (U i) A) →
        (∀ gamma : C(loopCircle, ↥(S ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(S ∩ A), ↥M)).comp gamma).Nullhomotopic) →
        ∀ gamma : C(loopCircle, ↥(T ∩ A)),
          ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
            C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic := by
  classical
  let terminal : Set Space3 → Fin n → Prop := fun T i =>
    ∀ gamma : C(loopCircle, ↥(T ∩ U i)),
      ((⟨Set.inclusion inter_subset_right, continuous_inclusion inter_subset_right⟩ :
        C(↥(T ∩ U i), ↥(U i))).comp gamma).Nullhomotopic →
        gamma.Nullhomotopic
  let preserves : Set Space3 → Set Space3 → Prop := fun S₀ T =>
    ∀ (A M B : Set Space3) (hA : IsOpen A) (hAM : A ⊆ M) (hAB : A ⊆ B),
      (∀ i ∈ I, U i ⊆ A ∨ Disjoint (U i) A) →
      (∀ i ∈ I, U i ⊆ B ∨ Disjoint (U i) B) →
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
      (∀ i ∈ I, U i ⊆ A ∨ Disjoint (U i) A) →
      (∀ gamma : C(loopCircle, ↥(S₀ ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(S₀ ∩ A), ↥M)).comp gamma).Nullhomotopic) →
      ∀ gamma : C(loopCircle, ↥(T ∩ A)),
        ((⟨Set.inclusion (fun _ hx => hAM hx.2), continuous_inclusion _⟩ :
          C(↥(T ∩ A), ↥M)).comp gamma).Nullhomotopic
  have aux : ∀ J : Finset (Fin n), J ⊆ I →
      ∃ T : Set Space3,
        IsPLSphere 2 T ∧ T ⊆ O ∧ T ⊆ S ∪ ⋃ i ∈ J, U i ∧
        Separates T {a} {b} ∧ (∀ i ∈ J, terminal T i) ∧
        preserves S T ∧ preservesAmbient S T := by
    intro J
    induction J using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨S, hS, hSO, subset_union_left, hsep, ?_, ?_, ?_⟩
      · simp
      · exact fun A M B hA hAM hAB hUA hUB hcontrol => hcontrol
      · exact fun A M hA hAM hUA hnull => hnull
    | @insert i J hi ih =>
      intro hJI
      have hiI : i ∈ I := hJI (Finset.mem_insert_self i J)
      have hJI' : J ⊆ I := fun j hj => hJI (Finset.mem_insert_of_mem hj)
      obtain ⟨T₀, hT₀, hT₀O, hT₀sub, hsep₀, hterminal₀, hpreserve₀, hambient₀⟩ := ih hJI'
      obtain ⟨m, pieces, hpieces, houtside⟩ :=
        BingPolyhedralFinitePieces.exists_finite_compact_preconnected_polyhedral_cover
          (hpoly i hiI T₀ hT₀ hT₀O)
      have houtside' : T₀ \ U i = ⋃ j ∈ (Finset.univ : Finset (Fin m)), pieces j := by
        simpa only [Finset.mem_univ, iUnion_true] using houtside
      obtain ⟨T₁, _kept, _R, hT₁, hT₁sub, _hkept, _hout, _hremoved,
          hsep₁, hterminal₁, _hinj, _hR, _hretained, hpreserve₁, hambient₁⟩ :=
        BingFiniteSeparatingCompressionThreeDomainControl.exists_terminal_sphere_preserving_all_three_domain_loop_controls
          (Finset.univ : Finset (Fin m)) pieces T₀ (U i) hT₀ (hU i hiI)
          (fun j _ => (hpieces j).2.1) houtside' hsep₀ (haU i hiI) (hbU i hiI)
      have hT₁O : T₁ ⊆ O :=
        hT₁sub.trans (union_subset hT₀O (hUO i hiI))
      have hT₁all : T₁ ⊆ S ∪ ⋃ j ∈ insert i J, U j := by
        intro x hx
        rcases hT₁sub hx with hx₀ | hxi
        · rcases hT₀sub hx₀ with hxS | hxJ
          · exact Or.inl hxS
          · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hxJ
            exact Or.inr (mem_iUnion₂.mpr ⟨j, Finset.mem_insert_of_mem hj, hxj⟩)
        · exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_self i J, hxi⟩)
      refine ⟨T₁, hT₁, hT₁O, hT₁all, hsep₁, ?_, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with hji | hjJ
        · subst j
          exact fun gamma hnull => (hterminal₁ gamma).mp hnull
        · have hji : j ≠ i := fun h => hi (h ▸ hjJ)
          have hdisij : Disjoint (U i) (U j) :=
            hdis i hiI j (hJI' hjJ) hji.symm
          exact hpreserve₁ (U j) (U j) (U j) (hU j (hJI' hjJ))
            (fun _ hx => hx) (fun _ hx => hx) (Or.inr hdisij) (Or.inr hdisij)
            (hterminal₀ j hjJ)
      · intro A M B hA hAM hAB hUA hUB hcontrol
        exact hpreserve₁ A M B hA hAM hAB (hUA i hiI) (hUB i hiI)
          (hpreserve₀ A M B hA hAM hAB hUA hUB hcontrol)
      · intro A M hA hAM hUA hnull
        exact hambient₁ A M hA hAM (hUA i hiI)
          (hambient₀ A M hA hAM hUA hnull)
  exact aux I (fun _ hi => hi)

end RauzyN4.BingFiniteDisjointThreeDomainAssembly
