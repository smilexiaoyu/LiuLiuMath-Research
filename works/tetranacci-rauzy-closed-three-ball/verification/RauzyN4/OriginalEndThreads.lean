import RauzyN4.OriginalEndLabels
import Mathlib.Topology.Compactness.SigmaCompact

/-! A cofinal compact sequence is PRODUCED from the actual open domain.
Compatible choices of actual tail components form an inverse system with
its REAL inclusion transitions, and are exactly the fixed labels. -/
noncomputable section
open Set Topology Classical
namespace RauzyN4.OriginalEndThreads
open OriginalEndResolution OriginalEndLabels
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {X I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]
variable {U : Set X} (R : Resolution U I)

structure Thread (Q : ℕ→Set X) (hm : Monotone Q) where
  component : ∀ n,ZerothHomotopy (remainder R (Q n))
  compatible : ∀n,transition R (hm (Nat.le_succ n)) (component (n+1))=component n

theorem thread_ext {Q : ℕ→Set X} {hm : Monotone Q} {s t : Thread R Q hm}
    (h : s.component=t.component) : s=t := by
  cases s
  cases t
  cases h
  rfl

variable (Q : ℕ→Set X) (hm : Monotone Q)
  (hc : ∀n,IsCompact (Q n)) (hUQ : ∀n,Q n⊆U)

def threadOfLabel (i : I) : Thread R Q hm where
  component n := (componentEquiv R (Q n) (hc n) (hUQ n)).symm i
  compatible n := by
    apply (componentEquiv R (Q n) (hc n) (hUQ n)).injective
    rw [original_transition_preserves_label R (Q n) (Q (n+1)) (hc n) (hUQ n) (hc (n+1)) (hUQ (n+1))]
    simp

theorem thread_label_constant (hc : ∀n,IsCompact (Q n)) (hUQ : ∀n,Q n⊆U)
    (t : Thread R Q hm) (n : ℕ) :
    componentEquiv R (Q n) (hc n) (hUQ n) (t.component n)=
      componentEquiv R (Q 0) (hc 0) (hUQ 0) (t.component 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← original_transition_preserves_label R (Q n) (Q (n+1))
      (hc n) (hUQ n) (hc (n+1)) (hUQ (n+1)) (hm (Nat.le_succ n)) (t.component (n+1)),
      t.compatible n,ih]

def threadEquiv : Thread R Q hm ≃ I where
  toFun t := componentEquiv R (Q 0) (hc 0) (hUQ 0) (t.component 0)
  invFun := threadOfLabel R Q hm hc hUQ
  left_inv t := by
    have he : (threadOfLabel R Q hm hc hUQ
      (componentEquiv R (Q 0) (hc 0) (hUQ 0) (t.component 0))).component=t.component := by
      funext n
      apply (componentEquiv R (Q n) (hc n) (hUQ n)).injective
      change (componentEquiv R (Q n) (hc n) (hUQ n)) ((componentEquiv R (Q n) (hc n) (hUQ n)).symm _) = _
      rw [Equiv.apply_symm_apply]
      exact (thread_label_constant R Q hm hc hUQ t n).symm
    exact thread_ext R he
  right_inv i := (componentEquiv R (Q 0) (hc 0) (hUQ 0)).apply_symm_apply i

section Cofinal
variable [SecondCountableTopology X] (U : Set X) (hU : IsOpen U)

def compactExhaustion : CompactExhaustion U := by
  letI := hU.locallyCompactSpace
  exact CompactExhaustion.choice U

def compactSequence (n : ℕ) : Set X := Subtype.val '' compactExhaustion U hU n
theorem compactSequence_compact (n : ℕ) : IsCompact (compactSequence U hU n) :=
  (compactExhaustion U hU).isCompact n |>.image continuous_subtype_val
theorem compactSequence_inside (n : ℕ) : compactSequence U hU n⊆U := by
  rintro x ⟨y,hy,rfl⟩
  exact y.property
theorem compactSequence_mono : Monotone (compactSequence U hU) := by
  intro n m hnm
  exact image_mono ((compactExhaustion U hU).subset hnm)

theorem compactSequence_cofinal (K : Set X) (hK : IsCompact K) (hKU : K⊆U) :
    ∃n,K⊆compactSequence U hU n := by
  have hrange : K⊆range (Subtype.val : U→X) := by simpa only [Subtype.range_coe_subtype,Set.setOf_mem_eq] using hKU
  have hpre := Topology.IsInducing.subtypeVal.isCompact_preimage' hK hrange
  obtain ⟨n,hn⟩ := (compactExhaustion U hU).exists_superset_of_isCompact hpre
  refine ⟨n,?_⟩
  intro x hx
  exact ⟨⟨x,hKU hx⟩,hn hx,rfl⟩

theorem filled_sequence_cofinal (R : Resolution U I) (K : Set X) (hK : IsCompact K) (hKU : K⊆U) :
    ∃n,K⊆R.core (compactSequence U hU n) := by
  obtain ⟨n,hn⟩ := compactSequence_cofinal U hU K hK hKU
  exact ⟨n,hn.trans (R.prescribed_core_kept _)⟩

end Cofinal
end RauzyN4.OriginalEndThreads
