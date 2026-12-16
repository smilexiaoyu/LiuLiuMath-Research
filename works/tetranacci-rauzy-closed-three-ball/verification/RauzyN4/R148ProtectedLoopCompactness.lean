import RauzyN4.R148ProtectedFreeLoops
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! A compact protected family for genuine original closed loops. Equicontinuity
is certified by one actual modulus; the nonzero condition is CLOSED because
actual open-target homotopies preserve the original class. No graph or
embedded circle is assumed. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ProtectedLoopCompactness
open R148ProtectedFreeLoops
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

structure Modulus where
  delta : ℕ → ℝ
  positive : ∀ n, 0 < delta n

variable {X : Type} [MetricSpace X]

def Modulus.Matches (M : Modulus) (f : C(I,X)) : Prop :=
  ∀ n : ℕ, ∀ s t : I, dist s t ≤ M.delta n → dist (f s) (f t) ≤ (1/2 : ℝ)^n

theorem exists_modulus (f : C(I,X)) : ∃ M : Modulus, M.Matches f := by
  have h (n : ℕ) : ∃ δ : ℝ, 0 < δ ∧ ∀ s t : I,
      dist s t ≤ δ → dist (f s) (f t) ≤ (1/2 : ℝ)^n := by
    obtain ⟨δ,hδ,hf⟩ := Metric.uniformContinuous_iff_le.mp (CompactSpace.uniformContinuous_of_continuous f.continuous)
      ((1/2 : ℝ)^n) (pow_pos (by norm_num) _)
    exact ⟨δ,hδ,fun s t hst => hf hst⟩
  choose δ hδ hf using h
  exact ⟨⟨δ,hδ⟩,hf⟩

theorem matches_isClosed (M : Modulus) : IsClosed {f : C(I,X) | M.Matches f} := by
  simp only [Modulus.Matches,setOf_forall]
  exact isClosed_iInter fun n => isClosed_iInter fun s => isClosed_iInter fun t =>
    isClosed_iInter fun _ => isClosed_le
      ((continuous_eval_const s).dist (continuous_eval_const t)) continuous_const

theorem matching_equicontinuous (M : Modulus) {A : Type*} (f : A → C(I,X))
    (hf : ∀ a, M.Matches (f a)) : Equicontinuous (fun a t => f a t) := by
  intro t
  apply Metric.equicontinuousAt_iff.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2 : ℝ) < 1)
  refine ⟨M.delta n,M.positive n,?_⟩
  intro s hs a
  exact (hf a n t s (by simpa only [dist_comm] using hs.le)).trans_lt hn

/-- The compact-open topology is retained, not replaced by pointwise convergence. -/
theorem matches_isCompact [CompactSpace X] (M : Modulus) :
    IsCompact {f : C(I,X) | M.Matches f} := by
  let E := ContinuousMap.isometryEquivBoundedOfCompact I X
  let A : Set (BoundedContinuousFunction I X) := E.symm ⁻¹' {f : C(I,X) | M.Matches f}
  have hAc : IsClosed A := (matches_isClosed M).preimage E.symm.continuous
  have hAe : Equicontinuous (fun f : A => (f.val : I → X)) :=
    matching_equicontinuous M (fun f : A => E.symm f.val) (fun f => f.property)
  have hAk := BoundedContinuousFunction.arzela_ascoli₁ A hAc hAe
  have he : E.symm '' A = {f : C(I,X) | M.Matches f} :=
    E.symm.surjective.image_preimage _
  rw [← he]
  exact hAk.image E.symm.continuous

theorem closedLoops_matching_isCompact [CompactSpace X] (M : Modulus) :
    IsCompact {f : ClosedLoop X | M.Matches f.val} := by
  have hc : IsCompact {f : C(I,X) | M.Matches f ∧ f 0 = f 1} :=
    (matches_isCompact M).inter_right
      (isClosed_eq (continuous_eval_const 0) (continuous_eval_const 1))
  apply IsEmbedding.subtypeVal.isCompact_iff.mpr
  convert hc using 1
  ext f
  constructor
  · rintro ⟨g,hg,rfl⟩
    exact ⟨hg,g.property⟩
  · rintro ⟨hf,he⟩
    exact ⟨⟨f,he⟩,hf,rfl⟩

/-- Nonzero original classes cannot vanish along convergent sequences inside
this compact family, even while the basepoint varies. -/
theorem protected_family_isCompact {K O : Set BoundarySpace}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) (M : Modulus) :
    IsCompact {f : ClosedLoop K | M.Matches f.val ∧ realizedClass hKO f ≠ 0} := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (closedLoops_matching_isCompact M).inter_right
    (realizedClass_nonzero_isClosed hO hKO)

/-- Every continuous variational objective has a genuine minimizer, provided
one specified original loop has nonzero realized class. -/
theorem exists_protected_minimizer {K O : Set BoundarySpace}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (f : ClosedLoop K) (hf : realizedClass hKO f ≠ 0)
    (E : C(ClosedLoop K,ℝ)) :
    ∃ (M : Modulus) (g : ClosedLoop K),
      M.Matches f.val ∧ M.Matches g.val ∧ realizedClass hKO g ≠ 0 ∧
      ∀ h : ClosedLoop K, M.Matches h.val → realizedClass hKO h ≠ 0 → E g ≤ E h := by
  obtain ⟨M,hM⟩ := exists_modulus f.val
  obtain ⟨g,hg,hmin⟩ := (protected_family_isCompact hK hO hKO M).exists_isMinOn
    ⟨f,hM,hf⟩ E.continuous.continuousOn
  exact ⟨M,g,hM,hg.1,hg.2,fun h hmod hclass => hmin ⟨hmod,hclass⟩⟩

end RauzyN4.R148ProtectedLoopCompactness
