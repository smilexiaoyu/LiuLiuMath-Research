import RauzyN4.R148ProtectedLoopCompactness
import RauzyN4.R148NonReturningCuts
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Pairing
import Mathlib.Topology.MetricSpace.Pseudo.Real

/-! A specified continuous oscillation energy, measured on every member of a
countable dense interval family. Genuine uniform minimization is therefore
available, with no unspecified objective as a final input. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148LoopOscillationEnergy
open R148ProtectedFreeLoops R148ProtectedLoopCompactness
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
variable {X : Type} [MetricSpace X]

def window (s t : I) : Set (I × I) := uIcc s t ×ˢ uIcc s t

def oscillation (f : C(I,X)) (s t : I) : ℝ :=
  sSup ((fun z : I × I => dist (f z.1) (f z.2)) '' window s t)

theorem window_compact (s t : I) : IsCompact (window s t) := isCompact_uIcc.prod isCompact_uIcc

theorem window_nonempty (s t : I) : (window s t).Nonempty :=
  ⟨(s,s),left_mem_uIcc,left_mem_uIcc⟩

theorem oscillation_bddAbove (f : C(I,X)) (s t : I) :
    BddAbove ((fun z : I × I => dist (f z.1) (f z.2)) '' window s t) :=
  ((window_compact s t).image ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp continuous_snd))).bddAbove

theorem dist_le_oscillation (f : C(I,X)) (s t : I) {a b : I}
    (ha : a ∈ uIcc s t) (hb : b ∈ uIcc s t) :
    dist (f a) (f b) ≤ oscillation f s t :=
  le_csSup (oscillation_bddAbove f s t) ⟨(a,b),⟨ha,hb⟩,rfl⟩

theorem oscillation_nonneg (f : C(I,X)) (s t : I) : 0 ≤ oscillation f s t := by
  simpa only [dist_self] using dist_le_oscillation f s t
    (a := s) (b := s) left_mem_uIcc left_mem_uIcc

theorem oscillation_le (f : C(I,X)) (s t : I) {b : ℝ}
    (hb : ∀ x ∈ uIcc s t, ∀ y ∈ uIcc s t, dist (f x) (f y) ≤ b) :
    oscillation f s t ≤ b := by
  apply csSup_le ((window_nonempty s t).image _)
  rintro _ ⟨⟨x,y⟩,hxy,rfl⟩
  exact hb x hxy.1 y hxy.2

theorem oscillation_continuous (s t : I) : Continuous (fun f : C(I,X) => oscillation f s t) := by
  apply (window_compact s t).continuous_sSup
  exact (continuous_eval.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).dist
    (continuous_eval.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

def Dominates (f g : C(I,X)) : Prop := ∀ s t : I, oscillation g s t ≤ oscillation f s t

theorem dominates_matches {f g : C(I,X)} (hfg : Dominates f g) (M : Modulus)
    (hf : M.Matches f) : M.Matches g := by
  intro n s t hst
  apply (dist_le_oscillation g s t left_mem_uIcc right_mem_uIcc).trans
    ((hfg s t).trans ?_)
  apply oscillation_le
  intro a ha b hb
  apply hf n a b
  have hab : dist a b ≤ dist s t :=
    Real.dist_le_of_mem_uIcc
      (show (a : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) from ha)
      (show (b : ℝ) ∈ uIcc (s : ℝ) (t : ℝ) from hb)
  exact hab.trans hst

def sample : ℕ → I := TopologicalSpace.denseSeq I

def windowEnergy (n : ℕ) (f : C(I,X)) : ℝ :=
  min 1 (oscillation f (sample (Nat.unpair n).1) (sample (Nat.unpair n).2))

def weight (n : ℕ) : ℝ := (1/2 : ℝ)^n

theorem weight_positive (n : ℕ) : 0 < weight n := pow_pos (by norm_num) n

theorem weight_summable : Summable weight :=
  summable_geometric_of_norm_lt_one (by norm_num : ‖(1/2 : ℝ)‖ < 1)

theorem windowEnergy_bounds (n : ℕ) (f : C(I,X)) :
    0 ≤ windowEnergy n f ∧ windowEnergy n f ≤ 1 :=
  ⟨le_min zero_le_one (oscillation_nonneg f _ _),min_le_left _ _⟩

theorem weighted_bound (n : ℕ) (f : C(I,X)) :
    ‖weight n * windowEnergy n f‖ ≤ weight n := by
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (weight_positive n).le (windowEnergy_bounds n f).1)]
  exact (mul_le_mul_of_nonneg_left (windowEnergy_bounds n f).2 (weight_positive n).le).trans_eq (mul_one _)

def energy (f : C(I,X)) : ℝ := ∑' n, weight n * windowEnergy n f

theorem energy_continuous : Continuous (energy (X := X)) :=
  continuous_tsum (fun n => continuous_const.mul
    (continuous_const.min (oscillation_continuous _ _))) weight_summable weighted_bound

theorem energy_summable (f : C(I,X)) : Summable (fun n => weight n * windowEnergy n f) :=
  weight_summable.of_norm_bounded (fun n => weighted_bound n f)

/-- A strict improvement at one sampled interval strictly lowers the total
energy, provided no interval oscillation increases. -/
theorem energy_strict_decrease {f g : C(I,X)} (hfg : Dominates f g)
    (n : ℕ) (hn : windowEnergy n g < windowEnergy n f) : energy g < energy f := by
  have hle (k : ℕ) : weight k * windowEnergy k g ≤ weight k * windowEnergy k f :=
    mul_le_mul_of_nonneg_left
      (min_le_min_left 1 (hfg (sample (Nat.unpair k).1) (sample (Nat.unpair k).2)))
      (weight_positive k).le
  exact Summable.tsum_lt_tsum hle
    (mul_lt_mul_of_pos_left hn (weight_positive n)) (energy_summable g) (energy_summable f)

/-- Fully specified energy minimizer, with the original nonzero realized class
preserved through compactness. The minimizer is not yet asserted to be simple. -/
theorem exists_least_oscillation_loop {K O : Set BoundarySpace}
    (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O)
    (f : ClosedLoop K) (hf : realizedClass hKO f ≠ 0) :
    ∃ (M : Modulus) (g : ClosedLoop K),
      M.Matches f.val ∧ M.Matches g.val ∧ realizedClass hKO g ≠ 0 ∧
      ∀ h : ClosedLoop K, M.Matches h.val → realizedClass hKO h ≠ 0 →
        energy g.val ≤ energy h.val :=
  exists_protected_minimizer hK hO hKO f hf
    ⟨fun h => energy h.val,energy_continuous.comp continuous_subtype_val⟩

end RauzyN4.R148LoopOscillationEnergy
