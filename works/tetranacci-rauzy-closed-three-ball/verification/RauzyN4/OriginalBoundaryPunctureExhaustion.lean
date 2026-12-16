import RauzyN4.BoundaryGlobalPaths
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Compactness.Compact
import RauzyN4.OriginalBoundaryANR
import RauzyN4.MetricANEOpenSubspace

/-! A concrete compact exhaustion of the puncture of the actual boundary.
The sets below are used only as closed/open metric neighborhoods of a deleted
point.  No ANR, local contractibility, or homology assertion is attached to
the closed stages. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.BoundaryPunctureExhaustion
universe u
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

def puncture (p : BoundarySpace) : Set BoundarySpace := ({p} : Set BoundarySpace)ᶜ

def εn (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

def An (p : BoundarySpace) (n : ℕ) : Set BoundarySpace :=
  {x | εn n ≤ dist x p}

def On (p : BoundarySpace) (n : ℕ) : Set BoundarySpace :=
  {x | εn (n + 1) < dist x p}

theorem εn_pos (n : ℕ) : 0 < εn n := by
  dsimp [εn]
  positivity

theorem εn_succ_lt (n : ℕ) : εn (n + 1) < εn n := by
  dsimp [εn]
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (by norm_num) n) (by norm_num)

theorem εn_antitone : Antitone εn := by
  intro m n hmn
  dsimp [εn]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmn

theorem εn_tendsto_zero : Tendsto εn atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0)
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem continuous_boundary_distance (p : BoundarySpace) :
    Continuous (fun x : BoundarySpace => dist x p) := by
  exact continuous_id.dist continuous_const

theorem isClosed_An (p : BoundarySpace) (n : ℕ) : IsClosed (An p n) := by
  change IsClosed {x : BoundarySpace | εn n ≤ dist x p}
  exact isClosed_le continuous_const (continuous_boundary_distance p)

theorem isOpen_On (p : BoundarySpace) (n : ℕ) : IsOpen (On p n) := by
  change IsOpen {x : BoundarySpace | εn (n + 1) < dist x p}
  exact isOpen_lt continuous_const (continuous_boundary_distance p)

theorem boundarySpace_isCompact : IsCompact (Set.univ : Set BoundarySpace) := by
  letI := boundarySpace_compactSpace
  exact isCompact_univ

theorem isCompact_An (p : BoundarySpace) (n : ℕ) : IsCompact (An p n) := by
  letI := boundarySpace_compactSpace
  exact (isClosed_An p n).isCompact

theorem An_subset_On (p : BoundarySpace) (n : ℕ) : An p n ⊆ On p n := by
  intro x hx
  change εn n ≤ dist x p at hx
  change εn (n + 1) < dist x p
  exact (εn_succ_lt n).trans_le hx

theorem On_subset_An_succ (p : BoundarySpace) (n : ℕ) :
    On p n ⊆ An p (n + 1) := by
  intro x hx
  change εn (n + 1) < dist x p at hx
  change εn (n + 1) ≤ dist x p
  exact hx.le

theorem On_mono {p : BoundarySpace} {m n : ℕ} (hmn : m ≤ n) :
    On p m ⊆ On p n := by
  intro x hx
  change εn (m + 1) < dist x p at hx
  change εn (n + 1) < dist x p
  exact (εn_antitone (Nat.add_le_add_right hmn 1)).trans_lt hx

theorem An_subset_On_subset_An_succ (p : BoundarySpace) (n : ℕ) :
    An p n ⊆ On p n ∧ On p n ⊆ An p (n + 1) :=
  ⟨An_subset_On p n, On_subset_An_succ p n⟩

theorem iUnion_On_eq_puncture (p : BoundarySpace) :
    (⋃ n : ℕ, On p n) = puncture p := by
  ext x
  constructor
  · intro hx
    rcases mem_iUnion.mp hx with ⟨n, hn⟩
    change x ≠ p
    intro hxp
    subst x
    have hlt : εn (n + 1) < 0 := by
      change εn (n + 1) < dist p p at hn
      simpa only [dist_self] using hn
    exact (not_lt_of_ge (εn_pos (n + 1)).le) hlt
  · intro hx
    change x ≠ p at hx
    have hdist : 0 < dist x p := dist_pos.mpr hx
    have hev : ∀ᶠ n : ℕ in atTop, (1 / 2 : ℝ) ^ n < dist x p :=
      εn_tendsto_zero.eventually (eventually_lt_nhds hdist)
    obtain ⟨N, hN⟩ := (eventually_atTop.1 hev)
    refine mem_iUnion.mpr ⟨N, ?_⟩
    change εn (N + 1) < dist x p
    exact hN (N + 1) (Nat.le_succ N)

theorem compact_subset_On {p : BoundarySpace} {K : Set BoundarySpace}
    (hK : IsCompact K) (hKp : K ⊆ puncture p) :
    ∃ n : ℕ, K ⊆ On p n := by
  apply hK.elim_directed_cover (On p) (fun n => isOpen_On p n) ?_ ?_
  · intro x hx
    rw [iUnion_On_eq_puncture p]
    exact hKp hx
  · intro m n
    refine ⟨max m n, ?_, ?_⟩
    · exact On_mono (Nat.le_max_left m n)
    · exact On_mono (Nat.le_max_right m n)

/-- Open subsets inherit the actual-boundary ANE; the closed compact stages
above are deliberately not declared ANR. -/
theorem boundary_open_metricANE (U : Set BoundarySpace) (hU : IsOpen U) :
    ANR.MetricANE.{0,u} U :=
  ANR.metricANE_open_subspace BoundaryANR.original_boundary_metricANE U hU

theorem puncture_metricANE (p : BoundarySpace) : ANR.MetricANE.{0,u} (puncture p) :=
  boundary_open_metricANE (puncture p) isOpen_compl_singleton

theorem puncture_metricANR (p : BoundarySpace) : ANR.MetricANR.{0,u} (puncture p) :=
  ANR.metricANE_implies_ANR (puncture_metricANE p)

theorem On_metricANR (p : BoundarySpace) (n : ℕ) : ANR.MetricANR.{0,u} (On p n) :=
  ANR.metricANE_implies_ANR (boundary_open_metricANE (On p n) (isOpen_On p n))

/-- Every compact support in the actual point deletion is contained in an
actual open ANR stage of the explicit, increasing exhaustion. -/
theorem compact_support_in_open_ANR {p : BoundarySpace} {K : Set BoundarySpace}
    (hK : IsCompact K) (hKp : K ⊆ puncture p) :
    ∃ n : ℕ, K ⊆ On p n ∧ ANR.MetricANR.{0,u} (On p n) := by
  obtain ⟨n,hn⟩ := compact_subset_On hK hKp
  exact ⟨n,hn,On_metricANR p n⟩

end RauzyN4.BoundaryPunctureExhaustion
