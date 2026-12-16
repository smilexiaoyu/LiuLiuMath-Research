import RauzyN4.OriginalRootLC1Final

/-! Post-LC1 interface: the ACTUAL original root has arbitrarily small
compact simply connected neighborhoods. Neighborhood does not mean open:
the set contains an open neighborhood. No ANR, local contractibility,
root-disk or sphere theorem is assumed or inferred here. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.RootNeighborhoods
open Coloured.Common.OriginalLC1
set_option maxHeartbeats 2000000

theorem canonical_simplyConnected (i : CoId) : IsSimplyConnected (K i) := by
  apply simply_connected_iff_loops_nullhomotopic.mpr
  refine ⟨isPathConnected_iff_pathConnectedSpace.mp
    (Coloured.Common.Cofaces.Table.row i).original_carrier_pathConnected,?_⟩
  intro x p
  exact coface_loops_null Coloured.Common.UnionGraphs.Finite.expanded i p

theorem affine_simplyConnected (i : CoId) (n : ℕ) (b : Z4) :
    IsSimplyConnected (affineCarrier i n b) := by
  letI : SimplyConnectedSpace (K i) := canonical_simplyConnected i
  exact (affineHomeomorph i n b).symm.toHomotopyEquiv.simplyConnectedSpace

theorem envelope_simplyConnected (r : Fin 12) (n : ℕ) (B : RootCovers.Label r n) :
    IsSimplyConnected (RootCovers.envelope r n B) := by
  obtain ⟨i,b,he⟩ := RootCovers.envelope_affine r n B
  apply Topology.IsEmbedding.subtypeVal.isSimplyConnected_image.mp
  rw [he]
  exact affine_simplyConnected i n b

theorem envelope_compact (r : Fin 12) (n : ℕ) (B : RootCovers.Label r n) :
    IsCompact (RootCovers.envelope r n B) := by
  obtain ⟨i,b,he⟩ := RootCovers.envelope_affine r n B
  apply Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr
  rw [he]
  exact (K_compact i).image (affineValue_continuous n b)

/-- A single positive inner radius works for every center and all twelve
roots. The intermediate compact carrier itself is simply connected; this
is stronger data than a statement about individually small loop images. -/
theorem uniform_compact_simplyConnected_neighborhoods :
    ∀ ε>0,∃ η>0,∀ r : Fin 12,∀ x : rootContact r,
      ∃ N : Set (rootContact r),IsCompact N ∧ IsSimplyConnected N ∧
        Metric.ball x η ⊆ N ∧ N ⊆ Metric.ball x ε := by
  intro ε hε
  have ht : Tendsto (fun m : ℕ => 36*(1/9:ℝ)^m) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using hp.const_mul 36
  obtain ⟨m,hm⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  choose d hd hcover using (fun r : Fin 12 => RootCovers.lebesgue r (16*m))
  let η := (Finset.univ : Finset (Fin 12)).inf' Finset.univ_nonempty d
  have hη : 0<η := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun r _ => hd r)
  have hηr (r : Fin 12) : η≤d r := Finset.inf'_le d (Finset.mem_univ r)
  refine ⟨η,hη,?_⟩
  intro r x
  obtain ⟨B,hB⟩ := hcover r x
  have hball : Metric.ball x η ⊆ RootCovers.envelope r (16*m) B := by
    intro y hy
    apply RootCovers.open_in_envelope r (16*m) B
    exact hB (lt_of_lt_of_le hy (hηr r))
  have hx : x ∈ RootCovers.envelope r (16*m) B := hball (Metric.mem_ball_self hη)
  refine ⟨RootCovers.envelope r (16*m) B,envelope_compact r _ B,
    envelope_simplyConnected r _ B,hball,?_⟩
  intro y hy
  exact lt_of_le_of_lt (RootCovers.envelope_diameter r m B hy hx) hm

/-- A genuine neighborhood-basis statement in the original root subspace.
There is no claim that N is open or contractible. -/
theorem compact_simplyConnected_neighborhood_basis (r : Fin 12) (x : rootContact r)
    (U : Set (rootContact r)) (hU : U ∈ 𝓝 x) :
    ∃ N ∈ 𝓝 x,IsCompact N ∧ IsSimplyConnected N ∧ N ⊆ U := by
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨η,hη,hN⟩ := uniform_compact_simplyConnected_neighborhoods ε hε
  obtain ⟨N,hcompact,hsimple,hinner,houter⟩ := hN r x
  exact ⟨N,Filter.mem_of_superset (Metric.ball_mem_nhds x hη) hinner,
    hcompact,hsimple,houter.trans hball⟩

/-- Pointwise fundamental groups of each full coface neighborhood vanish.
This uses Mathlib's fundamental group, not an abelianized incidence matrix. -/
theorem envelope_fundamentalGroup_subsingleton (r : Fin 12) (n : ℕ)
    (B : RootCovers.Label r n) (x : RootCovers.envelope r n B) :
    Subsingleton (FundamentalGroup (RootCovers.envelope r n B) x) := by
  letI : SimplyConnectedSpace (RootCovers.envelope r n B) := envelope_simplyConnected r n B
  infer_instance

end RauzyN4.RootNeighborhoods
