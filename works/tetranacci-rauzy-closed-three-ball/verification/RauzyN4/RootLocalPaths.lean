import RauzyN4.RootLocalTopology
import RauzyN4.ContinuumPathLimit

/-! Actual uniformly small paths in every original root contact. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

/-- A reusable finite-cover criterion for local connectedness. -/
theorem small_path_neighborhoods_of_finite_covers {X : Type*} [MetricSpace X]
    (Idx : ℕ → Type*) [∀ n, Fintype (Idx n)] (C : ∀ n, Idx n → Set X)
    (hclosed : ∀ n i, IsClosed (C n i))
    (hconnected : ∀ n i, IsPathConnected (C n i))
    (hcover : ∀ n x, ∃ i, x ∈ C n i)
    (hsmall : ∀ ε > 0, ∃ n, ∀ i, ∀ x ∈ C n i, ∀ y ∈ C n i, dist x y < ε) :
    ∀ x : X,∀ U ∈ 𝓝 x,∃ V ∈ 𝓝 x,IsPathConnected V ∧ V ⊆ U := by
  classical
  intro x U hU
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨n,hn⟩ := hsmall ε hε
  let V : Set X := {y | ∃ i, x ∈ C n i ∧ y ∈ C n i}
  let W : Set X := ⋃ i : {i : Idx n // x ∉ C n i}, C n i.val
  have hW : IsClosed W := isClosed_iUnion_of_finite (fun i => hclosed n i.val)
  have hxW : x ∈ Wᶜ := by
    intro hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact i.property hi
  have hV : V ∈ 𝓝 x := by
    apply Filter.mem_of_superset (hW.isOpen_compl.mem_nhds hxW)
    intro y hy
    obtain ⟨i,hi⟩ := hcover n y
    by_cases hx : x ∈ C n i
    · exact ⟨i,hx,hi⟩
    · exact (hy (mem_iUnion.mpr ⟨⟨i,hx⟩,hi⟩)).elim
  refine ⟨V,hV,?_,?_⟩
  · obtain ⟨i,hi⟩ := hcover n x
    refine ⟨x,⟨i,hi,hi⟩,?_⟩
    rintro y ⟨j,hxj,hyj⟩
    exact ((hconnected n j).joinedIn x hxj y hyj).mono (fun z hz => ⟨j,hxj,hz⟩)
  · rintro y ⟨i,hxi,hyi⟩
    exact hball (hn i y hyi x hxi)

theorem coreSet_isPathConnected (i : Fin 10) : IsPathConnected (coreSet i) := by
  letI := coreSet_locallyConnectedSpace i
  exact Continuum.isPathConnected_of_compact_locallyConnected (pairSet_compact _) (coreSet_isConnected i)

theorem coreWordSet_pathConnected (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) : IsPathConnected (coreWordSet n i w) := by
  induction n generalizing i with
  | zero => exact coreSet_isPathConnected i
  | succ n ih => exact (ih _ _).image (continuous_branchAffine _)

theorem coreRelativePiece_pathConnected (i : Fin 10) (n : ℕ) (w : Fin (16*n) → Fin 3) :
    IsPathConnected (coreRelativePiece i n w) := by
  have h := (coreWordSet_pathConnected (16*n) i w)
  have he : Subtype.val '' coreRelativePiece i n w=coreWordSet (16*n) i w := coreRelativePiece_image i n w
  rw [← he] at h
  exact (Topology.IsEmbedding.subtypeVal.isPathConnected_iff).mpr h

theorem coreSet_small_path_neighborhoods (i : Fin 10) :
    ∀ x : coreSet i,∀ U ∈ 𝓝 x,∃ V ∈ 𝓝 x,IsPathConnected V ∧ V ⊆ U := by
  apply small_path_neighborhoods_of_finite_covers (fun n => Fin (16*n) → Fin 3) (coreRelativePiece i)
  · intro n w
    exact (coreWordSet_compact _ _ _).isClosed.preimage continuous_subtype_val
  · exact coreRelativePiece_pathConnected i
  · intro n x
    obtain ⟨w,hw⟩ := coreWordSet_cover (16*n) i x.property
    exact ⟨w,hw⟩
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    exact ⟨n,fun w x hx y hy => lt_of_le_of_lt (coreWordSet_diameter n i w hx hy) hn⟩

theorem coreSet_locallyPathConnectedSpace (i : Fin 10) : LocallyPathConnectedSpace (coreSet i) := by
  refine ⟨fun x => ⟨fun U => ?_⟩⟩
  constructor
  · intro hU
    obtain ⟨V,hV,hpath,hsub⟩ := coreSet_small_path_neighborhoods i x U hU
    exact ⟨V,⟨hV,hpath⟩,hsub⟩
  · rintro ⟨V,⟨hV,_⟩,hsub⟩
    exact Filter.mem_of_superset hV hsub

theorem rootContact_isPathConnected (r : Fin 12) : IsPathConnected (rootContact r) := by
  letI := rootContact_locallyConnectedSpace r
  exact Continuum.isPathConnected_of_compact_locallyConnected (rootContact_isCompact r) (rootContact_isConnected r)

theorem rootContact_locallyPathConnectedSpace (r : Fin 12) : LocallyPathConnectedSpace (rootContact r) := by
  letI := coreSet_locallyPathConnectedSpace (rootCoreIndex r)
  exact (rootCoreHomeomorph r).isQuotientMap.locallyPathConnectedSpace

end RauzyN4
