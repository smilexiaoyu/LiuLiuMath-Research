import RauzyN4.RootConnected

/-! Local connectedness of complete root carriers, using their whole finite
covers at every depth. No finite graph is substituted for the original set. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 3000000

/-- A reusable finite-cover criterion for local connectedness. -/
theorem locallyConnected_of_small_finite_covers {X : Type*} [MetricSpace X]
    (Idx : ℕ → Type*) [∀ n, Fintype (Idx n)] (C : ∀ n, Idx n → Set X)
    (hclosed : ∀ n i, IsClosed (C n i))
    (hconnected : ∀ n i, IsPreconnected (C n i))
    (hcover : ∀ n x, ∃ i, x ∈ C n i)
    (hsmall : ∀ ε > 0, ∃ n, ∀ i, ∀ x ∈ C n i, ∀ y ∈ C n i, dist x y < ε) :
    LocallyConnectedSpace X := by
  classical
  rw [locallyConnectedSpace_iff_connected_subsets]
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
  · apply isPreconnected_of_forall x
    rintro y ⟨i,hxi,hyi⟩
    exact ⟨C n i,fun z hz => ⟨i,hxi,hz⟩,hxi,hyi,hconnected n i⟩
  · rintro y ⟨i,hxi,hyi⟩
    exact hball (hn i y hyi x hxi)

def coreWordSet : (n : ℕ) → Fin 10 → (Fin n → Fin 3) → Set R4
  | 0,i,_ => coreSet i
  | n+1,i,w => branchAffine (pairLabel (coreEdge i (w 0))) ''
      coreWordSet n (coreNext i (w 0)) (Fin.tail w)

theorem coreWordSet_subset (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) : coreWordSet n i w ⊆ coreSet i := by
  induction n generalizing i with
  | zero => exact Subset.rfl
  | succ n ih =>
    rintro x ⟨y,hy,rfl⟩
    exact coreChild_subset i (w 0) ⟨y,ih _ _ hy,rfl⟩

theorem coreWordSet_compact (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) : IsCompact (coreWordSet n i w) := by
  induction n generalizing i with
  | zero => exact pairSet_compact _
  | succ n ih => exact (ih _ _).image (continuous_branchAffine _)

theorem coreWordSet_connected (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3) : IsConnected (coreWordSet n i w) := by
  induction n generalizing i with
  | zero => exact coreSet_isConnected i
  | succ n ih => exact (ih _ _).image _ (continuous_branchAffine _).continuousOn

theorem coreWordSet_cover (n : ℕ) (i : Fin 10) {x : R4} (hx : x ∈ coreSet i) :
    ∃ w : Fin n → Fin 3,x ∈ coreWordSet n i w := by
  induction n generalizing i x with
  | zero => exact ⟨Fin.elim0,hx⟩
  | succ n ih =>
    rw [coreSet_children i] at hx
    obtain ⟨k,y,hy,hxy⟩ := mem_iUnion.mp hx
    obtain ⟨w,hw⟩ := ih _ hy
    refine ⟨Fin.cons k w,?_⟩
    exact ⟨y,hw,hxy⟩

theorem coreWordSet_difference (n : ℕ) (i : Fin 10) (w : Fin n → Fin 3)
    {x y : R4} (hx : x ∈ coreWordSet n i w) (hy : y ∈ coreWordSet n i w) :
    ∃ z ∈ stablePlane,‖z‖ ≤ 18 ∧ x-y=(H^[n]) z := by
  induction n generalizing i x y with
  | zero =>
    exact ⟨x-y,stable_difference (pairSet_plane _ hx) (pairSet_plane _ hy),
      tile_difference_norm (pairSet_subset_tile _ hx) (pairSet_subset_tile _ hy),rfl⟩
  | succ n ih =>
    obtain ⟨a,ha,rfl⟩ := hx
    obtain ⟨b,hb,rfl⟩ := hy
    obtain ⟨z,hz,hbnd,he⟩ := ih _ _ ha hb
    exact ⟨z,hz,hbnd,by rw [branch_difference,he,Function.iterate_succ_apply']⟩

theorem coreWordSet_diameter (n : ℕ) (i : Fin 10) (w : Fin (16*n) → Fin 3)
    {x y : R4} (hx : x ∈ coreWordSet (16*n) i w) (hy : y ∈ coreWordSet (16*n) i w) :
    dist x y ≤ (1/9 : ℝ)^n*18 := by
  obtain ⟨z,hz,hb,he⟩ := coreWordSet_difference _ _ _ hx hy
  rw [dist_eq_norm,he]
  exact (H_block_norm n hz).trans (mul_le_mul_of_nonneg_left hb (by positivity))

def coreRelativePiece (i : Fin 10) (n : ℕ) (w : Fin (16*n) → Fin 3) : Set (coreSet i) :=
  Subtype.val ⁻¹' coreWordSet (16*n) i w

theorem coreRelativePiece_image (i : Fin 10) (n : ℕ) (w : Fin (16*n) → Fin 3) :
    Subtype.val '' coreRelativePiece i n w=coreWordSet (16*n) i w := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    exact ⟨⟨x,coreWordSet_subset _ _ _ hx⟩,hx,rfl⟩

theorem coreSet_locallyConnectedSpace (i : Fin 10) : LocallyConnectedSpace (coreSet i) := by
  apply locallyConnected_of_small_finite_covers (fun n => Fin (16*n) → Fin 3) (coreRelativePiece i)
  · intro n w
    exact (coreWordSet_compact _ _ _).isClosed.preimage continuous_subtype_val
  · intro n w
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [coreRelativePiece_image]
    exact (coreWordSet_connected _ _ _).isPreconnected
  · intro n x
    obtain ⟨w,hw⟩ := coreWordSet_cover (16*n) i x.property
    exact ⟨w,hw⟩
  · intro ε hε
    have hp : Tendsto (fun n : ℕ => (1/9 : ℝ)^n*18) atTop (𝓝 (0 : ℝ)) := by
      have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9 : ℝ)|<1)
      simpa using h.mul_const 18
    obtain ⟨n,hn⟩ := (hp.eventually (Iio_mem_nhds hε)).exists
    refine ⟨n,?_⟩
    intro w x hx y hy
    exact lt_of_le_of_lt (coreWordSet_diameter n i w hx hy) hn

end RauzyN4
