import RauzyN4.R148LiteralMacroVertexOracle
import Mathlib.Analysis.Normed.Group.Bounded
set_option Elab.async false

/- BEGIN R148NormalizedMacroRecursion -/
section OriginR148NormalizedMacroRecursion

/-!
The exact normalization of the original finite seven-edge macro carriers.
The integer addresses and finite descendant sets used here are precisely
those used by the vertex oracle.
-/

noncomputable section

open Set

namespace RauzyN4.R148NormalizedMacroRecursion

open R148SteppedSurfaceProjection R148LiteralMacroVertexOracle Coloured

set_option autoImplicit false
set_option maxHeartbeats 2500000

abbrev MacroAddress := R148LiteralMacroVertexOracle.Address
abbrev Family := Fin 4 → Set R4

def facePrototype (i : Fin 4) : Set R4 := P '' facet 0 i

def normalized (s : MacroAddress) (n : ℕ) : Set R4 :=
  (H^[n]) '' (P '' macroCarrier s n)

def target (s : MacroAddress) : Set R4 :=
  (fun u : R4 => P (latticeVec s.1) + u) '' tile s.2

def leafValue (n : ℕ) (t : MacroAddress) (u : R4) : R4 :=
  (H^[n]) (P (latticeVec t.1) + u)

def leaves (s : MacroAddress) (n : ℕ) (A : Family) : Set R4 :=
  {x | ∃ t ∈ R148LiteralMacroVertexOracle.tiles s n, ∃ u ∈ A t.2, leafValue n t u = x}

def graphStep (A : Family) (i : Fin 4) : Set R4 :=
  ⋃ e : Fin 7, ⋃ (_ : edgeSource e = i), digitMap (edgeDigit e) '' A (edgeTarget e)

theorem mem_graphStep {A : Family} {i : Fin 4} {x : R4} :
    x ∈ graphStep A i ↔ ∃ e : Fin 7, edgeSource e = i ∧
      ∃ u ∈ A (edgeTarget e), digitMap (edgeDigit e) u = x := by
  constructor
  · intro hx
    obtain ⟨e, he, h⟩ := mem_iUnion₂.mp hx
    exact ⟨e, he, h⟩
  · rintro ⟨e, he, h⟩
    exact mem_iUnion₂.mpr ⟨e, he, h⟩

theorem leafValue_step (n : ℕ) (t : MacroAddress) (e : Fin 7) (u : R4) :
    leafValue (n + 1) (step t.1 e, edgeTarget e) u =
      leafValue n t (digitMap (edgeDigit e) u) := by
  have center : H (P (latticeVec (step t.1 e))) = P (latticeVec t.1) +
      (if edgeDigit e then (1 : ℝ) else 0) • v := by
    simpa only [step, Bool.false_eq_true, ite_false, sub_zero] using
      carryNext_projection t.1 (edgeDigit e) false
  change (H^[n+1]) (P (latticeVec (step t.1 e)) + u) = _
  rw [Function.iterate_succ_apply, H_add, center, add_assoc] <;> rfl

theorem leaves_succ (s : MacroAddress) (n : ℕ) (A : Family) :
    leaves s (n+1) A = leaves s n (graphStep A) := by
  ext x
  constructor
  · rintro ⟨b, hb, u, hu, rfl⟩
    obtain ⟨t, ht, hb'⟩ := Finset.mem_biUnion.mp hb
    obtain ⟨e, he, eq⟩ := (mem_outgoing_iff t b).mp hb'
    subst b
    exact ⟨t, ht, digitMap (edgeDigit e) u, mem_graphStep.mpr ⟨e, he, u, hu, rfl⟩,
      (leafValue_step n t e u).symm⟩
  · rintro ⟨t, ht, u, hu, rfl⟩
    obtain ⟨e, he, v', hv, rfl⟩ := mem_graphStep.mp hu
    refine ⟨(step t.1 e, edgeTarget e),
      Finset.mem_biUnion.mpr ⟨t, ht, (mem_outgoing_iff _ _).mpr ⟨e, he, rfl⟩⟩,
      v', hv, leafValue_step n t e v'⟩

theorem leaves_zero (s : MacroAddress) (A : Family) :
    leaves s 0 A = (fun u : R4 => P (latticeVec s.1) + u) '' A s.2 := by
  ext x
  constructor
  · rintro ⟨t, ht, u, hu, he⟩
    have eq : t = s := by simpa [R148LiteralMacroVertexOracle.tiles] using ht
    subst t
    exact ⟨u, hu, he⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨s, by simp [R148LiteralMacroVertexOracle.tiles], u, hu, rfl⟩

theorem leaves_eq_graph_iterates (s : MacroAddress) (n : ℕ) (A : Family) :
    leaves s n A = (fun u : R4 => P (latticeVec s.1) + u) '' ((graphStep^[n]) A) s.2 := by
  induction n generalizing A with
  | zero => exact leaves_zero s A
  | succ n ih => rw [leaves_succ, Function.iterate_succ_apply, ih]

theorem graphStep_tile : graphStep tile = tile := by
  funext i
  exact (seven_edge_equation i).symm

theorem leaves_tile_eq_target (s : MacroAddress) (n : ℕ) : leaves s n tile = target s := by
  induction n with
  | zero => exact leaves_zero s tile
  | succ n ih => rw [leaves_succ, graphStep_tile, ih]

private theorem facet_offset (q : Z4) (i : Fin 4) (x : R4) :
    x ∈ facet q i ↔ x - latticeVec q ∈ facet 0 i := by
  simp only [facet, mem_setOf_eq, Pi.sub_apply, Pi.zero_apply, Int.cast_zero,
    zero_add, latticeVec]
  constructor <;> rintro ⟨h, f⟩ <;> constructor
  · intro k
    constructor <;> linarith [(h k).1, (h k).2]
  · linarith
  · intro k
    constructor <;> linarith [(h k).1, (h k).2]
  · linarith

theorem normalized_eq_leaves (s : MacroAddress) (n : ℕ) :
    normalized s n = leaves s n facePrototype := by
  ext x
  constructor
  · rintro ⟨_, ⟨w, ⟨t, ht, hw⟩, rfl⟩, rfl⟩
    refine ⟨t, ht, P (w - latticeVec t.1),
      ⟨w - latticeVec t.1, (facet_offset _ _ _).mp hw, rfl⟩, ?_⟩
    change (H^[n]) (P (latticeVec t.1) + P (w - latticeVec t.1)) = (H^[n]) (P w)
    rw [P_sub]
    congr 1
    abel
  · rintro ⟨t, ht, _, ⟨w, hw, rfl⟩, rfl⟩
    have hcancel : latticeVec t.1 + w - latticeVec t.1 = w := by abel
    refine ⟨P (latticeVec t.1 + w), ⟨latticeVec t.1 + w, ⟨t, ht,
      (facet_offset _ _ _).mpr (by simpa only [hcancel] using hw)⟩, rfl⟩, ?_⟩
    change (H^[n]) (P (latticeVec t.1 + w)) = _
    rw [P_add] <;> rfl

theorem normalized_eq_translate_graph (s : MacroAddress) (n : ℕ) :
    normalized s n = (fun u : R4 => P (latticeVec s.1) + u) ''
      ((graphStep^[n]) facePrototype) s.2 := by
  rw [normalized_eq_leaves, leaves_eq_graph_iterates]

private theorem latticeVec_zero : latticeVec (0 : Z4) = 0 := by
  funext k
  simp [latticeVec]

theorem normalized_zeroRoot (i : Fin 4) (n : ℕ) :
    normalized (0,i) n = ((graphStep^[n]) facePrototype) i := by
  rw [normalized_eq_translate_graph]
  simp only [latticeVec_zero, P_zero, zero_add, image_id']

theorem target_zeroRoot (i : Fin 4) : target (0,i) = tile i := by
  simp only [target, latticeVec_zero, P_zero, zero_add, image_id']

theorem normalized_recursion (i : Fin 4) (n : ℕ) :
    normalized (0,i) (n+1) = ⋃ e : Fin 7, ⋃ (_ : edgeSource e = i),
      digitMap (edgeDigit e) '' normalized (0,edgeTarget e) n := by
  simp only [normalized_zeroRoot, Function.iterate_succ_apply'] <;> rfl

theorem normalized_translate (s : MacroAddress) (n : ℕ) :
    normalized s n = (fun u : R4 => P (latticeVec s.1) + u) '' normalized (0,s.2) n := by
  rw [normalized_eq_translate_graph, normalized_zeroRoot]

end RauzyN4.R148NormalizedMacroRecursion
end
end OriginR148NormalizedMacroRecursion
/- END R148NormalizedMacroRecursion -/

/- BEGIN R148NormalizedMacroLimit -/
section OriginR148NormalizedMacroLimit

/-!
Two-sided exponential convergence of the actual normalized finite macro
carriers to their literal translated original coloured tiles. Both points
in each estimate use exactly the same terminal integer address.
-/

noncomputable section

open Set Filter Topology

namespace RauzyN4.R148NormalizedMacroLimit

open R148SteppedSurfaceProjection R148NormalizedMacroRecursion Coloured

set_option autoImplicit false
set_option maxHeartbeats 3000000

def residualBound : ℝ := 1 + ∑ j : Fin 16, ‖Hn j.val‖

theorem residualBound_pos : 0 < residualBound := by unfold residualBound; positivity

private theorem block_norm {x : R4} (hx : x ∈ stablePlane) (q : ℕ) :
    ‖(H^[16*q]) x‖ ≤ (1 / 9 : ℝ)^q * ‖x‖ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Nat.add_comm (16*q) 16, Function.iterate_add_apply]
    calc
      ‖(H^[16]) ((H^[16*q]) x)‖ ≤ (1 / 9 : ℝ) * ‖(H^[16*q]) x‖ :=
        H_sixteen_norm (iterate_mem_plane hx _)
      _ ≤ (1 / 9 : ℝ) * ((1 / 9 : ℝ)^q * ‖x‖) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (1 / 9 : ℝ)^(q+1) * ‖x‖ := by rw [pow_succ]; ring

/-- The original norm with its paid 16-step contraction, uniformly for all stable vectors. -/
theorem iterate_stable_bound {x : R4} (hx : x ∈ stablePlane) (n : ℕ) :
    ‖(H^[n]) x‖ ≤ (1 / 9 : ℝ)^(n/16) * (residualBound * ‖x‖) := by
  let r : Fin 16 := ⟨n%16, Nat.mod_lt _ (by decide)⟩
  have small : ‖Hn r.val‖ ≤ residualBound := by
    have h : ‖Hn r.val‖ ≤ ∑ j : Fin 16, ‖Hn j.val‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (Hn j.val)) (Finset.mem_univ r)
    unfold residualBound
    linarith
  have hr : ‖(H^[r.val]) x‖ ≤ residualBound * ‖x‖ := by
    have op : ‖(H^[r.val]) x‖ ≤ ‖Hn r.val‖ * ‖x‖ := by
      simpa only [Hn_apply] using (Hn r.val).le_opNorm x
    exact op.trans (mul_le_mul_of_nonneg_right small (norm_nonneg _))
  have hn : 16*(n/16) + r.val = n := by dsimp [r]; omega
  calc
    ‖(H^[n]) x‖ = ‖(H^[16*(n/16)]) ((H^[r.val]) x)‖ := by
      rw [← Function.iterate_add_apply, hn]
    _ ≤ (1 / 9 : ℝ)^(n/16) * ‖(H^[r.val]) x‖ :=
      block_norm (iterate_mem_plane hx r.val) (n/16)
    _ ≤ _ := mul_le_mul_of_nonneg_left hr (by positivity)

private theorem facet_zero_subset_cube (i : Fin 4) :
    facet 0 i ⊆ Icc (0 : R4) 1 := by
  intro x hx
  refine ⟨fun k => ?_, fun k => ?_⟩
  · simpa using (hx.1 k).1
  · simpa using (hx.1 k).2

theorem facePrototype_compact (i : Fin 4) : IsCompact (facePrototype i) := by
  have eqn : facet 0 i = Icc (0 : R4) 1 ∩ {x : R4 | x i = 0} := by
    ext x
    constructor
    · intro hx
      exact ⟨facet_zero_subset_cube i hx, by simpa using hx.2⟩
    · rintro ⟨⟨hl, hu⟩, hf⟩
      exact ⟨fun k => by simpa using And.intro (hl k) (hu k), by simpa using hf⟩
  rw [facePrototype, eqn]
  exact (isCompact_Icc.inter_right (isClosed_eq (continuous_apply i) continuous_const)).image
    continuous_P

theorem facePrototype_zero_mem (i : Fin 4) : (0 : R4) ∈ facePrototype i :=
  ⟨0, by simp [facet], P_zero⟩

theorem normalized_compact (s : MacroAddress) (n : ℕ) : IsCompact (normalized s n) := by
  have roots : ∀ m : ℕ, ∀ i : Fin 4, IsCompact (normalized (0,i) m) := by
    intro m
    induction m with
    | zero => intro i; rw [normalized_zeroRoot]; exact facePrototype_compact i
    | succ m ih =>
      intro i
      rw [normalized_recursion]
      exact isCompact_iUnion fun e : Fin 7 => isCompact_iUnion fun _ : edgeSource e = i =>
        (ih (edgeTarget e)).image (continuous_const.add continuous_H)
  rw [normalized_translate]
  exact (roots n s.2).image (continuous_const.add continuous_id)

private theorem prototype_tile_bound :
    ∃ R : ℝ, 0 < R ∧ ∀ i : Fin 4,
      (∀ x ∈ facePrototype i, ‖x‖ ≤ R) ∧ (∀ x ∈ tile i, ‖x‖ ≤ R) := by
  have hc : IsCompact (originalTile ∪ P '' Icc (0 : R4) 1) :=
    originalTile_isCompact.union (isCompact_Icc.image continuous_P)
  obtain ⟨R, hR, bound⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨R, hR, fun i => ⟨?_, ?_⟩⟩
  · rintro x ⟨u, hu, rfl⟩
    exact bound _ (Or.inr ⟨u, facet_zero_subset_cube i hu, rfl⟩)
  · intro x hx
    exact bound x (Or.inl (tile_subset i hx))

theorem leaf_difference (n : ℕ) (t : MacroAddress) (u v' : R4) :
    leafValue n t u - leafValue n t v' = (H^[n]) (u-v') := by
  unfold leafValue
  rw [← iterate_sub]
  congr 1
  abel

private theorem leaf_dist {R : ℝ}
    (bound : ∀ i : Fin 4,
      (∀ x ∈ facePrototype i, ‖x‖ ≤ R) ∧ (∀ x ∈ tile i, ‖x‖ ≤ R))
    (n : ℕ) (t : MacroAddress) {u v' : R4}
    (hu : u ∈ facePrototype t.2) (hv : v' ∈ tile t.2) :
    dist (leafValue n t u) (leafValue n t v') ≤
      (1 / 9 : ℝ)^(n/16) * (residualBound * (2*R)) := by
  have hup : u ∈ stablePlane := by
    obtain ⟨w, _, rfl⟩ := hu
    exact total_P w
  have hvp := originalTile_subset_plane (tile_subset t.2 hv)
  have hd : ‖u-v'‖ ≤ 2*R := by
    linarith [norm_sub_le u v', (bound t.2).1 u hu, (bound t.2).2 v' hv]
  rw [dist_eq_norm, leaf_difference]
  exact (iterate_stable_bound (stable_difference hup hvp) n).trans
    (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hd residualBound_pos.le) (by positivity))

/-- One constant handles every integer translate, every colour, both directions, and every depth. -/
theorem normalized_block_error :
    ∃ D : ℝ, 0 < D ∧ ∀ (s : MacroAddress) (n : ℕ),
      (∀ x ∈ normalized s n, ∃ y ∈ target s, dist x y ≤ (1 / 9 : ℝ)^(n/16) * D) ∧
      (∀ y ∈ target s, ∃ x ∈ normalized s n, dist x y ≤ (1 / 9 : ℝ)^(n/16) * D) := by
  obtain ⟨R, hR, bound⟩ := prototype_tile_bound
  refine ⟨residualBound * (2*R), mul_pos residualBound_pos (by positivity), fun s n => ⟨?_, ?_⟩⟩
  · intro x hx
    obtain ⟨t, ht, u, hu, rfl⟩ := (normalized_eq_leaves s n).subset hx
    obtain ⟨v', hv⟩ := tile_nonempty t.2
    exact ⟨leafValue n t v', (leaves_tile_eq_target s n).subset ⟨t, ht, v', hv, rfl⟩,
      leaf_dist bound n t hu hv⟩
  · intro y hy
    obtain ⟨t, ht, v', hv, rfl⟩ := (leaves_tile_eq_target s n).symm.subset hy
    exact ⟨leafValue n t 0, (normalized_eq_leaves s n).symm.subset
      ⟨t, ht, 0, facePrototype_zero_mem t.2, rfl⟩, leaf_dist bound n t (facePrototype_zero_mem t.2) hv⟩

theorem normalized_nonempty (s : MacroAddress) (n : ℕ) : (normalized s n).Nonempty := by
  obtain ⟨_, _, h⟩ := normalized_block_error
  obtain ⟨y, hy⟩ := tile_nonempty s.2
  obtain ⟨x, hx, _⟩ := (h s n).2 (P (latticeVec s.1) + y) ⟨y, hy, rfl⟩
  exact ⟨x, hx⟩

theorem normalized_subset_plane (s : MacroAddress) (n : ℕ) : normalized s n ⊆ stablePlane := by
  rintro _ ⟨_, ⟨w, _, rfl⟩, rfl⟩
  exact iterate_mem_plane (total_P w) n

theorem normalized_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (i : Fin 4) (x : R4),
      x ∈ normalized (0,i) n → ‖x‖ ≤ B := by
  obtain ⟨R, hR, bound⟩ := prototype_tile_bound
  obtain ⟨D, hD, near⟩ := normalized_block_error
  refine ⟨D+R, add_pos hD hR, ?_⟩
  intro n i x hx
  obtain ⟨y, hy, hd⟩ := (near (0,i) n).1 x hx
  rw [target_zeroRoot] at hy
  have pw : (1 / 9 : ℝ)^(n/16) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hd' := hd.trans (show (1 / 9 : ℝ)^(n/16) * D ≤ D by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right pw hD.le)
  have ht : ‖x‖ ≤ ‖x-y‖ + ‖y‖ := by
    simpa only [sub_add_cancel] using norm_add_le (x-y) y
  rw [dist_eq_norm] at hd'
  linarith [(bound i).2 y hy]

/-- The uniform ancestor estimate for all subsequent geometries of a given integer address. -/
theorem normalized_anchor_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : MacroAddress) (j n : ℕ) (x : R4),
      x ∈ (H^[j]) '' normalized s n →
      dist x ((H^[j]) (P (latticeVec s.1))) ≤ (1 / 9 : ℝ)^(j/16) * C := by
  obtain ⟨B, hB, bound⟩ := normalized_bounded
  refine ⟨residualBound * B, mul_pos residualBound_pos hB, ?_⟩
  rintro s j n _ ⟨w, hw, rfl⟩
  obtain ⟨u, hu, rfl⟩ := (normalized_translate s n).subset hw
  have eqn : (H^[j]) (P (latticeVec s.1) + u) - (H^[j]) (P (latticeVec s.1)) = (H^[j]) u := by
    rw [iterate_add]
    abel
  rw [dist_eq_norm, eqn]
  exact (iterate_stable_bound (normalized_subset_plane (0,s.2) n hu) j).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bound n s.2 u hu)
      residualBound_pos.le) (by positivity))

theorem normalized_tends_to_targets (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ s : MacroAddress,
      (∀ x ∈ normalized s n, ∃ y ∈ target s, dist x y < ε) ∧
      (∀ y ∈ target s, ∃ x ∈ normalized s n, dist x y < ε) := by
  obtain ⟨D, _, h⟩ := normalized_block_error
  have hg : Tendsto (fun k : ℕ => (1 / 9 : ℝ)^k * D) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1/9) (by norm_num : (1/9 : ℝ) < 1)).mul_const D
  have small : ∀ᶠ k : ℕ in atTop, (1 / 9 : ℝ)^k * D < ε :=
    hg.eventually (show ∀ᶠ z : ℝ in 𝓝 0, z < ε from Iio_mem_nhds hε)
  obtain ⟨k, hk⟩ := eventually_atTop.mp small
  refine ⟨16*k, ?_⟩
  intro n hn s
  have hn' : k ≤ n/16 := by omega
  constructor
  · intro x hx
    obtain ⟨y, hy, hd⟩ := (h s n).1 x hx
    exact ⟨y, hy, hd.trans_lt (hk _ hn')⟩
  · intro y hy
    obtain ⟨x, hx, hd⟩ := (h s n).2 y hy
    exact ⟨x, hx, hd.trans_lt (hk _ hn')⟩

/-- The explicit original tile at each zero-based colour, with a single depth threshold. -/
theorem normalized_tends_to_coloured_tiles (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ i : Fin 4,
      (∀ x ∈ (H^[n]) '' (P '' R148LiteralMacroVertexOracle.macroCarrier (0,i) n),
        ∃ y ∈ Coloured.tile i, dist x y < ε) ∧
      (∀ y ∈ Coloured.tile i, ∃ x ∈ (H^[n]) '' (P '' R148LiteralMacroVertexOracle.macroCarrier (0,i) n),
        dist x y < ε) := by
  obtain ⟨N, hN⟩ := normalized_tends_to_targets ε hε
  refine ⟨N, fun n hn i => ?_⟩
  simpa only [normalized, target_zeroRoot] using hN n hn (0,i)

end RauzyN4.R148NormalizedMacroLimit
end
end OriginR148NormalizedMacroLimit
/- END R148NormalizedMacroLimit -/
