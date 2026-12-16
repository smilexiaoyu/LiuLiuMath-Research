import RauzyN4.R148ActualRecursivePortDecomposition
import RauzyN4.R148ActualStoppingLayerHit
import Mathlib.Topology.LocallyFinite
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

Actual open-port support geometry.  The full fixed point and its unselected
complete-cell alias are retained.  The open port is forward invariant; the
WHOLE iterated closed pieces are locally finite away from that fixed point,
and hence on the actual open port.  No port connectedness, Peano property,
open-side pi1 vanishing, collar, or loop filling is inferred.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.R148ActualRecursiveOpenPortGeometry
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000

open RauzyN4.OriginalStopping
open RauzyN4.R148ActualRecursivePortAffine
open RauzyN4.R148ActualRecursivePortInvariance
open RauzyN4.R148ActualRecursivePortDecomposition

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G
abbrev Blocks := OriginalStopping.Blocks

/- The image of the whole selected pair is the smaller selected pair.
   Ordinary homeomorphism interior transport suffices here. -/
theorem g_image_pair_union :
    g '' (A ∪ B) = cellB1110 [] ∪ A := by
  rw [image_union]
  change g '' cellA [] ∪ g '' cellB [] = cellB1110 [] ∪ A
  rw [g_image_cellA, g_image_cellB]
  rfl

theorem g_image_pair_union_subset : g '' (A ∪ B) ⊆ A ∪ B := by
  rw [g_image_pair_union]
  intro x hx
  rcases hx with hx | hx
  · exact Or.inr (childB1110_subset_B hx)
  · exact Or.inl hx

theorem g_image_open_port_subset : g '' PortG ⊆ PortG := by
  rintro y ⟨x, hx, rfl⟩
  refine ⟨g_image_F_subset_F ⟨x, hx.1, rfl⟩, ?_⟩
  have him : g x ∈ g '' interior (A ∪ B) := ⟨x, hx.2, rfl⟩
  rw [g.image_interior] at him
  exact interior_mono g_image_pair_union_subset him

theorem iterate_image_open_port_subset (j : ℕ) : (g^[j]) '' PortG ⊆ PortG := by
  induction j with
  | zero =>
      rintro y ⟨x, hx, rfl⟩
      exact hx
  | succ j ih =>
      calc
        (g^[j+1]) '' PortG = (g^[j]) '' (g '' PortG) :=
          iterate_succ_image j PortG
        _ ⊆ (g^[j]) '' PortG := image_mono g_image_open_port_subset
        _ ⊆ PortG := ih

/- Literal same-layer representation of the unequal-length coarse pair. -/
theorem aBlocks_stopsAt_seven : StopsAt 7 aBlocks := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem bBlocks_stopsAt_five : StopsAt 5 bBlocks := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

def pairSelection (q : ℕ) : Finset Blocks :=
  R148ActualCofinalStoppingCores.refiningStoppingWords q aBlocks ∪
    R148ActualCofinalStoppingCores.refiningStoppingWords q bBlocks

theorem pairSelection_subset_layer (q : ℕ) : pairSelection q ⊆ stoppingWords q := by
  intro b hb
  rcases Finset.mem_union.mp hb with hb | hb
  · exact (Finset.mem_filter.mp hb).1
  · exact (Finset.mem_filter.mp hb).1

theorem pair_union_same_layer (q : ℕ) (hq : 7 ≤ q) :
    A ∪ B = ⋃ c ∈ pairSelection q, planeCell c := by
  have ha : A = ⋃ c ∈ R148ActualCofinalStoppingCores.refiningStoppingWords q aBlocks,
      planeCell c :=
    R148ActualCofinalStoppingCores.whole_cell_refinement_cover hq
      aBlocks aBlocks_stopsAt_seven
  have hb : B = ⋃ c ∈ R148ActualCofinalStoppingCores.refiningStoppingWords q bBlocks,
      planeCell c :=
    R148ActualCofinalStoppingCores.whole_cell_refinement_cover (by omega)
      bBlocks bBlocks_stopsAt_five
  rw [ha, hb]
  ext x
  simp only [pairSelection, mem_union, mem_iUnion, Finset.mem_union]
  constructor
  · rintro (⟨c, hc, hx⟩ | ⟨c, hc, hx⟩)
    · exact ⟨c, Or.inl hc, hx⟩
    · exact ⟨c, Or.inr hc, hx⟩
  · rintro ⟨c, hc | hc, hx⟩
    · exact Or.inl ⟨c, hc, hx⟩
    · exact Or.inr ⟨c, hc, hx⟩

theorem pair_union_hit_iff (q : ℕ) (hq : 7 ≤ q) (y : stablePlane)
    (hy : y ∈ interior (planeTranslate 0)) :
    y ∈ interior (A ∪ B) ↔
      ∀ c ∈ stoppingWords q, y ∈ planeCell c → c ∈ pairSelection q := by
  rw [pair_union_same_layer q hq]
  exact R148ActualStoppingLayerHit.stopping_layer_hit_iff
    q (pairSelection q) (pairSelection_subset_layer q) y hy

/- A genuine original periodic tail and the complete fixed point. -/
def fixedTailMask : Fin 4 → Bool := ![true, true, true, false]
def fixedTail : stablePlane :=
  ⟨periodicPoint fixedTailMask, periodicPoint_mem_plane _⟩
def fixedTailCoeff : Z4 := ![0, 0, 0, -1]
def fixedPoint : stablePlane := hB fixedTail
def fixedPointCoeff : Z4 := ![-6, -3, -2, -1]
def outsideAlias : Blocks := [2, 1, 2]

theorem fixedTail_val : (fixedTail : R4) = proj fixedTailCoeff := by
  change P (pointCoeff (bitVector fixedTailMask)) = P (latticeVec fixedTailCoeff)
  congr 1
  ext i
  fin_cases i <;>
    norm_num [fixedTailMask, fixedTailCoeff, pointCoeff, bitVector, total, ones, latticeVec,
      Matrix.cons_val_two, Matrix.cons_val_three]

theorem fixedTail_mem_plane_tile : fixedTail ∈ planeTranslate 0 := by
  have hz : ∃ i : Fin 4, fixedTailMask i = false := ⟨3, rfl⟩
  have ht := periodicPoint_mem_tile fixedTailMask hz
  simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq, fixedTail] using ht

theorem fixedPoint_val : (fixedPoint : R4) = proj fixedPointCoeff := by
  change (hB fixedTail : R4) = proj fixedPointCoeff
  rw [show hB = AffineCylinderInteriors.wordHomeomorph bWord by rfl,
    wordHomeomorph_formula, fixedTail_val, iterate_proj, ← proj_add]
  congr 1
  decide

theorem fixedPoint_eq_hA : fixedPoint = hA fixedTail := by
  apply Subtype.ext
  rw [fixedPoint_val]
  change proj fixedPointCoeff =
    (AffineCylinderInteriors.wordHomeomorph aWord fixedTail : R4)
  rw [wordHomeomorph_formula, fixedTail_val, iterate_proj, ← proj_add]
  congr 1
  decide

theorem fixedPoint_eq_outside_alias :
    fixedPoint = AffineCylinderInteriors.wordHomeomorph (word outsideAlias) fixedTail := by
  apply Subtype.ext
  rw [fixedPoint_val, wordHomeomorph_formula, fixedTail_val, iterate_proj, ← proj_add]
  congr 1
  decide

theorem g_fixedPoint : g fixedPoint = fixedPoint := by
  change hA (hB.symm (hB fixedTail)) = fixedPoint
  rw [hB.symm_apply_apply]
  exact fixedPoint_eq_hA.symm

theorem fixedPoint_mem_A : fixedPoint ∈ A := by
  rw [fixedPoint_eq_hA]
  change hA fixedTail ∈ planeCell aBlocks
  rw [planeCell_eq_homeomorph_image]
  exact ⟨fixedTail, fixedTail_mem_plane_tile, rfl⟩

theorem fixedPoint_mem_B : fixedPoint ∈ B := by
  change hB fixedTail ∈ planeCell bBlocks
  rw [planeCell_eq_homeomorph_image]
  exact ⟨fixedTail, fixedTail_mem_plane_tile, rfl⟩

theorem fixedPoint_mem_F : fixedPoint ∈ F :=
  ⟨fixedPoint_mem_A, fixedPoint_mem_B⟩

theorem fixedPoint_mem_outside_alias : fixedPoint ∈ planeCell outsideAlias := by
  rw [fixedPoint_eq_outside_alias, planeCell_eq_homeomorph_image]
  exact ⟨fixedTail, fixedTail_mem_plane_tile, rfl⟩

theorem outsideAlias_stopsAt_seven : StopsAt 7 outsideAlias := by
  refine ⟨by decide, by decide, ?_⟩
  intro _
  decide

theorem outside_alias_interior_disjoint_pair :
    Disjoint (interior (planeCell outsideAlias)) (A ∪ B) := by
  have hc7 : outsideAlias ∈ stoppingWords 7 :=
    (mem_stoppingWords 7 outsideAlias).mpr outsideAlias_stopsAt_seven
  have ha7 : aBlocks ∈ stoppingWords 7 :=
    (mem_stoppingWords 7 aBlocks).mpr aBlocks_stopsAt_seven
  have hca : Disjoint (interior (planeCell outsideAlias)) A :=
    R148ActualStoppingLayerHit.stopping_layer_non_invasion 7 outsideAlias aBlocks
      hc7 ha7 (by decide)
  have hc4 : ([2, 1] : Blocks) ∈ stoppingWords 4 := by
    apply (mem_stoppingWords 4 [2, 1]).mpr
    refine ⟨by decide, by decide, ?_⟩
    intro _
    decide
  have hb4 : ([2, 0] : Blocks) ∈ stoppingWords 4 := by
    apply (mem_stoppingWords 4 [2, 0]).mpr
    refine ⟨by decide, by decide, ?_⟩
    intro _
    decide
  have hcb4 := R148ActualStoppingLayerHit.stopping_layer_non_invasion
    4 ([2, 1] : Blocks) [2, 0] hc4 hb4 (by decide)
  have hcc : planeCell outsideAlias ⊆ planeCell ([2, 1] : Blocks) :=
    R148ActualCofinalStoppingCores.planeCell_append_subset [2, 1] [2]
  have hbb : B ⊆ planeCell ([2, 0] : Blocks) :=
    R148ActualCofinalStoppingCores.planeCell_append_subset [2, 0] [0]
  have hcb : Disjoint (interior (planeCell outsideAlias)) B :=
    hcb4.mono (interior_mono hcc) hbb
  apply Set.disjoint_left.mpr
  intro x hx hAB
  rcases hAB with hA | hB
  · exact Set.disjoint_left.mp hca hx hA
  · exact Set.disjoint_left.mp hcb hx hB

theorem fixedPoint_not_mem_interior_pair : fixedPoint ∉ interior (A ∪ B) := by
  intro hp
  have hcl : fixedPoint ∈ closure (interior (planeCell outsideAlias)) := by
    rw [planeCell_regular_closed]
    exact fixedPoint_mem_outside_alias
  obtain ⟨z, hzOpen, hzCell⟩ :=
    mem_closure_iff.mp hcl (interior (A ∪ B)) isOpen_interior hp
  exact Set.disjoint_left.mp outside_alias_interior_disjoint_pair
    hzCell (interior_subset hzOpen)

theorem fixedPoint_not_mem_open_port : fixedPoint ∉ PortG :=
  fun hp => fixedPoint_not_mem_interior_pair hp.2

/- Exact affine difference formula, for ALL points of the actual plane. -/
theorem wordHomeomorph_difference (w : PairWord) (x y : stablePlane) :
    (AffineCylinderInteriors.wordHomeomorph w x : R4) -
      (AffineCylinderInteriors.wordHomeomorph w y : R4) =
      (H^[w.length]) ((x : R4) - (y : R4)) := by
  rw [AffineCylinderInteriors.wordHomeomorph_val,
    AffineCylinderInteriors.wordHomeomorph_val, affineWord_difference]

theorem g_difference (x y : stablePlane) :
    (g x : R4) - (g y : R4) = (H^[2]) ((x : R4) - (y : R4)) := by
  let u : stablePlane := hB.symm x
  let v : stablePlane := hB.symm y
  have hx : hB u = x := hB.apply_symm_apply x
  have hy : hB v = y := hB.apply_symm_apply y
  have hgx : g x = hA u := rfl
  have hgy : g y = hA v := rfl
  have hdB : (x : R4) - (y : R4) = (H^[5]) ((u : R4) - (v : R4)) := by
    rw [← hx, ← hy]
    simpa only [hB, bWord_length] using wordHomeomorph_difference bWord u v
  rw [hgx, hgy]
  calc
    (hA u : R4) - (hA v : R4) = (H^[7]) ((u : R4) - (v : R4)) := by
      simpa only [hA, aWord_length] using wordHomeomorph_difference aWord u v
    _ = (H^[2]) ((H^[5]) ((u : R4) - (v : R4))) := by
      rw [show (7 : ℕ) = 2 + 5 by decide, Function.iterate_add_apply]
    _ = (H^[2]) ((x : R4) - (y : R4)) := by rw [hdB]

theorem g_iterate_difference (j : ℕ) (x y : stablePlane) :
    ((g^[j]) x : R4) - ((g^[j]) y : R4) =
      (H^[2*j]) ((x : R4) - (y : R4)) := by
  induction j with
  | zero => rfl
  | succ j ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
        g_difference, ih, show 2 * (j+1) = 2 + 2*j by omega,
        Function.iterate_add_apply]

theorem iterate_fixedPoint (j : ℕ) : (g^[j]) fixedPoint = fixedPoint := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', ih, g_fixedPoint]

theorem g_fixedPoint_unique (x : stablePlane) (hx : g x = x) : x = fixedPoint := by
  have hxi : ∀ j : ℕ, (g^[j]) x = x := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, hx]
  have hdiff := g_iterate_difference 8 x fixedPoint
  rw [hxi, iterate_fixedPoint] at hdiff
  have hzero : (x : R4) - (fixedPoint : R4) = 0 :=
    H_fixed_sixteen_zero (stable_difference x.property fixedPoint.property) hdiff.symm
  exact Subtype.ext (sub_eq_zero.mp hzero)

theorem iterate_images_F_antitone : Antitone (fun j : ℕ => (g^[j]) '' F) :=
  antitone_nat_of_succ_le iterate_image_nested

theorem F_subset_plane_tile : F ⊆ planeTranslate 0 := by
  intro x hx
  have hA : (x : R4) ∈ originalTile := cylinder_subset_tile aBlocks hx.1
  simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using hA

/- Uniform contraction is over the WHOLE F, not its sampled endpoints. -/
theorem iterated_F_distance_bound (k : ℕ) {x : stablePlane}
    (hx : x ∈ (g^[8*k]) '' F) :
    dist x fixedPoint ≤ (1 / 9 : ℝ)^k * 18 := by
  obtain ⟨y, hy, rfl⟩ := hx
  have hyTile : (y : R4) ∈ originalTile := by
    have h := F_subset_plane_tile hy
    simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using h
  have hpTile : (fixedPoint : R4) ∈ originalTile := by
    have h := F_subset_plane_tile fixedPoint_mem_F
    simpa only [planeTranslate, translatedTile_zero, mem_setOf_eq] using h
  change dist ((g^[8*k]) y : R4) (fixedPoint : R4) ≤ _
  rw [dist_eq_norm, ← iterate_fixedPoint (8*k), g_iterate_difference,
    show 2 * (8*k) = 16*k by omega]
  exact (H_block_norm k (stable_difference y.property fixedPoint.property)).trans
    (mul_le_mul_of_nonneg_left (tile_difference_norm hyTile hpTile) (by positivity))

theorem eventual_whole_F_capture (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ j : ℕ, N ≤ j → (g^[j]) '' F ⊆ Metric.ball fixedPoint ε := by
  have ht : Tendsto (fun k : ℕ => (1 / 9 : ℝ)^k * 18) atTop (𝓝 (0 : ℝ)) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1 / 9 : ℝ)| < 1)
    simpa using hp.mul_const 18
  obtain ⟨k, hk⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  refine ⟨8*k, ?_⟩
  intro j hj x hx
  have hsmall := iterated_F_distance_bound k (iterate_images_F_antitone hj hx)
  exact Metric.mem_ball.mpr (hsmall.trans_lt hk)

def portPiece : Fin 4 → Set stablePlane := ![D1, D2, D3, D4]

theorem portPiece_subset_F (i : Fin 4) : portPiece i ⊆ F := by
  fin_cases i
  · exact D1_subset_F
  · exact D2_subset_F
  · exact D3_subset_F
  · exact D4_subset_F

theorem closed_port_image_subset_F_image (j : ℕ) (i : Fin 4) :
    (g^[j]) '' portPiece i ⊆ (g^[j]) '' F :=
  image_mono (portPiece_subset_F i)

theorem whole_port_images_eventually_avoid_neighborhood (y : stablePlane)
    (hy : y ≠ fixedPoint) :
    ∃ r : ℝ, 0 < r ∧ ∃ N : ℕ, ∀ j : ℕ, N ≤ j → ∀ i : Fin 4,
      Disjoint (Metric.ball y r) ((g^[j]) '' portPiece i) := by
  have hd : 0 < dist y fixedPoint := dist_pos.mpr hy
  let r : ℝ := dist y fixedPoint / 3
  have hr : 0 < r := by dsimp [r]; positivity
  obtain ⟨N, hN⟩ := eventual_whole_F_capture r hr
  refine ⟨r, hr, N, ?_⟩
  intro j hj i
  apply Set.disjoint_left.mpr
  intro z hzB hzP
  have hzp : dist z fixedPoint < r := Metric.mem_ball.mp
    (hN j hj (closed_port_image_subset_F_image j i hzP))
  have hzy : dist y z < r := by
    simpa only [dist_comm] using (Metric.mem_ball.mp hzB)
  have htri := dist_triangle y z fixedPoint
  dsimp [r] at hzp hzy
  linarith

/- The local finiteness is on the actual open-port subtype.  Every complete
   closed D image is retained before taking this literal preimage. -/
def openPortPieceFamily (a : ℕ × Fin 4) : Set ↥PortG :=
  Subtype.val ⁻¹' ((g^[a.1]) '' portPiece a.2)

theorem open_port_piece_family_locally_finite : LocallyFinite openPortPieceFamily := by
  intro y
  have hy : (y : stablePlane) ≠ fixedPoint := by
    intro he
    exact fixedPoint_not_mem_open_port (he ▸ y.property)
  obtain ⟨r, hr, N, hN⟩ := whole_port_images_eventually_avoid_neighborhood y hy
  refine ⟨Metric.ball y r, Metric.ball_mem_nhds y hr, ?_⟩
  apply (Set.finite_range (fun a : Fin N × Fin 4 => (a.1.val, a.2))).subset
  intro a ha
  obtain ⟨z, hzP, hzB⟩ := ha
  have hlt : a.1 < N := by
    by_contra hn
    have hge : N ≤ a.1 := Nat.le_of_not_gt hn
    have hzAmbient : (z : stablePlane) ∈ Metric.ball (y : stablePlane) r :=
      Metric.mem_ball.mpr (Metric.mem_ball.mp hzB)
    exact Set.disjoint_left.mp (hN a.1 hge a.2) hzAmbient hzP
  exact ⟨(⟨a.1, hlt⟩, a.2), rfl⟩

/- A full source cover, including the only possible non-exit limit point.
   This uses the whole recursive equation and whole-set contraction. -/
theorem F_eq_fixedPoint_union_iterated_pieces :
    F = {fixedPoint} ∪ ⋃ j : ℕ, ⋃ i : Fin 4, (g^[j]) '' portPiece i := by
  apply Subset.antisymm
  · intro x hx
    by_cases hxp : x = fixedPoint
    · exact Or.inl (mem_singleton_iff.mpr hxp)
    · apply Or.inr
      by_contra hn
      have hnone : ∀ j : ℕ, ∀ i : Fin 4, x ∉ (g^[j]) '' portPiece i := by
        intro j i hi
        exact hn (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨i, hi⟩⟩)
      have hall : ∀ j : ℕ, x ∈ (g^[j]) '' F := by
        intro j
        induction j with
        | zero => exact ⟨x, hx, rfl⟩
        | succ j ih =>
            rw [iterate_whole_recursive_port_decomposition] at ih
            rcases ih with (((ih | ih) | ih) | ih) | ih
            · exact (hnone j 0 ih).elim
            · exact (hnone j 1 ih).elim
            · exact (hnone j 2 ih).elim
            · exact (hnone j 3 ih).elim
            · exact ih
      have hd : 0 < dist x fixedPoint := dist_pos.mpr hxp
      obtain ⟨N, hN⟩ := eventual_whole_F_capture (dist x fixedPoint) hd
      have hbad := Metric.mem_ball.mp (hN N le_rfl (hall N))
      exact (lt_irrefl (dist x fixedPoint)) hbad
  · intro x hx
    rcases hx with hx | hx
    · rw [mem_singleton_iff.mp hx]
      exact fixedPoint_mem_F
    · obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hx
      exact iterate_image_subset_F j (closed_port_image_subset_F_image j i hi)

theorem open_port_piece_family_cover :
    (⋃ a : ℕ × Fin 4, openPortPieceFamily a) = (univ : Set ↥PortG) := by
  apply eq_univ_iff_forall.mpr
  intro y
  have hyF : (y : stablePlane) ∈ F := y.property.1
  rw [F_eq_fixedPoint_union_iterated_pieces] at hyF
  rcases hyF with hp | hp
  · have he : (y : stablePlane) = fixedPoint := mem_singleton_iff.mp hp
    exact (fixedPoint_not_mem_open_port (he ▸ y.property)).elim
  · obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion.mpr ⟨(j, i), hi⟩

theorem portPiece_isCompact (i : Fin 4) : IsCompact (portPiece i) := by
  fin_cases i
  · exact (R148ActualCofinalStoppingCores.whole_planeCell_isCompact aBlocks).inter_right
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact b010Blocks).isClosed
  · exact (R148ActualCofinalStoppingCores.whole_planeCell_isCompact a0Blocks).inter_right
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact b0110Blocks).isClosed
  · exact (R148ActualCofinalStoppingCores.whole_planeCell_isCompact a110Blocks).inter_right
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact b0110Blocks).isClosed
  · exact (R148ActualCofinalStoppingCores.whole_planeCell_isCompact aBlocks).inter_right
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact b110Blocks).isClosed

theorem open_port_piece_family_isClosed (a : ℕ × Fin 4) :
    IsClosed (openPortPieceFamily a) := by
  have hc : IsCompact ((g^[a.1]) '' portPiece a.2) :=
    (portPiece_isCompact a.2).image (g.continuous_toFun.iterate a.1)
  exact hc.isClosed.preimage continuous_subtype_val

end RauzyN4.R148ActualRecursiveOpenPortGeometry
