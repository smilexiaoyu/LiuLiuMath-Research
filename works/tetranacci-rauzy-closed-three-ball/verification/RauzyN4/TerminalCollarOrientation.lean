import DifferentialGeometry.Topology.VanKampen.BoundaryCollarOrientation

/-! Orient all components of an actual two-sided collar at once.

The negative-side membership label is clopen in the whole collar source.
It may differ between components.  Flipping the real coordinate on its
complement gives an outward collar without a ConnectedSpace hypothesis.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.TerminalCollarOrientation

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

variable {B X : Type*} [TopologicalSpace B] [TopologicalSpace X]
  {e : B → X}

theorem fiber_membership_iff
    (c : ThreeManifold.TwoSidedCollar e) {K : Set X}
    (hfront : ∀ p : B × ℝ, c.toFun p ∈ frontier K ↔ p.2 = 0)
    (J : Set ℝ) (hJ : IsPreconnected J) (hzero : (0 : ℝ) ∉ J)
    (b : B) {t u : ℝ} (ht : t ∈ J) (hu : u ∈ J) :
    c.toFun (b, t) ∈ K ↔ c.toFun (b, u) ∈ K := by
  let D := c.toFun '' ({b} ×ˢ J)
  have hD : IsPreconnected D :=
    (isPreconnected_singleton.prod hJ).image c.toFun
      c.isOpenEmbedding_toFun.continuous.continuousOn
  have havoid : Disjoint D (frontier K) := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ hx
    exact hzero ((hfront p).mp hx ▸ hp.2)
  have hmem (v : ℝ) (hv : v ∈ J) : c.toFun (b, v) ∈ D :=
    ⟨(b, v), ⟨rfl, hv⟩, rfl⟩
  have htransfer (v w : ℝ) (hv : v ∈ J) (hw : w ∈ J)
      (hvK : c.toFun (b, v) ∈ K) : c.toFun (b, w) ∈ K := by
    have hvi : c.toFun (b, v) ∈ interior K :=
      (mem_interior_iff_notMem_frontier hvK).mpr
        (fun hx => disjoint_left.mp havoid (hmem v hv) hx)
    exact interior_subset (DifferentialGeometry.Topology.subset_interior_of_isPreconnected_of_disjoint_frontier
      hD havoid ⟨c.toFun (b, v), hmem v hv, hvi⟩ (hmem w hw))
  exact ⟨htransfer t u ht hu, htransfer u t hu ht⟩

/-- The collar source may be disconnected or empty. The output orientation is
produced from actual membership in K, not supplied by the caller. -/
theorem exists_outward_collar
    (c : ThreeManifold.TwoSidedCollar e) {K : Set X}
    (hregular : closure (interior K) = K)
    (hfront : ∀ p : B × ℝ, c.toFun p ∈ frontier K ↔ p.2 = 0) :
    ∃ d : ThreeManifold.TwoSidedCollar e, d.range = c.range ∧
      ∀ p : B × ℝ, d.toFun p ∈ K ↔ p.2 ≤ 0 := by
  let A : Set B := {b | c.toFun (b, -1) ∈ K}
  let P : Set B := {b | c.toFun (b, 1) ∈ K}
  have hK : IsClosed K := hregular ▸ isClosed_closure
  have hn : Continuous (fun b : B => c.toFun (b, -1)) :=
    c.isOpenEmbedding_toFun.continuous.comp (continuous_id.prodMk continuous_const)
  have hp : Continuous (fun b : B => c.toFun (b, 1)) :=
    c.isOpenEmbedding_toFun.continuous.comp (continuous_id.prodMk continuous_const)
  have hAc : IsClosed A := hK.preimage hn
  have hPc : IsClosed P := hK.preimage hp
  have hAi : A = (fun b : B => c.toFun (b, -1)) ⁻¹' interior K := by
    ext b
    constructor
    · intro hb
      change c.toFun (b, -1) ∈ K at hb
      change c.toFun (b, -1) ∈ interior K
      exact (mem_interior_iff_notMem_frontier hb).mpr
        (fun hf => (by norm_num : (-1 : ℝ) ≠ 0) ((hfront (b, -1)).mp hf))
    · intro hb
      change c.toFun (b, -1) ∈ interior K at hb
      change c.toFun (b, -1) ∈ K
      exact interior_subset hb
  have hPi : P = (fun b : B => c.toFun (b, 1)) ⁻¹' interior K := by
    ext b
    constructor
    · intro hb
      change c.toFun (b, 1) ∈ K at hb
      change c.toFun (b, 1) ∈ interior K
      exact (mem_interior_iff_notMem_frontier hb).mpr
        (fun hf => (by norm_num : (1 : ℝ) ≠ 0) ((hfront (b, 1)).mp hf))
    · intro hb
      change c.toFun (b, 1) ∈ interior K at hb
      change c.toFun (b, 1) ∈ K
      exact interior_subset hb
  have hAo : IsOpen A := by
    rw [hAi]
    exact isOpen_interior.preimage hn
  have hPo : IsOpen P := by
    rw [hPi]
    exact isOpen_interior.preimage hp
  have hneg (b : B) {t : ℝ} (ht : t < 0) : c.toFun (b, t) ∈ K ↔ b ∈ A :=
    fiber_membership_iff c hfront (Iio 0) isConnected_Iio.isPreconnected (by simp)
      b ht (by norm_num)
  have hpos (b : B) {t : ℝ} (ht : 0 < t) : c.toFun (b, t) ∈ K ↔ b ∈ P :=
    fiber_membership_iff c hfront (Ioi 0) isConnected_Ioi.isPreconnected (by simp)
      b ht (by norm_num)
  have hz (b : B) : c.toFun (b, 0) ∈ K :=
    hK.frontier_subset ((hfront (b, 0)).mpr rfl)
  have hnotBoth (b : B) (ha : b ∈ A) (hb : b ∈ P) : False := by
    let W := c.toFun '' ((A ∩ P) ×ˢ (univ : Set ℝ))
    have hWo : IsOpen W :=
      c.isOpenEmbedding_toFun.isOpenMap _ ((hAo.inter hPo).prod isOpen_univ)
    have hzw : c.toFun (b, 0) ∈ W := ⟨(b, 0), ⟨⟨ha, hb⟩, trivial⟩, rfl⟩
    have hWK : W ⊆ K := by
      rintro x ⟨q, hq, rfl⟩
      rcases lt_trichotomy q.2 0 with ht | ht | ht
      · exact (hneg q.1 ht).mpr hq.1.1
      · change c.toFun (q.1, q.2) ∈ K
        rw [ht]
        exact hz q.1
      · exact (hpos q.1 ht).mpr hq.1.2
    exact ((hfront (b, 0)).mpr rfl).2
      (mem_interior_iff_mem_nhds.mpr
        (Filter.mem_of_superset (hWo.mem_nhds hzw) hWK))
  have hnotNeither (b : B) (ha : b ∉ A) (hb : b ∉ P) : False := by
    let W := c.toFun '' ((Aᶜ ∩ Pᶜ) ×ˢ (univ : Set ℝ))
    have hWo : IsOpen W := c.isOpenEmbedding_toFun.isOpenMap _
      ((hAc.isOpen_compl.inter hPc.isOpen_compl).prod isOpen_univ)
    have hzw : c.toFun (b, 0) ∈ W := ⟨(b, 0), ⟨⟨ha, hb⟩, trivial⟩, rfl⟩
    have hzcl : c.toFun (b, 0) ∈ closure (interior K) := hregular.symm ▸ hz b
    obtain ⟨x, hxW, hxi⟩ := mem_closure_iff.mp hzcl W hWo hzw
    obtain ⟨q, hq, rfl⟩ := hxW
    rcases lt_trichotomy q.2 0 with ht | ht | ht
    · exact hq.1.1 ((hneg q.1 ht).mp (interior_subset hxi))
    · exact ((hfront q).mpr ht).2 hxi
    · exact hq.1.2 ((hpos q.1 ht).mp (interior_subset hxi))
  have hPiff (b : B) : b ∈ P ↔ b ∉ A := by
    constructor
    · exact fun hp ha => hnotBoth b ha hp
    · intro ha
      by_contra hp
      exact hnotNeither b ha hp
  let flip : B × ℝ → B × ℝ := fun p =>
    (p.1, if p.1 ∈ A then p.2 else -p.2)
  have hflip : Continuous flip := by
    let Z : Set (B × ℝ) := Prod.fst ⁻¹' A
    have hZo : IsOpen Z := hAo.preimage continuous_fst
    have hZc : IsClosed Z := hAc.preimage continuous_fst
    have hcover : Z ∪ Zᶜ = univ := union_compl_self Z
    rw [← continuousOn_univ, ← hcover,
      continuousOn_union_iff_of_isOpen hZo hZc.isOpen_compl]
    constructor
    · exact continuous_id.continuousOn.congr (fun p hp => by
        change p.1 ∈ A at hp
        change (p.1, if p.1 ∈ A then p.2 else -p.2) = p
        rw [if_pos hp])
    · exact (continuous_fst.prodMk continuous_snd.neg).continuousOn.congr (fun p hp => by
        change p.1 ∉ A at hp
        change (p.1, if p.1 ∈ A then p.2 else -p.2) = (p.1, -p.2)
        rw [if_neg hp])
  have hinv : Function.Involutive flip := by
    intro p
    by_cases hp : p.1 ∈ A <;> simp [flip, hp]
  let φ : (B × ℝ) ≃ₜ (B × ℝ) := {
    toFun := flip
    invFun := flip
    left_inv := hinv
    right_inv := hinv
    continuous_toFun := hflip
    continuous_invFun := hflip
  }
  let d : ThreeManifold.TwoSidedCollar e := {
    toFun := c.toFun ∘ φ
    isOpenEmbedding_toFun := c.isOpenEmbedding_toFun.comp φ.isOpenEmbedding
    zero_eq := fun b => by
      change c.toFun (b, if b ∈ A then (0 : ℝ) else -0) = e b
      simpa only [neg_zero, ite_self] using c.zero_eq b
  }
  refine ⟨d, ?_, ?_⟩
  · change range (c.toFun ∘ φ) = range c.toFun
    rw [range_comp, φ.surjective.range_eq, image_univ]
  · intro p
    change c.toFun (p.1, if p.1 ∈ A then p.2 else -p.2) ∈ K ↔ p.2 ≤ 0
    by_cases ha : p.1 ∈ A
    · rw [if_pos ha]
      rcases lt_trichotomy p.2 0 with ht | ht | ht
      · exact iff_of_true ((hneg p.1 ht).mpr ha) ht.le
      · simpa only [ht] using (iff_of_true (hz p.1) (le_refl (0 : ℝ)))
      · exact iff_of_false
          (fun hk => ((hPiff p.1).mp ((hpos p.1 ht).mp hk)) ha)
          (not_le_of_gt ht)
    · rw [if_neg ha]
      rcases lt_trichotomy p.2 0 with ht | ht | ht
      · exact iff_of_true ((hpos p.1 (neg_pos.mpr ht)).mpr ((hPiff p.1).mpr ha)) ht.le
      · simpa only [ht, neg_zero] using (iff_of_true (hz p.1) (le_refl (0 : ℝ)))
      · exact iff_of_false (fun hk => ha ((hneg p.1 (by linarith)).mp hk))
          (not_le_of_gt ht)

end RauzyN4.TerminalCollarOrientation
