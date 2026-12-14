import LiuLiuMath.CRC.ColoursInterval
import LiuLiuMath.CRC.Degree

/-!
# From an interval of separated descendants to norm powers

Inflate the interval until it is long enough for every generator, then
translate it across zero. The overlap theorem gives the step comparison
and every required shifted comparison, with no prescribed uniform level.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry.Generic
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c : ℕ}
  (H : G.Generic c) {P : Patch L A c} {r b : ℝ}

/-- A fixed positive-width interval yields arbitrarily long complete packets. -/
theorem widen (hρ : 1 < G.ρ) (hr : r < b) (h : H.CompleteOn P r b) (R : ℝ) :
    ∃ Q : Patch L A c, H.CompleteOn Q 0 R := by
  let u := H.axis.unit
  have hu : 0 < G.len u := H.axis.pos
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((R + G.len u) / (b-r)) hρ
  have hw : R + G.len u < H.tiles.height n b - H.tiles.height n r := by
    rw [Tiles.height,Tiles.height,← mul_sub]
    exact (div_lt_iff₀ (sub_pos.mpr hr)).mp hn
  obtain ⟨k,⟨hk,hk'⟩,_⟩ :=
    existsUnique_add_zsmul_mem_Ico hu (H.tiles.height n r) (-G.len u)
  refine ⟨slide (k • u) (H.tiles.level n P),?_⟩
  intro t ht hl hh
  apply (h.level n).move (k • u) _ ht
  · rw [map_zsmul]
    linarith
  · rw [map_zsmul]
    linarith

variable [Finite A]

theorem comparisons (hρ : 1 < G.ρ) (hr : r < b) (h : H.CompleteOn P r b) :
    ∃ Q : Patch L A c,
      H.tiles.Common (H.tiles.expand Q) (H.tiles.ρ * 0) Q 0 ∧
      ∀ j i, H.tiles.Common (H.tiles.level j Q) (H.tiles.height j 0)
        (slide (H.tiles.ℓ i) (H.tiles.level j Q)) (H.tiles.D.len (H.tiles.ℓ i) +
          H.tiles.height j 0) := by
  obtain ⟨M,hM⟩ := (Set.finite_range (fun i => G.len (G.ℓ i))).bddAbove
  let R := max M 0 + 1
  have hR : 0 < R := by unfold R; linarith [le_max_right M (0 : ℝ)]
  obtain ⟨Q,hQ⟩ := H.widen hρ hr h R
  refine ⟨Q,H.common hQ.expand hQ ?_,?_⟩
  · rw [mul_zero,max_self]
    exact lt_min (mul_pos G.positive hR) hR
  · intro j i
    apply H.common (hQ.level j) ((hQ.level j).move (G.ℓ i))
    have hj : R ≤ G.ρ ^ j * R := le_mul_of_one_le_left hR.le (one_le_pow₀ hρ.le)
    have hi : G.len (G.ℓ i) < R :=
      lt_of_le_of_lt ((hM (Set.mem_range_self i)).trans (le_max_left ..)) (lt_add_one _)
    change max (G.ρ ^ j * 0) (G.len (G.ℓ i) + G.ρ ^ j * 0) <
      min (G.ρ ^ j * R) (G.len (G.ℓ i) + G.ρ ^ j * R)
    rw [mul_zero,add_zero,max_eq_right (G.pos i).le]
    exact lt_min (hi.trans_le hj) (lt_add_of_pos_right _ (hR.trans_le hj))

theorem power_of_interval (hρ : 1 < G.ρ)
    (rank : ∃ n, Module.finrank ℤ (incidence (blockWord G.σ n)).range ≤ Module.finrank ℤ L)
    (hr : r < b) (h : H.CompleteOn P r b) :
    ∃ k : ℕ, c ∣ absNorm G.ρ ^ k := by
  obtain ⟨Q,step,shifts⟩ := H.comparisons hρ hr h
  exact H.tiles.eventual_dvd rank Q 0 H.pos step shifts

include H in
theorem rank_from_degree (hρ : 1 < G.ρ) (hd : absNorm G.ρ ≠ 0)
    (prim : Primitive G.σ) (proper : ProperEnds G.σ)
    [Module.Finite ℚ (symbolic G.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic G.σ).Coinvariants ≤ (minpoly ℤ G.ρ).natDegree) :
    ∃ n, Module.finrank ℤ (incidence (blockWord G.σ n)).range ≤ Module.finrank ℤ L := by
  have h := symbolic_realizes (interior_of_primitive prim (H.tiles.growing hρ))
    H.tiles.nonempty_block
  exact H.tiles.rank_of_letter_classes hρ hd prim proper
    (((symbolic G.σ).letter_dimension h).trans (dim.trans H.tiles.degree_le))

/-- A dense invariant set with constant finite cardinality, plus one
nontrivial interval of separated rows, suffices for the power version. -/
theorem degree_of_interval (hρ : 1 < G.ρ) (prim : Primitive G.σ) (proper : ProperEnds G.σ)
    [Module.Finite ℚ (symbolic G.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic G.σ).Coinvariants ≤ (minpoly ℤ G.ρ).natDegree)
    (hr : r < b) (h : H.CompleteOn P r b) :
    ∃ k : ℕ, c ∣ absNorm G.ρ ^ k := by
  by_cases hd : absNorm G.ρ = 0
  · exact ⟨1,by rw [hd,pow_one]; exact dvd_zero _⟩
  exact H.power_of_interval hρ (H.rank_from_degree hρ hd prim proper dim) hr h

/-- Nonmeagreness is used only to obtain the initial complete interval.
No patch, phase comparison, or class labelling is an input. -/
theorem degree_of_nonmeagre (large : ¬ IsMeagre H.good)
    (hρ : 1 < G.ρ) (prim : Primitive G.σ) (proper : ProperEnds G.σ)
    [Module.Finite ℚ (symbolic G.σ).Coinvariants]
    (dim : Module.finrank ℚ (symbolic G.σ).Coinvariants ≤ (minpoly ℤ G.ρ).natDegree) :
    ∃ k : ℕ, c ∣ absNorm G.ρ ^ k := by
  obtain ⟨P,r,b,hr,h⟩ := H.interval_of_nonmeagre large
  exact H.degree_of_interval hρ prim proper dim hr h

end LiuLiuMath.CRC.Geometry.Generic
