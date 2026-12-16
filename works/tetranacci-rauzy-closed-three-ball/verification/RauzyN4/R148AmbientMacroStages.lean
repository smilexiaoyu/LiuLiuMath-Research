import RauzyN4.R148AmbientMacroCover
import RauzyN4.R148ActualNormalizedLimit

/-! Stage arithmetic for literal addresses. The source tiling is normalized
by H³. A reparametrization in raw coordinates may change every point of
each parent so long as it preserves the entire parent setwise. -/

noncomputable section
open Set Filter Topology

namespace RauzyN4.R148AmbientMacroStages

open Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle R148AmbientMacroCover
open R148NormalizedMacroRecursion R148NormalizedMacroLimit

set_option autoImplicit false

abbrev Ambient := stablePlane ≃ₜ stablePlane

theorem tiles_split (s u : R148LiteralMacroVertexOracle.Address) (j r : ℕ) :
    u ∈ tiles s (j+r) ↔ ∃ t ∈ tiles s j, u ∈ tiles t r := by
  induction r generalizing u with
  | zero => simp [tiles]
  | succ r ih =>
    change u ∈ (tiles s (j+r)).biUnion outgoing ↔
      ∃ t ∈ tiles s j, u ∈ (tiles t r).biUnion outgoing
    constructor
    · intro hu
      obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
      obtain ⟨t, ht, hvt⟩ := (ih v).mp hv
      exact ⟨t, ht, Finset.mem_biUnion.mpr ⟨v, hvt, huv⟩⟩
    · rintro ⟨t, ht, hu⟩
      obtain ⟨v, hv, huv⟩ := Finset.mem_biUnion.mp hu
      exact Finset.mem_biUnion.mpr ⟨v, (ih v).mpr ⟨t, ht, hv⟩, huv⟩

theorem body_split (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2) (j r : ℕ) (y : stablePlane) :
    y ∈ body (j+r) s ↔ ∃ t ∈ tiles s j, y ∈ body r t := by
  constructor
  · intro h
    obtain ⟨_, x, ⟨u, hu, hx⟩, hxy⟩ := (mem_body_iff _ _ _).mp h
    obtain ⟨t, ht, hut⟩ := (tiles_split _ _ _ _).mp hu
    exact ⟨t, ht, (mem_body_iff _ _ _).mpr
      ⟨descendant_valid hs ((mem_tiles_iff _ _ _).mp ht), x, ⟨u, hut, hx⟩, hxy⟩⟩
  · rintro ⟨t, ht, hy⟩
    obtain ⟨_, x, ⟨u, hu, hx⟩, he⟩ := (mem_body_iff _ _ _).mp hy
    exact (mem_body_iff _ _ _).mpr
      ⟨hs, x, ⟨u, (tiles_split _ _ _ _).mpr ⟨t, ht, hu⟩, hx⟩, he⟩

theorem body_val_image (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2) (j : ℕ) :
    Subtype.val '' body j s = P '' macroCarrier s j := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((mem_body_iff _ _ _).mp hx).2
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨P x, total_P x⟩, (mem_body_iff _ _ _).mpr ⟨hs, x, hx, rfl⟩, rfl⟩

def Advances (g : Ambient) : Prop := ∀ s : R148LiteralMacroVertexOracle.Address, g '' body 3 s = body 4 s
def Preserves (a : Ambient) : Prop := ∀ s : R148LiteralMacroVertexOracle.Address, a '' body 3 s = body 3 s

theorem advance_deeper {g : Ambient} (hg : Advances g)
    (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2) (j : ℕ) :
    g '' body (j+3) s = body (j+4) s := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨t, ht, hxt⟩ := (body_split s hs j 3 x).mp hx
    exact (body_split s hs j 4 (g x)).mpr ⟨t, ht, hg t ▸ mem_image_of_mem g hxt⟩
  · intro hy
    obtain ⟨t, ht, hyt⟩ := (body_split s hs j 4 y).mp hy
    rw [← hg t] at hyt
    obtain ⟨x, hx, he⟩ := hyt
    exact ⟨x, (body_split s hs j 3 x).mpr ⟨t, ht, hx⟩, he⟩

theorem corrected_advances {g a : Ambient} (hg : Advances g) (ha : Preserves a) :
    Advances (a.trans g) := by
  intro s
  calc
    (a.trans g) '' body 3 s = g '' (a '' body 3 s) := by
      change (fun x : stablePlane => g (a x)) '' body 3 s = _
      exact (Set.image_image (g : stablePlane → stablePlane) (a : stablePlane → stablePlane) (body 3 s)).symm
    _ = body 4 s := by rw [ha s, hg s]

noncomputable def scale : ℕ → Ambient
  | 0 => Homeomorph.refl _
  | n+1 => (scale n).trans stableAction

theorem scale_val (n : ℕ) (x : stablePlane) : (scale n x).val = (H^[n]) x.val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change H (scale n x).val = _
    rw [ih, Function.iterate_succ_apply']

noncomputable def raw (g : Ambient) (a : ℕ → Ambient) : ℕ → Ambient
  | 0 => (scale 3).symm
  | n+1 => (raw g a n).trans ((a n).trans g)

def model (g : Ambient) (a : ℕ → Ambient) (j : ℕ) (s : R148LiteralMacroVertexOracle.Address) : Set stablePlane :=
  raw g a j ⁻¹' body 3 s

def physical (g : Ambient) (a : ℕ → Ambient) (n : ℕ) : Ambient :=
  (raw g a n).trans (scale (n+3))

theorem physical_zero (g : Ambient) (a : ℕ → Ambient) (x : stablePlane) :
    physical g a 0 x = x := (scale 3).apply_symm_apply x

theorem raw_later {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2) (j r : ℕ) :
    raw g a (j+r) '' model g a j s = body (r+3) s := by
  induction r with
  | zero => exact Set.image_preimage_eq _ (raw g a j).surjective
  | succ r ih =>
    let q := (a (j+r)).trans g
    calc
      raw g a (j+(r+1)) '' model g a j s =
          q '' (raw g a (j+r) '' model g a j s) := by
        change (fun x : stablePlane => q (raw g a (j+r) x)) '' model g a j s = _
        exact (Set.image_image (q : stablePlane → stablePlane)
          (raw g a (j+r) : stablePlane → stablePlane) (model g a j s)).symm
      _ = q '' body (r+3) s := by rw [ih]
      _ = body (r+4) s := advance_deeper (corrected_advances hg (ha _)) s hs r
      _ = body (r+1+3) s := by rw [show r+1+3 = r+4 by omega]

theorem nested_addresses {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2)
    (j r : ℕ) (x : stablePlane) :
    x ∈ model g a j s ↔ ∃ t ∈ tiles s r, x ∈ model g a (j+r) t := by
  rw [← (raw g a (j+r)).injective.mem_set_image (a := x) (s := model g a j s),
    raw_later hg ha s hs j r]
  exact body_split s hs r 3 _

theorem physical_image {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) (s : R148LiteralMacroVertexOracle.Address) (hs : ValidFacet s.1 s.2) (j r : ℕ) :
    (fun x : stablePlane => (physical g a (j+r) x).val) '' model g a j s =
      (H^[j]) '' normalized s (r+3) := by
  calc
    _ = (H^[j+r+3]) '' (Subtype.val '' (raw g a (j+r) '' model g a j s)) := by
      simp only [Set.image_image]
      exact congrArg (fun f : stablePlane → R4 => f '' model g a j s)
        (funext (fun x => scale_val (j+r+3) (raw g a (j+r) x)))
    _ = (H^[j+r+3]) '' (P '' macroCarrier s (r+3)) := by
      rw [raw_later hg ha s hs j r, body_val_image s hs]
    _ = (H^[j]) '' normalized s (r+3) := by
      rw [show j+r+3 = j+(r+3) by omega, Function.iterate_add]
      exact (Set.image_image (H^[j]) (H^[r+3]) (P '' macroCarrier s (r+3))).symm

theorem common_tail {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) :
    ∃ C : ℝ, 0 < C ∧ ∀ j m n : ℕ, j ≤ m → j ≤ n → ∀ x : stablePlane,
      dist (physical g a m x) (physical g a n x) ≤ (1/9 : ℝ)^(j/16) * (2*C) := by
  obtain ⟨C, hC, anchor⟩ := normalized_anchor_bound
  refine ⟨C, hC, ?_⟩
  intro j m n hm hn x
  have cover : raw g a j x ∈ ⋃ s, body 3 s := by rw [iUnion_body]; trivial
  obtain ⟨s, hs⟩ := mem_iUnion.mp cover
  have valid := ((mem_body_iff 3 s _).mp hs).1
  have hx : x ∈ model g a j s := hs
  have hdist (l : ℕ) (hl : j ≤ l) :
      dist (physical g a l x).val ((H^[j]) (P (latticeVec s.1))) ≤ (1/9 : ℝ)^(j/16)*C := by
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact anchor s j (r+3) _ (physical_image hg ha s valid j r ▸
      mem_image_of_mem (fun z : stablePlane => (physical g a (j+r) z).val) hx)
  change dist (physical g a m x).val (physical g a n x).val ≤ _
  have ht := dist_triangle_right (physical g a m x).val (physical g a n x).val
    ((H^[j]) (P (latticeVec s.1)))
  exact ht.trans ((add_le_add (hdist m hm) (hdist n hn)).trans_eq (by ring))

theorem uniform_and_bounded {g : Ambient} {a : ℕ → Ambient} (hg : Advances g)
    (ha : ∀ n, Preserves (a n)) :
    UniformCauchySeqOn (fun n x => physical g a n x) atTop univ ∧
      ∃ D : ℝ, ∀ n x, dist (physical g a n x) x ≤ D := by
  obtain ⟨C, _, bound⟩ := common_tail hg ha
  constructor
  · apply Metric.uniformCauchySeqOn_iff.mpr
    intro ε hε
    have conv : Tendsto (fun k : ℕ => (1/9 : ℝ)^k * (2*C)) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1/9) (by norm_num : (1/9 : ℝ) < 1)).mul_const (2*C)
    obtain ⟨k, hk⟩ := eventually_atTop.mp
      (conv.eventually (show ∀ᶠ z : ℝ in 𝓝 0, z < ε from Iio_mem_nhds hε))
    refine ⟨16*k, fun m hm n hn x _ => (bound (16*k) m n hm hn x).trans_lt ?_⟩
    exact hk _ (by omega)
  · exact ⟨2*C, fun n x => by simpa [physical_zero] using bound 0 n 0 (Nat.zero_le n) le_rfl x⟩

end RauzyN4.R148AmbientMacroStages
