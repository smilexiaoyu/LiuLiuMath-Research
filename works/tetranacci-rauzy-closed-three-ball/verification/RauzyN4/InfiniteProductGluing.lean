import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic

/-!
Purely topological assembly of a locally finite sequence of actual compact
product slabs. Only equality on the common face is required. No sphere,
smooth collar, manifold recognition or end product is assumed here.
-/
noncomputable section
open Set Topology Classical

namespace RauzyN4.InfiniteProductGluing

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

abbrev I := Set.Icc (0 : ℝ) 1
abbrev Ray := Set.Ici (0 : ℝ)
def zero : I := ⟨0, by norm_num⟩
def one : I := ⟨1, by norm_num⟩

variable {S X : Type} [TopologicalSpace S] [TopologicalSpace X]

def band (S : Type) (n : ℕ) : Set (S × Ray) :=
  {x | (n : ℝ) ≤ x.2.val ∧ x.2.val ≤ (n : ℝ) + 1}

def shift (n : ℕ) (x : S × I) : S × Ray :=
  (x.1, ⟨(n : ℝ) + x.2.val, add_nonneg (Nat.cast_nonneg n) x.2.property.1⟩)

theorem shift_continuous (n : ℕ) : Continuous (shift (S := S) n) :=
  continuous_fst.prodMk
    ((continuous_const.add (continuous_subtype_val.comp continuous_snd)).subtype_mk _)

theorem shift_range (n : ℕ) : range (shift (S := S) n) = band S n := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    change (n : ℝ) ≤ (n : ℝ) + y.2.val ∧
      (n : ℝ) + y.2.val ≤ (n : ℝ) + 1
    exact ⟨le_add_of_nonneg_right y.2.property.1,
      by simpa only [add_comm] using add_le_add_left y.2.property.2 (n : ℝ)⟩
  · intro hx
    refine ⟨(x.1, ⟨x.2.val - n, by
      change (n : ℝ) ≤ x.2.val ∧ x.2.val ≤ (n : ℝ) + 1 at hx
      constructor <;> linarith [hx.1, hx.2]⟩), ?_⟩
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change (n : ℝ) + (x.2.val - (n : ℝ)) = x.2.val
      ring

theorem band_closed (n : ℕ) : IsClosed (band S n) :=
  (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)).inter
    (isClosed_le (continuous_subtype_val.comp continuous_snd) continuous_const)

theorem band_compact [CompactSpace S] (n : ℕ) : IsCompact (band S n) := by
  rw [← shift_range]
  exact isCompact_range (shift_continuous n)

theorem band_cover : ⋃ n, band S n = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr ⟨⌊x.2.val⌋₊, Nat.floor_le x.2.property,
    (Nat.lt_floor_add_one x.2.val).le⟩

theorem band_locallyFinite : LocallyFinite (band S) := by
  intro x
  obtain ⟨N, hN⟩ := exists_nat_gt x.2.val
  let V : Set (S × Ray) := {y | y.2.val < (N : ℝ)}
  refine ⟨V, (isOpen_lt (continuous_subtype_val.comp continuous_snd)
    continuous_const).mem_nhds hN, ?_⟩
  apply (Set.finite_Iio N).subset
  intro n hn
  obtain ⟨y, hy, hv⟩ := hn
  change n < N
  have h : (n : ℝ) < N := lt_of_le_of_lt hy.1 hv
  exact_mod_cast h

def fraction (t : Ray) : I :=
  ⟨t.val - (⌊t.val⌋₊ : ℝ), sub_nonneg.mpr (Nat.floor_le t.property),
    by linarith [Nat.lt_floor_add_one t.val]⟩

def assemble (P : ℕ → S × I → X) (x : S × Ray) : X :=
  P ⌊x.2.val⌋₊ (x.1, fraction x.2)

theorem fraction_lt_one (t : Ray) : (fraction t).val < 1 := by
  change t.val - (⌊t.val⌋₊ : ℝ) < 1
  exact sub_lt_iff_lt_add.mpr (by
    simpa only [add_comm] using Nat.lt_floor_add_one t.val)

variable (P : ℕ → S × I → X)
  (hseam : ∀ n s, P (n + 1) (s, zero) = P n (s, one))

include hseam in
theorem assemble_on_band (n : ℕ) (x : S × Ray) (hx : x ∈ band S n) :
    assemble P x = P n (x.1,
      ⟨x.2.val - n, by
        change (n : ℝ) ≤ x.2.val ∧ x.2.val ≤ (n : ℝ) + 1 at hx
        constructor <;> linarith [hx.1, hx.2]⟩) := by
  by_cases hlt : x.2.val < (n : ℝ) + 1
  · have hf : ⌊x.2.val⌋₊ = n := Nat.floor_eq_on_Ico n x.2.val ⟨hx.1, hlt⟩
    simp only [assemble, fraction, hf]
  · have he : x.2.val = (n : ℝ) + 1 := le_antisymm hx.2 (not_lt.mp hlt)
    have hf : ⌊x.2.val⌋₊ = n + 1 := by
      rw [he, ← Nat.cast_add_one, Nat.floor_natCast]
    have hfrac : fraction x.2 = zero := by
      apply Subtype.ext
      change x.2.val - (⌊x.2.val⌋₊ : ℝ) = 0
      rw [hf, Nat.cast_add_one, he, sub_self]
    rw [assemble, hf, hfrac, hseam]
    congr 1
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      change 1 = x.2.val - (n : ℝ)
      linarith [he]

include hseam in
theorem assemble_shift (n : ℕ) (x : S × I) :
    assemble P (shift n x) = P n x := by
  rw [assemble_on_band P hseam n _ ((shift_range n).subset ⟨x, rfl⟩)]
  congr 1
  refine Prod.ext ?_ ?_
  · rfl
  · apply Subtype.ext
    change (n : ℝ) + x.2.val - (n : ℝ) = x.2.val
    ring

include hseam in
theorem assemble_continuous (hc : ∀ n, Continuous (P n)) :
    Continuous (assemble P) := by
  apply band_locallyFinite.continuous band_cover band_closed
  intro n
  apply continuousOn_iff_continuous_restrict.mpr
  let q : band S n → S × I := fun x =>
    (x.val.1, ⟨x.val.2.val - n, by
      have h := x.property
      dsimp [band] at h
      have hlo : (n : ℝ) ≤ x.val.2.val := h.1
      have hhi : x.val.2.val ≤ (n : ℝ) + 1 := h.2
      constructor
      · change (0 : ℝ) ≤ x.val.2.val - (n : ℝ)
        linarith only [hlo]
      · change x.val.2.val - (n : ℝ) ≤ (1 : ℝ)
        linarith only [hhi]⟩)
  have hq : Continuous q :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      ((((continuous_subtype_val.comp continuous_snd).comp continuous_subtype_val).sub
        continuous_const).subtype_mk _)
  have he : (fun x : band S n => assemble P x.val) = P n ∘ q := by
    funext x
    exact assemble_on_band P hseam n x.val x.property
  change Continuous (fun x : band S n => assemble P x.val)
  rw [he]
  exact (hc n).comp hq

include hseam in
theorem assemble_range : range (assemble P) = ⋃ n, range (P n) := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_iUnion.mpr ⟨⌊y.2.val⌋₊, (y.1, fraction y.2), rfl⟩
  · intro hx
    obtain ⟨n, y, rfl⟩ := mem_iUnion.mp hx
    exact ⟨shift n y, assemble_shift P hseam n y⟩

include hseam in
theorem assemble_band_image (n : ℕ) : assemble P '' band S n = range (P n) := by
  rw [← shift_range, ← range_comp]
  congr 1
  funext x
  exact assemble_shift P hseam n x

variable (hinj : ∀ n, Function.Injective (P n))
  (hadj : ∀ n, range (P n) ∩ range (P (n + 1)) =
    range (fun s => P n (s, one)))
  (hsep : ∀ m n : ℕ, m + 1 < n → Disjoint (range (P m)) (range (P n)))

include hinj hadj hsep in
theorem assemble_injective : Function.Injective (assemble P) := by
  have ordered (x y : S × Ray) (hxy : ⌊x.2.val⌋₊ ≤ ⌊y.2.val⌋₊)
      (he : assemble P x = assemble P y) : x = y := by
    let m := ⌊x.2.val⌋₊
    let n := ⌊y.2.val⌋₊
    change P m (x.1, fraction x.2) = P n (y.1, fraction y.2) at he
    by_cases hmn : m = n
    · have hv : (x.1, fraction x.2) = (y.1, fraction y.2) :=
        hinj m (by simpa only [hmn] using he)
      apply Prod.ext
      · exact congrArg (fun z : S × I => z.1) hv
      · apply Subtype.ext
        have ht := congrArg (fun v : S × I => v.2.val) hv
        change x.2.val - (m : ℝ) = y.2.val - (n : ℝ) at ht
        rw [hmn] at ht
        linarith
    · have hlt : m < n := lt_of_le_of_ne hxy hmn
      by_cases hs : n = m + 1
      · have hz : P m (x.1, fraction x.2) ∈ range (P m) ∩ range (P (m + 1)) := by
          refine ⟨⟨_, rfl⟩, ?_⟩
          rw [he, ← hs]
          exact ⟨_, rfl⟩
        rw [hadj] at hz
        obtain ⟨s, hsval⟩ := hz
        have hv := hinj m hsval
        have ht : (fraction x.2).val = 1 :=
          (congrArg (fun v : S × I => v.2.val) hv).symm
        exact False.elim ((ne_of_lt (fraction_lt_one x.2)) ht)
      · have hfar : m + 1 < n := by omega
        exact False.elim (disjoint_left.mp (hsep m n hfar)
          ⟨_, rfl⟩ ⟨_, he.symm⟩)
  intro x y he
  rcases le_total ⌊x.2.val⌋₊ ⌊y.2.val⌋₊ with h | h
  · exact ordered x y h he
  · exact (ordered y x h he.symm).symm

include hseam in
theorem assemble_closedMap [CompactSpace S] [T2Space X]
    (hc : ∀ n, Continuous (P n)) (hlf : LocallyFinite (fun n => range (P n))) :
    IsClosedMap (assemble P) := by
  intro A hA
  have hf := assemble_continuous P hseam hc
  have himage : assemble P '' A = ⋃ n, assemble P '' (A ∩ band S n) := by
    rw [← image_iUnion, ← inter_iUnion, band_cover, inter_univ]
  rw [himage]
  have hsub : ∀ n, assemble P '' (A ∩ band S n) ⊆ range (P n) := by
    intro n
    calc
      assemble P '' (A ∩ band S n) ⊆ assemble P '' band S n :=
        image_mono inter_subset_right
      _ = range (P n) := assemble_band_image P hseam n
  exact (hlf.subset hsub).isClosed_iUnion (fun n =>
    (((band_compact n).of_isClosed_subset (hA.inter (band_closed n))
      inter_subset_right).image hf).isClosed)

/-- Every compact product slab is actually used, with its original image.
The result is a homeomorphism onto their literal union. -/
def productHomeomorph [CompactSpace S] [T2Space X]
    (hc : ∀ n, Continuous (P n)) (hlf : LocallyFinite (fun n => range (P n))) :
    (S × Ray) ≃ₜ (⋃ n, range (P n)) :=
  (IsClosedEmbedding.of_continuous_injective_isClosedMap
    (assemble_continuous P hseam hc) (assemble_injective P hinj hadj hsep)
    (assemble_closedMap P hseam hc hlf)).isEmbedding.toHomeomorph.trans
      (Homeomorph.setCongr (assemble_range P hseam))

end RauzyN4.InfiniteProductGluing
