import RauzyN4.R148ArbitraryEndpointClosedSegmentation
import RauzyN4.R148AllStoppingPairModelsLPC
import Mathlib.Topology.Subpath
import Mathlib.Data.Finset.Sort

/-!
UNCOMPILED_SPECIALIST_CANDIDATE

Finite SINGLE complete-cell segmentation of arbitrary-endpoint paths in
actual finite original stopping families. The whole attachment LPC is
derived from the all-threshold actual pair theorem. FI supplies actual
two-carrier replacements; finite induction replaces every old segment.
All finite path and homotopy concatenations are made inside the literal
carrier intersected with the given open U.

An internal finite binary word stores actual paths and whole-cell ranges.
Its genuine closed leaf intervals are sorted to obtain a strictly increasing
finite partition of the entire top path. No final path, homotopy, partition,
LPC, classifier, or geometric certificate is supplied by a public caller.
Native verification is exclusively owned by the root agent.
-/

noncomputable section
open Set Filter Topology
open scoped Classical unitInterval

namespace RauzyN4.R148AllThresholdSingleCellPathSegmentation

open OriginalStopping R148ActualCofinalStoppingCores
open R148ArbitraryEndpointClosedSegmentation
open R148AllStoppingPairModelsLPC

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000

private def carrier (S : Finset Blocks) : Set stablePlane :=
  ⋃ b ∈ S, planeCell b

private theorem carrier_insert (b : Blocks) (S : Finset Blocks) :
    carrier (insert b S) = carrier S ∪ planeCell b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact Or.inr hxc
    · exact Or.inl (mem_iUnion₂.mpr ⟨c, hc, hxc⟩)
  · rintro (hx | hx)
    · obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion₂.mpr ⟨c, Finset.mem_insert_of_mem hc, hxc⟩
    · exact mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hx⟩

private theorem carrier_mono {S T : Finset Blocks} (hST : S ⊆ T) :
    carrier S ⊆ carrier T := by
  intro x hx
  obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨b, hST hb, hxb⟩

private theorem finite_compact_union_locallyPathConnected
    {X : Type*} {ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    (C : ι → Set X) (hc : ∀ i, IsCompact (C i))
    (hl : ∀ i, LocallyPathConnectedSpace ↥(C i)) :
    LocallyPathConnectedSpace ↥(⋃ i, C i) := by
  classical
  letI : ∀ i, CompactSpace ↥(C i) :=
    fun i => isCompact_iff_compactSpace.mp (hc i)
  letI : ∀ i, LocallyPathConnectedSpace ↥(C i) := hl
  let f : (Σ i, ↥(C i)) → ↥(⋃ i, C i) :=
    fun z => ⟨z.2.val, mem_iUnion.mpr ⟨z.1, z.2.property⟩⟩
  have hv : Continuous (fun z : Σ i, ↥(C i) => z.2.val) :=
    continuous_sigma fun _ => continuous_subtype_val
  have hf : Continuous f := hv.subtype_mk _
  have hs : Function.Surjective f := by
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨⟨i, ⟨x.val, hi⟩⟩, rfl⟩
  exact (Topology.IsQuotientMap.of_surjective_continuous hs hf).locallyPathConnectedSpace

private theorem actual_attachment_locallyPathConnected
    (q : ℕ) (S : Finset Blocks) (newCell : Blocks)
    (hS : ∀ b ∈ S, StopsAt q b) (hn : StopsAt q newCell) :
    LocallyPathConnectedSpace ↥(carrier S ∩ planeCell newCell) := by
  classical
  let C : {b : Blocks // b ∈ S} → Set stablePlane :=
    fun b => planeCell b.val ∩ planeCell newCell
  have he : carrier S ∩ planeCell newCell = ⋃ b : {b : Blocks // b ∈ S}, C b := by
    ext x
    constructor
    · rintro ⟨hx, hn⟩
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      exact mem_iUnion.mpr ⟨⟨b, hb⟩, hxb, hn⟩
    · intro hx
      obtain ⟨b, hb⟩ := mem_iUnion.mp hx
      exact ⟨mem_iUnion₂.mpr ⟨b.val, b.property, hb.1⟩, hb.2⟩
  have hgeometry (b : {b : Blocks // b ∈ S}) :
      IsCompact (C b) ∧ LocallyPathConnectedSpace ↥(C b) :=
    actual_stopping_pair_compact_locallyPathConnected q b.val newCell
      (hS b.val b.property) hn
  rw [he]
  exact finite_compact_union_locallyPathConnected C
    (fun b => (hgeometry b).1) (fun b => (hgeometry b).2)

/-! A finite word of actual paths, rather than an abstract incidence walk. -/
private inductive CellWord (S : Finset Blocks) (U : Set stablePlane) :
    stablePlane → stablePlane → Type
  | atom {x y : stablePlane} (b : Blocks) (hb : b ∈ S) (p : Path x y)
      (hp : ∀ t : I, p t ∈ planeCell b ∩ U) : CellWord S U x y
  | append {x y z : stablePlane} (p : CellWord S U x y)
      (q : CellWord S U y z) : CellWord S U x z

namespace CellWord

variable {S T : Finset Blocks} {U : Set stablePlane} {x y z : stablePlane}

private def toPath : {x y : stablePlane} → CellWord S U x y → Path x y
  | _, _, .atom _ _ p _ => p
  | _, _, .append p q => p.toPath.trans q.toPath

private def mono (hST : S ⊆ T) :
    {x y : stablePlane} → CellWord S U x y → CellWord T U x y
  | _, _, .atom b hb p hp => .atom b (hST hb) p hp
  | _, _, .append p q => .append (p.mono hST) (q.mono hST)

private theorem mono_toPath (w : CellWord S U x y) (hST : S ⊆ T) :
    (w.mono hST).toPath = w.toPath := by
  induction w with
  | atom => rfl
  | @append a b c p q hp hq => simp only [mono, toPath, hp, hq]

private def cast (w : CellWord S U x y) {x' y' : stablePlane}
    (hx : x' = x) (hy : y' = y) : CellWord S U x' y' := by
  subst x'
  subst y'
  exact w

private theorem cast_toPath (w : CellWord S U x y) {x' y' : stablePlane}
    (hx : x' = x) (hy : y' = y) :
    (w.cast hx hy).toPath = w.toPath.cast hx hy := by
  subst x'
  subst y'
  rfl

private def Leaves : {x y : stablePlane} → CellWord S U x y → Type
  | _, _, .atom _ _ _ _ => Unit
  | _, _, .append p q => p.Leaves ⊕ q.Leaves

private instance leavesFintype (w : CellWord S U x y) : Fintype w.Leaves := by
  induction w with
  | atom =>
      change Fintype Unit
      infer_instance
  | @append a b c p q hp hq =>
      change Fintype (p.Leaves ⊕ q.Leaves)
      letI : Fintype p.Leaves := hp
      letI : Fintype q.Leaves := hq
      infer_instance

private def leftHalf (t : I) : I :=
  ⟨(t : ℝ) / 2, by
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have h1 : (t : ℝ) ≤ 1 := t.property.2
    constructor <;> linarith⟩

private def rightHalf (t : I) : I :=
  ⟨((t : ℝ) + 1) / 2, by
    have h0 : (0 : ℝ) ≤ (t : ℝ) := t.property.1
    have h1 : (t : ℝ) ≤ 1 := t.property.2
    constructor <;> linarith⟩

private def doubleLeft (t : I) (ht : (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (t : ℝ), (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨t.property.1, ht⟩⟩

private def doubleRight (t : I) (ht : 1 / 2 ≤ (t : ℝ)) : I :=
  ⟨2 * (t : ℝ) - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨ht, t.property.2⟩⟩

private def left :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → I
  | _, _, .atom _ _ _ _ => fun _ => 0
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => leftHalf (p.left k))
        (fun k : q.Leaves => rightHalf (q.left k)) : (p.Leaves ⊕ q.Leaves) → I)

private def right :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → I
  | _, _, .atom _ _ _ _ => fun _ => 1
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => leftHalf (p.right k))
        (fun k : q.Leaves => rightHalf (q.right k)) : (p.Leaves ⊕ q.Leaves) → I)

private def owner :
    {x y : stablePlane} → (w : CellWord S U x y) → w.Leaves → Blocks
  | _, _, .atom b _ _ _ => fun _ => b
  | _, _, .append p q =>
      (Sum.elim
        (fun k : p.Leaves => p.owner k)
        (fun k : q.Leaves => q.owner k) : (p.Leaves ⊕ q.Leaves) → Blocks)

private theorem owner_mem (w : CellWord S U x y) :
    ∀ k : w.Leaves, w.owner k ∈ S := by
  induction w with
  | @atom a b c hc p hp =>
      intro k
      change c ∈ S
      exact hc
  | @append a b c p q hp hq =>
      intro k
      change p.Leaves ⊕ q.Leaves at k
      cases k with
      | inl k =>
          change p.owner k ∈ S
          exact hp k
      | inr k =>
          change q.owner k ∈ S
          exact hq k

private theorem closed_intervals_cover (w : CellWord S U x y) :
    ∀ t : I, ∃ k : w.Leaves, t ∈ Icc (w.left k) (w.right k) := by
  induction w with
  | @atom a b c hc p hp =>
      intro t
      refine ⟨(), ?_⟩
      change (0 : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1
      exact ⟨t.property.1, t.property.2⟩
  | @append a b c p q hp hq =>
      intro t
      by_cases ht : (t : ℝ) ≤ 1 / 2
      · obtain ⟨k, hk⟩ := hp (doubleLeft t ht)
        refine ⟨Sum.inl k, ?_⟩
        change (p.left k : ℝ) / 2 ≤ (t : ℝ) ∧ (t : ℝ) ≤ (p.right k : ℝ) / 2
        change (p.left k : ℝ) ≤ 2 * (t : ℝ) ∧ 2 * (t : ℝ) ≤ (p.right k : ℝ) at hk
        constructor <;> linarith [hk.1, hk.2]
      · obtain ⟨k, hk⟩ := hq (doubleRight t (not_le.mp ht).le)
        refine ⟨Sum.inr k, ?_⟩
        change ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) ∧
          (t : ℝ) ≤ ((q.right k : ℝ) + 1) / 2
        change (q.left k : ℝ) ≤ 2 * (t : ℝ) - 1 ∧
          2 * (t : ℝ) - 1 ≤ (q.right k : ℝ) at hk
        constructor <;> linarith [hk.1, hk.2]

private theorem closed_interval_values (w : CellWord S U x y) :
    ∀ k : w.Leaves, ∀ t ∈ Icc (w.left k) (w.right k),
      w.toPath t ∈ planeCell (w.owner k) ∩ U := by
  induction w with
  | @atom a b c hc p hp =>
      intro k t ht
      change p t ∈ planeCell c ∩ U
      exact hp t
  | @append a b c p q hp hq =>
      intro k
      change p.Leaves ⊕ q.Leaves at k
      cases k with
      | inl k =>
          intro t ht
          change (p.left k : ℝ) / 2 ≤ (t : ℝ) ∧
            (t : ℝ) ≤ (p.right k : ℝ) / 2 at ht
          change (p.toPath.trans q.toPath) t ∈ planeCell (p.owner k) ∩ U
          have hhalf : (t : ℝ) ≤ 1 / 2 := by
            have htr : (t : ℝ) ≤ (p.right k : ℝ) / 2 := ht.2
            have hr := (p.right k).property.2
            linarith
          let v : I := doubleLeft t hhalf
          have hv : v ∈ Icc (p.left k) (p.right k) := by
            change (p.left k : ℝ) ≤ 2 * (t : ℝ) ∧
              2 * (t : ℝ) ≤ (p.right k : ℝ)
            constructor <;> linarith [ht.1, ht.2]
          have he : (p.toPath.trans q.toPath) t = p.toPath v := by
            calc
              (p.toPath.trans q.toPath) t =
                  (p.toPath.trans q.toPath).extend (t : ℝ) :=
                (Path.extend_extends' (p.toPath.trans q.toPath) t).symm
              _ = p.toPath.extend (2 * (t : ℝ)) :=
                Path.extend_trans_of_le_half p.toPath q.toPath hhalf
              _ = p.toPath v := Path.extend_extends' p.toPath v
          rw [he]
          exact hp k v hv
      | inr k =>
          intro t ht
          change ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) ∧
            (t : ℝ) ≤ ((q.right k : ℝ) + 1) / 2 at ht
          change (p.toPath.trans q.toPath) t ∈ planeCell (q.owner k) ∩ U
          have hhalf : 1 / 2 ≤ (t : ℝ) := by
            have htl : ((q.left k : ℝ) + 1) / 2 ≤ (t : ℝ) := ht.1
            have hl := (q.left k).property.1
            linarith
          let v : I := doubleRight t hhalf
          have hv : v ∈ Icc (q.left k) (q.right k) := by
            change (q.left k : ℝ) ≤ 2 * (t : ℝ) - 1 ∧
              2 * (t : ℝ) - 1 ≤ (q.right k : ℝ)
            constructor <;> linarith [ht.1, ht.2]
          have he : (p.toPath.trans q.toPath) t = q.toPath v := by
            calc
              (p.toPath.trans q.toPath) t =
                  (p.toPath.trans q.toPath).extend (t : ℝ) :=
                (Path.extend_extends' (p.toPath.trans q.toPath) t).symm
              _ = q.toPath.extend (2 * (t : ℝ) - 1) :=
                Path.extend_trans_of_half_le p.toPath q.toPath hhalf
              _ = q.toPath v := Path.extend_extends' q.toPath v
          rw [he]
          exact hq k v hv

end CellWord

/-! The sorting facts below are the already accepted FI finite-order proof,
copied locally because FI's versions are private. They are not hypotheses. -/
private theorem finite_endpoint_partition (E : Finset I)
    (hzero : (0 : I) ∈ E) (hone : (1 : I) ∈ E) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      range s = (E : Set I) := by
  classical
  have hne : (0 : I) ≠ 1 := by
    intro h
    exact (zero_ne_one : (0 : ℝ) ≠ 1) (congrArg Subtype.val h)
  have htwo : 2 ≤ E.card := by
    calc
      2 = ({0, 1} : Finset I).card := (Finset.card_pair hne).symm
      _ ≤ E.card := Finset.card_le_card (by
        intro t ht
        rcases Finset.mem_insert.mp ht with ht | ht
        · simpa only [ht] using hzero
        · have ht' : t = 1 := Finset.mem_singleton.mp ht
          simpa only [ht'] using hone)
  let n : ℕ := E.card - 2
  have hcard : E.card = n + 2 := (Nat.sub_add_cancel htwo).symm
  let e : Fin (n + 2) ↪o I := E.orderEmbOfFin hcard
  have hrange : range e = (E : Set I) := Finset.range_orderEmbOfFin E hcard
  have hzeroRange : (0 : I) ∈ range e := by rw [hrange]; exact hzero
  have honeRange : (1 : I) ∈ range e := by rw [hrange]; exact hone
  obtain ⟨kzero, hkzero⟩ := hzeroRange
  obtain ⟨kone, hkone⟩ := honeRange
  have ezero : e (0 : Fin (n + 2)) = 0 := by
    have hindex : (0 : Fin (n + 2)) ≤ kzero := Nat.zero_le _
    have h := e.strictMono.monotone hindex
    rw [hkzero] at h
    exact le_antisymm h unitInterval.nonneg'
  have eone : e (Fin.last (n + 1)) = 1 := by
    have hindex : kone ≤ Fin.last (n + 1) := by
      change (kone : ℕ) ≤ n + 1
      exact Nat.le_of_lt_succ kone.isLt
    have h := e.strictMono.monotone hindex
    rw [hkone] at h
    exact le_antisymm unitInterval.le_one' h
  exact ⟨n, e, e.strictMono, ezero, eone, hrange⟩

private theorem no_ordered_value_between {n : ℕ} (s : Fin (n + 2) → I)
    (hs : StrictMono s) (j : Fin (n + 1)) (k : Fin (n + 2)) :
    ¬(s j.castSucc < s k ∧ s k < s j.succ) := by
  rintro ⟨hleft, hright⟩
  have hkleft : j.castSucc < k := hs.lt_iff_lt.mp hleft
  have hkright : k < j.succ := hs.lt_iff_lt.mp hright
  change (j : ℕ) < (k : ℕ) at hkleft
  change (k : ℕ) < (j : ℕ) + 1 at hkright
  exact (not_lt_of_ge (Nat.succ_le_of_lt hkleft)) hkright

private theorem word_partition {S : Finset Blocks} {U : Set stablePlane}
    {x y : stablePlane} (w : CellWord S U x y) :
    ∃ (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      ∀ j : Fin (n + 1), ∃ b ∈ S,
        range (w.toPath.subpath (s j.castSucc) (s j.succ)) ⊆ planeCell b ∩ U := by
  classical
  let E : Finset I := insert 0 (insert 1
    ((Finset.univ.image w.left) ∪ (Finset.univ.image w.right)))
  have hleftE (k : w.Leaves) : w.left k ∈ E := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  have hrightE (k : w.Leaves) : w.right k ∈ E := by
    apply Finset.mem_insert_of_mem
    apply Finset.mem_insert_of_mem
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ k))
  obtain ⟨n, s, hs, hs0, hs1, hsrange⟩ :=
    finite_endpoint_partition E (by simp [E]) (by simp [E])
  refine ⟨n, s, hs, hs0, hs1, ?_⟩
  intro j
  have hlt : s j.castSucc < s j.succ := hs j.castSucc_lt_succ
  let t : I := ⟨((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2, by
    constructor
    · have ha := (s j.castSucc).property.1
      have hb := (s j.succ).property.1
      linarith
    · have ha := (s j.castSucc).property.2
      have hb := (s j.succ).property.2
      linarith⟩
  have ht : s j.castSucc < t ∧ t < s j.succ := by
    have hlt' : (s j.castSucc : ℝ) < (s j.succ : ℝ) := hlt
    change (s j.castSucc : ℝ) < ((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2 ∧
      ((s j.castSucc : ℝ) + (s j.succ : ℝ)) / 2 < (s j.succ : ℝ)
    constructor <;> linarith
  obtain ⟨k, hk⟩ := w.closed_intervals_cover t
  have hno (u : I) (hu : u ∈ E) :
      ¬(s j.castSucc < u ∧ u < s j.succ) := by
    have hurange : u ∈ range s := by rw [hsrange]; exact hu
    obtain ⟨v, rfl⟩ := hurange
    exact no_ordered_value_between s hs j v
  have hl : w.left k ≤ s j.castSucc := by
    by_contra h
    exact hno (w.left k) (hleftE k)
      ⟨not_le.mp h, hk.1.trans_lt ht.2⟩
  have hr : s j.succ ≤ w.right k := by
    by_contra h
    exact hno (w.right k) (hrightE k)
      ⟨ht.1.trans_le hk.2, not_le.mp h⟩
  refine ⟨w.owner k, w.owner_mem k, ?_⟩
  rw [Path.range_subpath_of_le _ _ _ hlt.le]
  rintro z ⟨v, hv, rfl⟩
  exact w.closed_interval_values k v ⟨hl.trans hv.1, hv.2.trans hr⟩

/-! Paths/homotopies are lifted before concatenation, so all finite
reparametrizations and concatenation homotopies stay in the literal carrier. -/
private def liftPath {K : Set stablePlane} {x y : stablePlane}
    (p : Path x y) (hx : x ∈ K) (hy : y ∈ K) (hp : ∀ t : I, p t ∈ K) :
    Path (⟨x, hx⟩ : K) ⟨y, hy⟩ where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def liftTarget {K : Set stablePlane} {x y : K} (p : Path x y)
    (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ K) : Path x y where
  toFun t := ⟨q t, by
    have ht := hH (1, t)
    rw [H.apply_one] at ht
    exact ht⟩
  continuous_toFun := q.continuous.subtype_mk _
  source' := Subtype.ext q.source
  target' := Subtype.ext q.target

private def liftHomotopy {K : Set stablePlane} {x y : K} (p : Path x y)
    (q : Path (x : stablePlane) (y : stablePlane))
    (H : (p.map continuous_subtype_val).Homotopy q)
    (hH : ∀ z : I × I, H z ∈ K) :
    p.Homotopy (liftTarget p q H hH) where
  toFun z := ⟨H z, hH z⟩
  continuous_toFun := H.continuous.subtype_mk _
  map_zero_left t := Subtype.ext (H.apply_zero t)
  map_one_left t := Subtype.ext (H.apply_one t)
  prop' u t ht := Subtype.ext (H.prop' u t ht)

private structure SegmentDatum (S : Finset Blocks) (U K : Set stablePlane)
    {x y : K} (p : Path x y) where
  word : CellWord S U (x : stablePlane) (y : stablePlane)
  top : Path x y
  homotopy : p.Homotopy top
  top_eq_word : top.map continuous_subtype_val = word.toPath

private def concatWord {S : Finset Blocks} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 1) → stablePlane)
    (W : (j : Fin n) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) : CellWord S U (v 0) (v (Fin.last n)) :=
  Fin.dfoldl n (fun j => CellWord S U (v 0) (v j))
    (fun j w => .append w (W j)) seed

private theorem concatWord_succ {S : Finset Blocks} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 2) → stablePlane)
    (W : (j : Fin (n + 1)) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) :
    concatWord v W seed =
      .append (concatWord (v ∘ Fin.castSucc) (fun j => W j.castSucc) seed)
        (W (Fin.last n)) := by
  rw [concatWord, Fin.dfoldl_succ_last]
  rfl

private theorem concatWord_toPath {S : Finset Blocks} {U : Set stablePlane} {n : ℕ}
    (v : Fin (n + 1) → stablePlane)
    (W : (j : Fin n) → CellWord S U (v j.castSucc) (v j.succ))
    (seed : CellWord S U (v 0) (v 0)) (hseed : seed.toPath = Path.refl (v 0)) :
    (concatWord v W seed).toPath = Path.concat v (fun j => (W j).toPath) := by
  induction n with
  | zero =>
      rw [concatWord, Fin.dfoldl_zero, Path.concat_zero]
      exact hseed
  | succ n ih =>
      rw [concatWord_succ (v := v) (W := W) (seed := seed),
        CellWord.toPath, Path.concat_succ]
      let seed' : CellWord S U ((v ∘ Fin.castSucc) 0) ((v ∘ Fin.castSucc) 0) :=
        by simpa only [Function.comp_apply, Fin.castSucc_zero] using seed
      have hseed' :
          seed'.toPath = Path.refl ((v ∘ Fin.castSucc) 0) := by
        simpa only [seed', id_eq, Function.comp_apply, Fin.castSucc_zero] using hseed
      have hi := ih (v ∘ Fin.castSucc) (fun j => W j.castSucc)
        seed'
        hseed'
      simpa only [seed', id_eq, Function.comp_apply, Function.comp_def,
        Fin.castSucc_zero, Fin.succ_last] using
        congrArg (fun r => r.trans ((W (Fin.last n)).toPath)) hi

private theorem concat_map {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {n : ℕ} (v : Fin (n + 1) → X)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    {f : X → Y} (hf : Continuous f) :
    (Path.concat v P).map hf =
      Path.concat (f ∘ v) (fun j => (P j).map hf) := by
  induction n with
  | zero => rw [Path.concat_zero, Path.concat_zero]; rfl
  | succ n ih =>
      rw [Path.concat_succ, Path.map_trans, Path.concat_succ]
      have hi := ih (v ∘ Fin.castSucc) (fun j => P j.castSucc)
      simpa only [Function.comp_apply, Function.comp_def] using
        congrArg (fun r => r.trans ((P (Fin.last n)).map hf)) hi

/-! Actual finite-family induction. The induction hypothesis is applied to
whole old subpaths, and every resulting homotopy is lifted to the full union
intersected with U before its finite concatenation. -/
private theorem family_word_replacement (level : ℕ)
    (U : Set stablePlane) (hU : IsOpen U) :
    ∀ S : Finset Blocks, (∀ b ∈ S, StopsAt level b) →
      ∀ {x y : stablePlane} (p : Path x y),
        (∀ t : I, p t ∈ carrier S ∩ U) →
        ∃ w : CellWord S U x y, ∃ H : p.Homotopy w.toPath,
          ∀ z : I × I, H z ∈ carrier S ∩ U := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
      intro _ x y p hp
      have ht := (hp 0).1
      exfalso
      simpa [carrier] using ht
  | @insert b S hnot ih =>
      intro hS x y p hp
      have hS' : ∀ c ∈ S, StopsAt level c :=
        fun c hc => hS c (Finset.mem_insert_of_mem hc)
      have hb : StopsAt level b := hS b (Finset.mem_insert_self _ _)
      have hcontact := actual_attachment_locallyPathConnected level S b hS' hb
      have hcontact' :
          LocallyPathConnectedSpace
            ↥((⋃ c ∈ S, planeCell c) ∩ planeCell b) := by
        simpa [carrier] using hcontact
      have hxX : x ∈ (⋃ c ∈ S, planeCell c) ∪ planeCell b := by
        have ht := (hp 0).1
        rw [p.source, carrier_insert] at ht
        simpa [carrier] using ht
      have hyX : y ∈ (⋃ c ∈ S, planeCell c) ∪ planeCell b := by
        have ht := (hp 1).1
        rw [p.target, carrier_insert] at ht
        simpa [carrier] using ht
      have hpX (t : I) :
          p t ∈ (⋃ c ∈ S, planeCell c) ∪ planeCell b := by
        have ht := (hp t).1
        rw [carrier_insert] at ht
        simpa [carrier] using ht
      let pX : Path
          (⟨x, hxX⟩ : ↥((⋃ c ∈ S, planeCell c) ∪ planeCell b))
          ⟨y, hyX⟩ :=
        liftPath p hxX hyX hpX
      obtain ⟨ρ, hρ, q, G, n, s, hs, hs0, hs1, hsegments,
        hbottom, htop, hleft, hright, hGU, hclose, hfixed⟩ :=
        finite_stopping_cell_arbitrary_endpoint_open_region_segmentation
          S b hcontact' U hU ⟨x, hxX⟩ ⟨y, hyX⟩ pX (fun t => (hp t).2)
      let K : Set stablePlane := carrier (insert b S) ∩ U
      have hxK : x ∈ K := by
        have ht := hp 0
        rw [p.source] at ht
        exact ht
      have hyK : y ∈ K := by
        have ht := hp 1
        rw [p.target] at ht
        exact ht
      have hGK (z : I × I) : G z ∈ K := by
        change G z ∈ carrier (insert b S) ∩ U
        rw [carrier_insert]
        simpa [carrier] using hGU z
      have hqK (t : I) : q t ∈ K := by
        have ht := hGK (t, 1)
        rw [htop t] at ht
        exact ht
      let xp : K := ⟨x, hxK⟩
      let yp : K := ⟨y, hyK⟩
      let pY : Path xp yp := liftPath p hxK hyK hp
      let qY : Path xp yp := liftPath q hxK hyK hqK
      let FY : pY.Homotopy qY := {
        toFun := fun z => ⟨G (z.2, z.1), hGK (z.2, z.1)⟩
        continuous_toFun :=
          (G.continuous.comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
        map_zero_left := fun t => Subtype.ext (hbottom t)
        map_one_left := fun t => Subtype.ext (htop t)
        prop' := by
          intro u t ht
          rcases ht with ht | ht
          · subst t
            apply Subtype.ext
            exact (hleft u).trans p.source.symm
          · have ht' : t = 1 := mem_singleton_iff.mp ht
            subst t
            apply Subtype.ext
            exact (hright u).trans p.target.symm }
      let v : Fin (n + 2) → K := fun j => qY (s j)
      let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
        fun j => qY.subpath (s j.castSucc) (s j.succ)
      have hdatum (j : Fin (n + 1)) :
          Nonempty (SegmentDatum (insert b S) U K (P j)) := by
        let pseg : Path ((v j.castSucc : K) : stablePlane)
            ((v j.succ : K) : stablePlane) :=
          q.subpath (s j.castSucc) (s j.succ)
        have he : pseg = (P j).map continuous_subtype_val := by
          apply Path.ext
          funext t
          rfl
        rcases hsegments j with hP | hCi
        · have hpseg (t : I) : pseg t ∈ carrier S ∩ U :=
            hP ⟨t, rfl⟩
          obtain ⟨w, H, hH⟩ := ih hS' pseg hpseg
          let w' : CellWord (insert b S) U
              ((v j.castSucc : K) : stablePlane) ((v j.succ : K) : stablePlane) :=
            w.mono (Finset.subset_insert b S)
          have hw : w'.toPath = w.toPath := w.mono_toPath (Finset.subset_insert b S)
          let H' : ((P j).map continuous_subtype_val).Homotopy w'.toPath :=
            H.cast he hw.symm
          have hH' (z : I × I) : H' z ∈ K := by
            have hz := hH z
            exact ⟨carrier_mono (Finset.subset_insert b S) hz.1, hz.2⟩
          refine ⟨{
            word := w'
            top := liftTarget (P j) w'.toPath H' hH'
            homotopy := liftHomotopy (P j) w'.toPath H' hH'
            top_eq_word := ?_ }⟩
          apply Path.ext
          funext t
          rfl
        · let w' : CellWord (insert b S) U
              ((v j.castSucc : K) : stablePlane) ((v j.succ : K) : stablePlane) :=
            .atom b (Finset.mem_insert_self _ _) pseg (fun t => hCi ⟨t, rfl⟩)
          have hw' : w'.toPath = pseg := by
            rfl
          have htop' : ((P j).map continuous_subtype_val) = w'.toPath :=
            he.symm.trans hw'.symm
          let H' : ((P j).map continuous_subtype_val).Homotopy w'.toPath :=
            (Path.Homotopy.refl ((P j).map continuous_subtype_val)).cast rfl htop'
          have hH' (z : I × I) : H' z ∈ K := by
            change pseg z.2 ∈ carrier (insert b S) ∩ U
            have hz := hCi ⟨z.2, rfl⟩
            exact ⟨mem_iUnion₂.mpr ⟨b, Finset.mem_insert_self _ _, hz.1⟩, hz.2⟩
          refine ⟨{
            word := w'
            top := liftTarget (P j) w'.toPath H' hH'
            homotopy := liftHomotopy (P j) w'.toPath H' hH'
            top_eq_word := ?_ }⟩
          apply Path.ext
          funext t
          rfl
      let d (j : Fin (n + 1)) : SegmentDatum (insert b S) U K (P j) :=
        Classical.choice (hdatum j)
      let Q : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
        fun j => (d j).top
      let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v Q
      let Hcat : (Path.concat v P).Homotopy cat :=
        Path.Homotopy.concat v P Q (fun j => (d j).homotopy)
      let Hsub : (Path.concat v P).Homotopy (qY.subpath (s 0) (s (Fin.last (n + 1)))) :=
        Path.Homotopy.concatSubpath qY s
      have hxv : xp = v 0 := by
        change xp = qY (s 0)
        rw [hs0, qY.source]
      have hyv : yp = v (Fin.last (n + 1)) := by
        change yp = qY (s (Fin.last (n + 1)))
        rw [hs1, qY.target]
      let cat' : Path xp yp := cat.cast hxv hyv
      have hsub : (qY.subpath (s 0) (s (Fin.last (n + 1)))).cast hxv hyv = qY := by
        apply Path.ext
        funext t
        change qY.subpath (s 0) (s (Fin.last (n + 1))) t = qY t
        rw [hs0, hs1]
        exact congrArg (fun r : Path (qY 0) (qY 1) => r t) (Path.subpath_zero_one qY)
      let Htop : qY.Homotopy cat' :=
        ((Hsub.symm.trans Hcat).pathCast hxv hyv).cast hsub rfl
      let Htotal : pY.Homotopy cat' := FY.trans Htop
      obtain ⟨seedOwner, hseedOwner, hseedCell⟩ :=
        mem_iUnion₂.mp (v 0).property.1
      let seed : CellWord (insert b S) U (v 0 : stablePlane) (v 0 : stablePlane) :=
        .atom seedOwner hseedOwner (Path.refl (v 0 : stablePlane))
          (fun _ => ⟨hseedCell, (v 0).property.2⟩)
      let vw : Fin (n + 2) → stablePlane := fun j => (v j : stablePlane)
      let W : (j : Fin (n + 1)) → CellWord (insert b S) U
          (vw j.castSucc) (vw j.succ) := fun j => (d j).word
      let wcat : CellWord (insert b S) U (vw 0) (vw (Fin.last (n + 1))) :=
        concatWord vw W seed
      have hcatword : cat.map continuous_subtype_val = wcat.toPath := by
        have hQ : (fun j : Fin (n + 1) => (Q j).map continuous_subtype_val) =
            (fun j => (W j).toPath) := by
          funext j
          exact (d j).top_eq_word
        have hseed : seed.toPath = Path.refl (vw 0) := by
          simp [seed, vw, CellWord.toPath]
        have hword : (concatWord vw W seed).toPath =
            Path.concat vw (fun j => (W j).toPath) :=
          concatWord_toPath vw W seed hseed
        change (Path.concat v Q).map continuous_subtype_val =
          (concatWord vw W seed).toPath
        rw [concat_map, hword, hQ]
        simpa only [vw, Function.comp_apply, Function.comp_def]
      have hxw : x = vw 0 := congrArg Subtype.val hxv
      have hyw : y = vw (Fin.last (n + 1)) := congrArg Subtype.val hyv
      let w : CellWord (insert b S) U x y := wcat.cast hxw hyw
      have hsource : pY.map continuous_subtype_val = p := by
        apply Path.ext
        funext t
        rfl
      have htarget : cat'.map continuous_subtype_val = w.toPath := by
        change (cat.cast hxv hyv).map continuous_subtype_val =
          (wcat.cast hxw hyw).toPath
        rw [CellWord.cast_toPath]
        apply Path.ext
        funext t
        change (cat t : stablePlane) = wcat.toPath t
        exact congrArg (fun r : Path (vw 0) (vw (Fin.last (n + 1))) => r t) hcatword
      let H : p.Homotopy w.toPath :=
        (Htotal.map ⟨Subtype.val, continuous_subtype_val⟩).cast hsource htarget
      refine ⟨w, H, ?_⟩
      intro z
      exact (Htotal z).property

/-! Public outputs expose actual continuous paths and actual endpoint-fixed
square homotopies, together with a strict full SINGLE-cell partition. -/
/-- Arbitrary endpoints and every threshold. The whole finite original
stopping family is handled internally; neither attachment LPC nor a supplied
segmentation/classifier is a public hypothesis. -/
theorem all_threshold_finite_cell_open_region_path_segmentation
    (level : ℕ) (S : Finset Blocks) (hS : ∀ b ∈ S, StopsAt level b)
    (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥(⋃ b ∈ S, planeCell b)) (γ : Path x y)
    (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ (q : Path (x : stablePlane) (y : stablePlane)) (H : p.Homotopy q)
      (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1), ∃ b ∈ S,
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ planeCell b ∩ U) ∧
      ∀ z : I × I, H z ∈ (⋃ b ∈ S, planeCell b) ∩ U := by
  classical
  dsimp only
  let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
  have hp (t : I) : p t ∈ carrier S ∩ U := ⟨(γ t).property, hγ t⟩
  obtain ⟨w, H, hH⟩ := family_word_replacement level U hU S hS p hp
  obtain ⟨n, s, hs, hs0, hs1, hsegments⟩ := word_partition w
  exact ⟨w.toPath, H, n, s, hs, hs0, hs1, hsegments, hH⟩

open R148ActualSecondMacroPredecessorFiltering

/-- DIRECT complete original predecessor-domain instance. Finiteness comes
from ALL StopsAt15 words, so complete tails and all original addresses are
retained. Every final closed subpath lies in one complete predecessor cell,
and the whole endpoint-fixed homotopy stays in the literal full D intersect U.
No twelve-cell, sixty-one-word, owner, LPC, or final homotopy certificate is a
caller premise. This does not assert simple connectivity or an open-side zero. -/
theorem actual_second_full_predecessor_single_cell_open_region_path_segmentation
    (U : Set stablePlane) (hU : IsOpen U)
    (x y : ↥actualSecondPredecessorUnion) (γ : Path x y)
    (hγ : ∀ t : I, (γ t : stablePlane) ∈ U) :
    let p : Path (x : stablePlane) (y : stablePlane) := γ.map continuous_subtype_val
    ∃ (q : Path (x : stablePlane) (y : stablePlane)) (H : p.Homotopy q)
      (n : ℕ) (s : Fin (n + 2) → I),
      StrictMono s ∧ s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
      (∀ j : Fin (n + 1), ∃ b ∈ actualSecondPredecessorDomain,
        range (q.subpath (s j.castSucc) (s j.succ)) ⊆ planeCell b ∩ U) ∧
      ∀ z : I × I, H z ∈ actualSecondPredecessorUnion ∩ U := by
  classical
  dsimp only
  have hD : actualSecondPredecessorDomain.Finite :=
    (stoppingWords_finite 15).subset (by intro b hb; exact hb.1)
  let S : Finset Blocks := hD.toFinset
  have hmem (b : Blocks) : b ∈ S ↔ b ∈ actualSecondPredecessorDomain :=
    hD.mem_toFinset
  have he : (⋃ b ∈ S, planeCell b) = actualSecondPredecessorUnion := by
    ext z
    constructor
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨b, (hmem b).mp hb, hzb⟩
    · intro hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp hz
      exact mem_iUnion₂.mpr ⟨b, (hmem b).mpr hb, hzb⟩
  have hS (b : Blocks) (hb : b ∈ S) : StopsAt 15 b := ((hmem b).mp hb).1
  let f : ↥actualSecondPredecessorUnion → ↥(⋃ b ∈ S, planeCell b) :=
    fun z => ⟨z.val, by rw [he]; exact z.property⟩
  have hf : Continuous f := continuous_subtype_val.subtype_mk _
  let γ' : Path (f x) (f y) := γ.map hf
  obtain ⟨q, H, n, s, hs, hs0, hs1, hsegments, hH⟩ :=
    all_threshold_finite_cell_open_region_path_segmentation 15 S hS U hU
      (f x) (f y) γ' hγ
  have hsource : γ'.map continuous_subtype_val = γ.map continuous_subtype_val := by
    apply Path.ext
    funext t
    rfl
  let H' : (γ.map continuous_subtype_val).Homotopy q := H.cast hsource rfl
  refine ⟨q, H', n, s, hs, hs0, hs1, ?_, ?_⟩
  · intro j
    obtain ⟨b, hb, hrange⟩ := hsegments j
    exact ⟨b, (hmem b).mp hb, hrange⟩
  · intro z
    have hz := hH z
    exact ⟨he.subset hz.1, hz.2⟩

end RauzyN4.R148AllThresholdSingleCellPathSegmentation
