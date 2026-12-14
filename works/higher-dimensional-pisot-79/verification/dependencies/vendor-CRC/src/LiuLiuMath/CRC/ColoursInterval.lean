import LiuLiuMath.CRC.ColoursCommon
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.Lemmas

/-!
# A complete interval from a nonmeagre set of times

This optional step uses more than density. With a nonmeagre set of times
having at least c distinct classes, some fixed c-tuple of placed letters
is separated on an interval. The half-open convention makes a common
crossing persist to the right, even when the starting time is a vertex.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Geometry
open Set
variable {L A : Type*} [AddCommGroup L] {G : Geometry L A} {c : ℕ}

lemma Hit.later {x : L} {w : List A} {t y : ℝ} {p : L × A}
    (h : G.Hit x w t p) (hl : t ≤ y) (hr : y < G.len (p.1 + G.ℓ p.2)) :
    G.Hit x w y p := by
  obtain ⟨u,v,he,hx,hp⟩ := h
  exact ⟨u,v,he,hx,hp.1.trans hl,hr⟩

/-- At a single time choose actual representatives of any c different classes. -/
lemma singleton_of_injection {t : ℝ} (e : Fin c → G.Fibre t) (he : Function.Injective e) :
    ∃ K : Fin c → L × A, G.CompleteAt (singletonRows K) t := by
  choose a ha using fun i => (e i).val.represented
  have ht (i : Fin c) : (a i).time = t :=
    (congrArg Colour.time (ha i)).trans (e i).property
  refine ⟨fun i => (a i).tile,a,?_,?_⟩
  · intro i
    refine ⟨ht i,[],[],rfl,by simp [singletonRows,total],?_⟩
    rw [← ht i]
    exact (a i).covers
  · intro i j hij
    apply he
    exact Subtype.ext ((ha i).symm.trans (hij.trans (ha j)))

namespace Generic
variable (H : G.Generic c) {P : Patch L A c} {t : ℝ}

lemma singleton_at (ht : t ∈ H.good) :
    ∃ K : Fin c → L × A, G.CompleteAt (singletonRows K) t :=
  singleton_of_injection (H.code ht).symm (H.code ht).symm.injective

include H in
/-- Right accumulation is sufficient. Separation need not be open. -/
lemma complete_of_right (h : ∀ z > t, ∃ y, t < y ∧ y < z ∧ G.CompleteAt P y) :
    G.CompleteAt P t := by
  apply H.complete_iff.mpr
  intro n
  let R := H.tiles.level n P
  let x := H.tiles.height n t
  have hp : 0 < H.tiles.ρ ^ n := pow_pos G.positive n
  have denseRight (z : ℝ) (hz : x < z) :
      ∃ y, x < y ∧ y < z ∧ ∃ J : Fin c → L × A,
        (∀ i, G.Hit (R i).1 (R i).2 y (J i)) ∧ Function.Injective J := by
    obtain ⟨u,hu,hz',h'⟩ := h (z / H.tiles.ρ ^ n)
      ((lt_div_iff₀ hp).mpr (by rw [mul_comm]; exact hz))
    obtain ⟨J,hJ,hi⟩ := H.complete_iff.mp h' n
    refine ⟨H.tiles.height n u,mul_lt_mul_of_pos_left hu hp,?_,J,hJ,hi⟩
    rw [Tiles.height,mul_comm]
    exact (lt_div_iff₀ hp).mp hz'
  have inside (i : Fin c) : G.Inside (R i).1 (R i).2 x := by
    constructor
    · by_contra! hlt
      obtain ⟨_,_,hy,J,hJ,_⟩ := denseRight _ hlt
      exact hy.not_ge (hJ i).inside.1
    · obtain ⟨_,hy,_,J,hJ,_⟩ := denseRight (x+1) (lt_add_one _)
      exact hy.trans (hJ i).inside.2
  choose K hK using fun i => (inside i).exists_hit
  refine ⟨K,hK,?_⟩
  intro i j hij
  have hi := hK i
  have hj := hK j
  rw [← hij] at hj
  obtain ⟨_,hl,hr,J,hJ,inj⟩ := denseRight _ hi.covers.2
  exact inj (((hJ i).unique (hi.later hl.le hr)).trans
    ((hJ j).unique (hj.later hl.le hr)).symm)

include H in
lemma complete_of_interior (ht : t ∈ interior (closure {y | G.CompleteAt P y})) :
    G.CompleteAt P t := by
  apply H.complete_of_right
  intro z hz
  obtain ⟨a,b,⟨_,hb⟩,hs⟩ := mem_nhds_iff_exists_Ioo_subset.mp (mem_interior_iff_mem_nhds.mp ht)
  obtain ⟨v,hv,hv'⟩ := exists_between (lt_min hz hb)
  have hvcl := hs (show v ∈ Ioo a b from
    ⟨(show a < t by assumption).trans hv,hv'.trans_le (min_le_right ..)⟩)
  obtain ⟨u,hu,hu'⟩ := (mem_closure_iff.mp hvcl) (Ioo t z) isOpen_Ioo
    ⟨hv,hv'.trans_le (min_le_left ..)⟩
  exact ⟨u,hu.1,hu.2,hu'⟩

include H in
/-- It suffices that the times with at least c classes be nonmeagre.
They need not all belong to the chosen invariant set. -/
theorem singleton_interval [Finite A]
    (large : ¬ IsMeagre {t : ℝ | Nonempty (Fin c ↪ G.Fibre t)}) :
    ∃ (K : Fin c → L × A) (r b : ℝ), r < b ∧
      ∀ t, r ≤ t → t < b → G.CompleteAt (singletonRows K) t := by
  classical
  let : Countable L := Function.Surjective.countable (length_onto G.ℓ G.gen)
  let S (K : Fin c → L × A) := {t | G.CompleteAt (singletonRows K) t}
  have hex : ∃ K, (interior (closure (S K))).Nonempty := by
    by_contra hn
    have hm (K) : IsMeagre (S K) :=
      IsNowhereDense.isMeagre (Set.not_nonempty_iff_eq_empty.mp (fun h => hn ⟨K,h⟩))
    apply large
    apply (isMeagre_iUnion hm).mono
    rintro t ⟨e⟩
    obtain ⟨K,hK⟩ := singleton_of_injection e e.injective
    exact mem_iUnion.mpr ⟨K,hK⟩
  obtain ⟨K,r,hr⟩ := hex
  obtain ⟨a,b,⟨ha,hb⟩,hs⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (isOpen_interior.mem_nhds hr)
  exact ⟨K,r,b,hb,fun _ hl hu => H.complete_of_interior (hs ⟨ha.trans_le hl,hu⟩)⟩

theorem interval_of_nonmeagre [Finite A] (large : ¬ IsMeagre H.good) :
    ∃ (P : Patch L A c) (r b : ℝ), r < b ∧ H.CompleteOn P r b := by
  obtain ⟨K,r,b,hb,h⟩ := H.singleton_interval (fun hm => large (hm.mono (by
    intro t ht
    exact ⟨(H.code ht).symm.toEmbedding⟩)))
  exact ⟨singletonRows K,r,b,hb,fun t _ => h t⟩

end Generic
end LiuLiuMath.CRC.Geometry
