import RauzyNonball.Arithmetic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-! Incidence of closed unit cubical faces in arbitrary alphabet dimension. -/

namespace RauzyNonball.Geometry

open Finset Set
open scoped BigOperators

/-- The integer corner is the least point of the face. A pinned coordinate is fixed. -/
def cubicalFace {n : ℕ} (z : Fin n → ℤ) (pinned : Finset (Fin n)) : Set (Fin n → ℝ) :=
  {x | ∀ i, (z i : ℝ) ≤ x i ∧ x i ≤ (z i : ℝ)+1 ∧ (i ∈ pinned → x i = z i)}

abbrev lowerFace {n : ℕ} (z : Fin n → ℤ) (i : Fin n) := cubicalFace z {i}

theorem corner_mem_cubicalFace {n : ℕ} (z : Fin n → ℤ) (s : Finset (Fin n)) :
    (fun i => (z i : ℝ)) ∈ cubicalFace z s :=
  fun _ => ⟨le_rfl, by linarith, fun _ => rfl⟩

theorem isClosed_cubicalFace {n : ℕ} (z : Fin n → ℤ) (s : Finset (Fin n)) :
    IsClosed (cubicalFace z s) := by
  unfold cubicalFace
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro i
  rw [Set.ofPred_and,Set.ofPred_and]
  apply IsClosed.inter (isClosed_le continuous_const (continuous_apply i))
  apply IsClosed.inter (isClosed_le (continuous_apply i) continuous_const)
  let F : Set (Fin n → ℝ) := {x | i ∈ s → x i = (z i:ℝ)}
  change IsClosed F
  by_cases h : i ∈ s
  · have he : F = {x : Fin n → ℝ | x i = (z i:ℝ)} := Set.ext fun x => by
      change (i ∈ s → x i = (z i:ℝ)) ↔ x i = (z i:ℝ); simp [h]
    rw [he]
    exact isClosed_eq (continuous_apply i) continuous_const
  · have he : F = Set.univ := Set.ext fun x => by
      change (i ∈ s → x i = (z i:ℝ)) ↔ True; simp [h]
    rw [he]; exact isClosed_univ

theorem isCompact_cubicalFace {n : ℕ} (z : Fin n → ℤ) (s : Finset (Fin n)) :
    IsCompact (cubicalFace z s) :=
  (isCompact_Icc (a := fun i => (z i : ℝ)) (b := fun i => (z i : ℝ)+1)).of_isClosed_subset
    (isClosed_cubicalFace z s) fun _ hx => ⟨fun i => (hx i).1, fun i => (hx i).2.1⟩

/-- Two intersecting elementary faces meet along their common elementary subface. -/
theorem cubicalFace_inter {n : ℕ} {z w : Fin n → ℤ} {s t : Finset (Fin n)}
    (hne : (cubicalFace z s ∩ cubicalFace w t).Nonempty) :
    cubicalFace z s ∩ cubicalFace w t =
      cubicalFace (fun i => max (z i) (w i)) (s ∪ t ∪ univ.filter (fun i => z i ≠ w i)) := by
  obtain ⟨v,hz,hw⟩ := hne
  ext x
  constructor
  · rintro ⟨hx,hy⟩ i
    have ha := hx i
    have hb := hy i
    simp only [Int.cast_max, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨max_le ha.1 hb.1, ?_, ?_⟩
    · linarith [le_max_left (z i:ℝ) (w i:ℝ)]
    · rintro ((hi | hi) | hi)
      · rw [ha.2.2 hi]; exact (max_eq_left (by linarith [ha.2.2 hi])).symm
      · rw [hb.2.2 hi]; exact (max_eq_right (by linarith [hb.2.2 hi])).symm
      · rcases lt_or_gt_of_ne hi with h | h
        · have hc : (z i:ℝ)+1 ≤ w i := by exact_mod_cast (show z i+1 ≤ w i by omega)
          rw [max_eq_right (by linarith)]
          linarith [ha.2.1,hb.1]
        · have hc : (w i:ℝ)+1 ≤ z i := by exact_mod_cast (show w i+1 ≤ z i by omega)
          rw [max_eq_left (by linarith)]
          linarith [hb.2.1,ha.1]
  · intro hx
    have claim (i : Fin n) :
        (z i : ℝ) ≤ x i ∧ x i ≤ (z i:ℝ)+1 ∧ (i ∈ s → x i = z i) ∧
        (w i : ℝ) ≤ x i ∧ x i ≤ (w i:ℝ)+1 ∧ (i ∈ t → x i = w i) := by
      have h := hx i
      simp only [Int.cast_max, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h
      obtain ⟨hzlo,hzhi,hzp⟩ := hz i
      obtain ⟨hwlo,hwhi,hwp⟩ := hw i
      have hm : max (z i:ℝ) (w i:ℝ) ≤ v i := max_le hzlo hwlo
      by_cases he : z i = w i
      · simpa [he] using
          (show (w i:ℝ) ≤ x i ∧ x i ≤ (w i:ℝ)+1 ∧ (i ∈ s → x i = w i) ∧
            (w i:ℝ) ≤ x i ∧ x i ≤ (w i:ℝ)+1 ∧ (i ∈ t → x i = w i) from by
              simp only [he,max_self] at h
              exact ⟨h.1,h.2.1,fun hi => h.2.2 (Or.inl (Or.inl hi)),
                     h.1,h.2.1,fun hi => h.2.2 (Or.inl (Or.inr hi))⟩)
      · rw [h.2.2 (Or.inr he)]
        exact ⟨le_max_left _ _,hm.trans hzhi,fun hi => le_antisymm (le_trans hm (hzp hi).le)
                (le_max_left _ _), le_max_right _ _,hm.trans hwhi,
                fun hi => le_antisymm (le_trans hm (hwp hi).le) (le_max_right _ _)⟩
    exact ⟨fun i => ⟨(claim i).1,(claim i).2.1,(claim i).2.2.1⟩, fun i => (claim i).2.2.2⟩

/-- If the entire elementary ridge is in a face, the transverse integer intervals
are equal and both remaining corner coordinates differ from the ridge by at most one. -/
theorem corner_of_ridge_subset {n : ℕ} {a z : Fin n → ℤ} {i j k : Fin n}
    (h : cubicalFace a {i,j} ⊆ lowerFace z k) :
    (∀ l, z l ≤ a l ∧ a l ≤ z l+1) ∧
    (∀ l, l ≠ i → l ≠ j → z l = a l) ∧ z k = a k := by
  have ha := h (corner_mem_cubicalFace a {i,j})
  have hb (l : Fin n) : z l ≤ a l ∧ a l ≤ z l+1 := by
    obtain ⟨h1,h2,_⟩ := ha l
    dsimp only at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  refine ⟨hb, ?_, ?_⟩
  · intro l hli hlj
    let b (t : Fin n) : ℝ := (a t : ℝ) + (if t = l then 1 else 0)
    have hmem : b ∈ cubicalFace a {i,j} := by
      intro t
      by_cases he : t = l
      · subst t; simp [b, hli, hlj]
      · simp [b,he]
    have htop := (h hmem l).2.1
    have hza : a l ≤ z l := by simpa [b] using htop
    exact le_antisymm (hb l).1 hza
  · have he : (a k:ℝ) = z k := (ha k).2.2 (Finset.mem_singleton_self _)
    exact_mod_cast he.symm

theorem orientation_of_ridge_subset {n : ℕ} {a z : Fin n → ℤ} {i j k : Fin n}
    (h : cubicalFace a {i,j} ⊆ lowerFace z k) : k=i ∨ k=j := by
  by_contra! hk
  let v (t : Fin n) : ℝ := (a t:ℝ)+(if t=k then 1 else 0)
  have hv : v ∈ cubicalFace a {i,j} := by
    intro t
    by_cases he : t=k
    · subst t; simp [v,hk.1,hk.2]
    · simp [v,he]
  have h1 := (h hv k).2.2 (Finset.mem_singleton_self _)
  have h2 := (corner_of_ridge_subset h).2.2
  simp [v,h2] at h1

/-- For different orientations, outside coordinates agree and the two oriented
coordinate differences have opposite prescribed signs. -/
theorem mixed_facet_corner_difference {n : ℕ} {a z w : Fin n → ℤ} {i j k l : Fin n}
    (hkl : k ≠ l) (hz : cubicalFace a {i,j} ⊆ lowerFace z k)
    (hw : cubicalFace a {i,j} ⊆ lowerFace w l) :
    (∀ t, t≠k → t≠l → z t=w t) ∧
      (z k-w k = 0 ∨ z k-w k = 1) ∧ (z l-w l = 0 ∨ z l-w l = -1) := by
  obtain ⟨bz,ez,hzk⟩ := corner_of_ridge_subset hz
  obtain ⟨bw,ew,hwl⟩ := corner_of_ridge_subset hw
  have hki := orientation_of_ridge_subset hz
  have hli := orientation_of_ridge_subset hw
  refine ⟨?_,by have := bw k; omega,by have := bz l; omega⟩
  intro t htk htl
  have hti : t≠i := by rcases hki with h|h <;> rcases hli with g|g <;> grind
  have htj : t≠j := by rcases hki with h|h <;> rcases hli with g|g <;> grind
  exact (ez t hti htj).trans (ew t hti htj).symm

/-- Distinct co-oriented faces on a common ridge differ by one unit in one
transverse coordinate. -/
theorem cooriented_facet_corner_difference {n : ℕ} {a z w : Fin n → ℤ} {i j k : Fin n}
    (hij : i≠j) (hne : z≠w) (hz : cubicalFace a {i,j} ⊆ lowerFace z k)
    (hw : cubicalFace a {i,j} ⊆ lowerFace w k) :
    ∃ t, t≠k ∧ (∀ b, b≠t → z b=w b) ∧ (z t-w t = 1 ∨ z t-w t = -1) := by
  obtain ⟨bz,ez,hzk⟩ := corner_of_ridge_subset hz
  obtain ⟨bw,ew,hwk⟩ := corner_of_ridge_subset hw
  have hk : z k = w k := hzk.trans hwk.symm
  have same (b : Fin n) (hb : b≠i) (hc : b≠j) := (ez b hb hc).trans (ew b hb hc).symm
  have finish (t : Fin n) (ht : t≠k) (he : ∀ b, b≠t → z b=w b) :
      t≠k ∧ (∀ b, b≠t → z b=w b) ∧ (z t-w t = 1 ∨ z t-w t = -1) := by
    have hd : z t ≠ w t := by
      intro eq; apply hne; funext b; by_cases hb : b=t
      · simpa [hb] using eq
      · exact he b hb
    exact ⟨ht,he,by have := bz t; have := bw t; omega⟩
  rcases orientation_of_ridge_subset hz with rfl | rfl
  · refine ⟨j,finish _ hij.symm (fun b hb => ?_)⟩
    by_cases h : b=k
    · simpa [h] using hk
    · exact same b h hb
  · refine ⟨i,finish _ hij (fun b hb => ?_)⟩
    by_cases h : b=k
    · simpa [h] using hk
    · exact same b hb h

theorem nu_le_one_of_two_coordinates {n : ℕ} {c : Fin n → ℤ} {i j : Fin n}
    (hij : i ≠ j) (hzero : ∀ k, k ≠ i → k ≠ j → c k = 0)
    (hi : |c i| ≤ 1) (hj : |c j| ≤ 1) : nu c ≤ 1 := by
  classical
  have pairSum (f : ℤ → ℤ) (hf : f 0 = 0) : (∑ k, f (c k)) = f (c i)+f (c j) := by
    calc (∑ k, f (c k)) = ∑ k ∈ ({i,j} : Finset _), f (c k) := by
           symm
           apply Finset.sum_subset (Finset.subset_univ _)
           intro k _ hk
           simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
           rw [hzero k hk.1 hk.2, hf]
         _ = _ := by simp [hij]
  unfold nu
  have hsum : (∑ k, c k) = c i+c j := pairSum (fun x => x) rfl
  rw [pairSum (fun x => max x 0) (by simp), hsum]
  rw [abs_le] at hi hj
  omega

/-- The two faces need only share a whole unit ridge. This includes every
co-oriented or transversely oriented facet contact on the stepped surface. -/
theorem nu_le_one_of_common_ridge {n : ℕ} {z w a : Fin n → ℤ} {i j k l : Fin n}
    (hij : i ≠ j) (hz : cubicalFace a {i,j} ⊆ lowerFace z k)
    (hw : cubicalFace a {i,j} ⊆ lowerFace w l) : nu (z-w) ≤ 1 := by
  obtain ⟨bz,ez,_⟩ := corner_of_ridge_subset hz
  obtain ⟨bw,ew,_⟩ := corner_of_ridge_subset hw
  have bound (u : Fin n) : |(z-w) u| ≤ 1 := by
    change |z u-w u| ≤ 1
    have := bz u
    have := bw u
    rw [abs_le]
    omega
  exact nu_le_one_of_two_coordinates hij (fun u h1 h2 => by
    simp [ez u h1 h2, ew u h1 h2]) (bound i) (bound j)

#print axioms cubicalFace_inter
#print axioms corner_of_ridge_subset
#print axioms nu_le_one_of_common_ridge
#print axioms mixed_facet_corner_difference
#print axioms cooriented_facet_corner_difference
end RauzyNonball.Geometry
