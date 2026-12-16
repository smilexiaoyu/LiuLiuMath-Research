import RauzyNonball.ModelCylinders
import RauzyNonball.ModelDeterminant
import RauzyNonball.ModelDynamics
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real

/-! Return-word volumes and the null set of genuinely ambiguous addresses. -/

namespace RauzyNonball.Geometry
open Set MeasureTheory Function
open scoped BigOperators ENNReal

noncomputable section
variable {n : ℕ}

private def resetSplice (a : ℕ → Bool) (k : ℕ) (b : ℕ → Bool) (t : ℕ) : Bool :=
  if t < k then a t else if t = k then false else b (t-(k+1))

private theorem address_resetSplice (hn : 0 < n) (a b : ℕ → Bool) (k : ℕ) :
    address n (resetSplice a k b) = (∑ j ∈ Finset.range k, digitTerm n a j) +
      (H n ^ (k+1)) (address n b) := by
  rw [address_split hn _ (k+1),Finset.sum_range_succ]
  have hsum : (∑ j ∈ Finset.range k, digitTerm n (resetSplice a k b) j) =
      ∑ j ∈ Finset.range k, digitTerm n a j := by
    apply Finset.sum_congr rfl; intro j hj
    simp [digitTerm,resetSplice,Finset.mem_range.mp hj]
  have htail : (fun j => resetSplice a k b (k+1+j)) = b := by
    funext j; simp [resetSplice,show ¬ k+1+j<k by omega,show k+1+j≠k by omega]
  have hz : digitTerm n (resetSplice a k b) k = 0 := by simp [digitTerm,resetSplice]
  rw [hsum,hz,add_zero,htail]

def returnMap (n j : ℕ) (x : Plane n) : Plane n :=
  (∑ i ∈ Finset.range j, (H n ^ i) (digitPoint n)) + (H n ^ (j+1)) x

theorem returnMap_address (hn : 0 < n) (j : ℕ) (a : ℕ → Bool) :
    returnMap n j (address n a) = address n (resetSplice (fun _ => true) j a) := by
  rw [address_resetSplice hn]
  simp [returnMap,digitTerm]

theorem firstReturn_decomposition {a : ℕ → Bool} (ha : Legal n a) :
    ∃ j : Fin n, a = resetSplice (fun _ => true) j.val (fun t => a (j.val+1+t)) := by
  obtain ⟨i,hi⟩ := ha 0
  simp only [zero_add] at hi
  have he : ∃ k : ℕ, a k = false := ⟨i.val, hi⟩
  let j := Nat.find he
  have hj : j < n := (Nat.find_min' he hi).trans_lt i.isLt
  refine ⟨⟨j,hj⟩,funext fun t => ?_⟩
  change a t = resetSplice _ j _ t
  by_cases h : t < j
  · simpa [resetSplice,h] using Nat.find_min he h
  · by_cases h' : t=j
    · subst t; simpa [resetSplice] using Nat.find_spec he
    · simp [resetSplice,h,h',show j+1+(t-(j+1))=t by omega]

theorem fullTile_eq_return_union (_hn : 0 < n) :
    fullTile n = ⋃ j : Fin n, returnMap n j.val '' fullTile n := by
  calc fullTile n = ⋃ j : Fin n, cylinder n (returnWord j.val) := fullTile_eq_iUnion_returnCylinders n
       _ = _ := by simp_rw [returnCylinder_eq_affine]; rfl

theorem measure_returnMap (hn : 0 < n) (μ : Measure (Plane n)) [μ.IsAddHaarMeasure]
    (j : ℕ) (s : Set (Plane n)) :
    μ (returnMap n j '' s) = ENNReal.ofReal ((rho n)^(j+1)) * μ s := by
  let c := ∑ i ∈ Finset.range j, (H n^i) (digitPoint n)
  change μ (((fun x => c+x) ∘ (H n ^ (j+1))) '' s) = _
  rw [Set.image_comp,Set.image_add_left,measure_preimage_add,μ.addHaar_image_continuousLinearMap]
  simp [map_pow, abs_pow, abs_det_H hn]

/-- If the sum of a finite measurable cover's real measures is exactly its union
measure, distinct members intersect in a null set. -/
theorem null_pair_of_finite_cover {ι X : Type*} [Fintype ι] [MeasurableSpace X]
    (μ : Measure X) (C : ι → Set X) (hc : ∀ i, MeasurableSet (C i))
    (hf : ∀ i, μ (C i) ≠ ∞) (he : μ.real (⋃ i, C i) = ∑ i, μ.real (C i))
    {i j : ι} (hij : i ≠ j) : μ (C i ∩ C j) = 0 := by
  classical
  let D (k : ι) := if k=i then C i \ C j else C k
  have hU : (⋃ k, D k) = ⋃ k, C k := by
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨k,hk⟩; use k; by_cases h : k=i
      · subst k; exact (show x ∈ C i \ C j by simpa [D] using hk).1
      · simpa [D,h] using hk
    · rintro ⟨k,hk⟩
      by_cases h : k=i
      · subst k; by_cases hj : x ∈ C j
        · exact ⟨j,by simpa [D,hij.symm] using hj⟩
        · exact ⟨i,by simpa [D] using (show x ∈ C i \ C j from ⟨hk,hj⟩)⟩
      · exact ⟨k,by simpa [D,h] using hk⟩
  have hu := measureReal_iUnion_fintype_le (μ := μ) D
  rw [hU,he] at hu
  have hrest : (∑ k ∈ Finset.univ.erase i, μ.real (D k)) =
      ∑ k ∈ Finset.univ.erase i, μ.real (C k) := by
    apply Finset.sum_congr rfl
    exact fun k hk => by simp [D,Finset.ne_of_mem_erase hk]
  rw [← Finset.sum_erase_add Finset.univ (fun k => μ.real (C k)) (Finset.mem_univ i),
      ← Finset.sum_erase_add Finset.univ (fun k => μ.real (D k)) (Finset.mem_univ i),hrest] at hu
  simp only [D,if_pos] at hu
  have hint := measureReal_sdiff_add_inter (μ := μ) (s := C i) (hc j) (hf i)
  apply (measureReal_eq_zero_iff (measure_ne_top_of_subset inter_subset_left (hf i))).mp
  linarith [measureReal_nonneg (μ := μ) (s := C i ∩ C j)]

theorem firstReturn_pair_null (hn : 0 < n) (μ : Measure (Plane n)) [μ.IsAddHaarMeasure]
    {i j : Fin n} (hij : i ≠ j) :
    μ ((returnMap n i.val '' fullTile n) ∩ (returnMap n j.val '' fullTile n)) = 0 := by
  let C (j : Fin n) := returnMap n j.val '' fullTile n
  have comp (j : Fin n) : IsCompact (C j) :=
    (isCompact_fullTile hn).image (continuous_const.add (H n ^ (j.val+1)).continuous)
  apply null_pair_of_finite_cover μ C (fun j => (comp j).isClosed.measurableSet)
    (fun j => (comp j).measure_lt_top.ne) _ hij
  rw [← fullTile_eq_return_union hn]
  have vol (j : Fin n) : μ.real (C j) = (rho n)^(j.val+1)*μ.real (fullTile n) := by
    simp [C,Measure.real,measure_returnMap hn,ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg (rho_spec hn).1.le _)]
  simp only [vol,← Finset.sum_mul]
  rw [show (∑ j : Fin n, (rho n)^(j.val+1)) = 1 from (rho_spec hn).2,one_mul]

def digitConflict (n k : ℕ) : Set (Plane n) :=
  {y | ∃ a b : ℕ → Bool, Legal n a ∧ Legal n b ∧ address n a = y ∧ address n b = y ∧ a k ≠ b k}

theorem measure_digitConflict (hn : 0 < n) (μ : Measure (Plane n)) [μ.IsAddHaarMeasure]
    (k : ℕ) : μ (digitConflict n k) = 0 := by
  classical
  let C (j : Fin n) := returnMap n j.val '' fullTile n
  let D := ⋃ i : Fin n, ⋃ j : {j : Fin n // i ≠ j}, C i ∩ C j.val
  have hD : μ D = 0 := measure_iUnion_null fun i => measure_iUnion_null fun j =>
    firstReturn_pair_null hn μ j.property
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let V := ⋃ j : Fin n, ⋃ l : Fin k, returnMap n j.val '' digitConflict n l.val
    have hV : μ V = 0 := measure_iUnion_null fun j => measure_iUnion_null fun l => by
      rw [measure_returnMap hn, ih l.val l.isLt, mul_zero]
    apply measure_mono_null (t := D ∪ V) _ (measure_union_null hD hV)
    rintro y ⟨a,b,ha,hb,haY,hbY,hne⟩
    obtain ⟨i,hi⟩ := firstReturn_decomposition ha
    obtain ⟨j,hj⟩ := firstReturn_decomposition hb
    have ret (s : ℕ → Bool) (e : Fin n)
        (he : s = resetSplice (fun _ => true) e.val (fun t => s (e.val+1+t)))
        (hy : address n s = y) :
        returnMap n e.val (address n (fun t => s (e.val+1+t))) = y :=
      ((returnMap_address hn _ _).trans (congrArg (address n) he.symm)).trans hy
    have hi' := ret a i hi haY
    have hj' := ret b j hj hbY
    by_cases he : i=j
    · subst j
      have ht : i.val < k := by
        by_contra! hle
        have h1 := congrFun hi k; have h2 := congrFun hj k
        rcases lt_or_eq_of_le hle with h | h
        · simp [resetSplice,h] at h1 h2; exact hne (h1.trans h2.symm)
        · subst k; simp [resetSplice] at h1 h2; exact hne (h1.trans h2.symm)
      have heq : address n (fun t => a (i.val+1+t)) = address n (fun t => b (i.val+1+t)) := by
        have inj (m : ℕ) : Function.Injective (H n ^ m) := by
          induction m with
          | zero => exact fun _ _ he => he
          | succ m ih => simpa [pow_succ',mul_apply_eq_comp] using (H_injective n).comp ih
        apply inj (i.val+1)
        exact add_left_cancel (hi'.trans hj'.symm)
      refine Or.inr (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨k-(i.val+1),by omega⟩,_,?_,hi'⟩⟩)
      exact ⟨_,_,ha.shift _,hb.shift _,rfl,heq.symm,by simpa [show i.val+1+(k-(i.val+1))=k by omega] using hne⟩
    · refine Or.inl (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨⟨j,he⟩,?_,?_⟩⟩)
      · exact ⟨_,⟨_,ha.shift _,rfl⟩,hi'⟩
      · exact ⟨_,⟨_,hb.shift _,rfl⟩,hj'⟩

theorem incompatible_cylinders_null (hn : 0 < n) (μ : Measure (Plane n)) [μ.IsAddHaarMeasure]
    {u v : List Bool} (hlen : u.length = v.length) (hne : u ≠ v) :
    μ (cylinder n u ∩ cylinder n v) = 0 := by
  apply measure_mono_null (t := ⋃ k, digitConflict n k) _ (measure_iUnion_null (measure_digitConflict hn μ))
  rintro y ⟨⟨a,⟨ha,hau⟩,hay⟩,⟨b,⟨hb,hbv⟩,hby⟩⟩
  have h : ∃ k, a k ≠ b k := by
    by_contra! hall
    apply hne
    apply List.ext_getElem hlen
    intro k hk hl
    exact (hau ⟨k,hk⟩).symm.trans ((hall k).trans (hbv ⟨k,hl⟩))
  obtain ⟨k,hk⟩ := h
  exact mem_iUnion.mpr ⟨k,_,_,ha,hb,hay,hby,hk⟩

#print axioms fullTile_eq_return_union
#print axioms firstReturn_pair_null
#print axioms measure_digitConflict
#print axioms incompatible_cylinders_null
end
end RauzyNonball.Geometry
