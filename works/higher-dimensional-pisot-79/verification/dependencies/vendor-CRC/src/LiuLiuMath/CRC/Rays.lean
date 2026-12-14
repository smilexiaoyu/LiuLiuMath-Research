import LiuLiuMath.CRC.Patches

/-!
# Completing finite patches to rays

A patch may be truncated where the complete packet already has value
one in every colour. The boundary retains only its starting points.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Tiles
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] {c : ℕ}
  (S : Tiles L T A)

def value (P : Patch L A c) (t : T) : ℤ :=
  ∑ i, (S.row (P i).1 (P i).2).2 t

def ray (P : Patch L A c) (r : ℝ) : Chain L T :=
  (∑ i, X (P i).1, fun t => if S.D.time t < r then S.value P t else 1)

lemma weight (P : Patch L A c) (r : ℝ) : aug L (S.ray P r).1 = c := by
  simp [ray,map_sum]

lemma full (P : Patch L A c) (r : ℝ) : S.D.Ends (S.ray P r).2 1 := by
  obtain ⟨a,ha⟩ := (Set.finite_range (fun i => S.D.len (P i).1)).bddBelow
  refine ⟨⟨min a r, ?_⟩,⟨r,?_⟩⟩
  · intro t ht
    obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
    simp only [ray, ite_eq_left h₂, value]
    exact Finset.sum_eq_zero fun i _ =>
      S.row_support _ _ _ (Or.inl (h₁.trans_le (ha (Set.mem_range_self i))))
  · intro t ht
    exact ite_eq_right (not_lt.mpr ht)

lemma shift_ray (u : L) (P : Patch L A c) (r : ℝ) :
    X u • S.ray P r = S.ray (slide u P) (S.D.len u + r) := by
  refine Prod.ext ?_ ?_
  · change X u * (∑ i, X (P i).1) = ∑ i, X (u+(P i).1)
    simp only [Finset.mul_sum,X_add]
  · funext t
    have hv : S.value P ((-u) +ᵥ t) = S.value (slide u P) t := by
      refine Finset.sum_congr rfl ?_
      intro i _
      change (S.row (P i).1 (P i).2).2 ((-u) +ᵥ t) = (S.row (u + (P i).1) (P i).2).2 t
      simp only [row, X_add, mul_smul, Prod.smul_snd, X_act]
    rw [Prod.smul_snd, X_act]
    simp only [ray,hv,S.D.move,map_neg]
    simp only [show -S.D.len u + S.D.time t < r ↔ S.D.time t < S.D.len u + r by
      constructor <;> intro h <;> linarith]

lemma expand_ray (P : Patch L A c) (r : ℝ) :
    S.F (S.ray P r) = S.ray (S.expand P) (S.ρ * r) := by
  refine Prod.ext ?_ ?_
  · change push S.B (∑ i, X (P i).1) = ∑ i, X (S.B (P i).1)
    simp only [map_sum,push_X]
  · funext t
    have hv : S.value P (S.down t) = S.value (S.expand P) t := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg (fun z : Chain L T => z.2 t) (S.grow_row (P i).1 (P i).2)
    change (S.ray P r).2 (S.down t) = _
    simp only [ray,hv]
    have ht : S.D.time (S.down t) < r ↔ S.D.time t < S.ρ * r := by
      rw [← mul_lt_mul_iff_right₀ S.positive, S.reduce]
    simp only [ht]

/-- Every observation between the old cutoff and the common cut has
total one, allowing a different contributing row at every point. -/
def FullTo (P : Patch L A c) (r z : ℝ) : Prop :=
  r ≤ z ∧ ∀ t, r ≤ S.D.time t → S.D.time t < z → S.value P t = 1

lemma recut (P : Patch L A c) {r z : ℝ} (h : S.FullTo P r z) :
    S.ray P r = S.ray P z := by
  refine Prod.ext rfl ?_
  funext t
  simp only [ray]
  by_cases ht : S.D.time t < r
  · rw [ite_eq_left ht,ite_eq_left (ht.trans_le h.1)]
  rw [ite_eq_right ht]
  split
  · exact (h.2 t (le_of_not_gt ht) (by assumption)).symm
  · rfl

end LiuLiuMath.CRC.Tiles
