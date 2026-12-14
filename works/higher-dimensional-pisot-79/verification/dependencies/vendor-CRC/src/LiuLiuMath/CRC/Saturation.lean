import LiuLiuMath.CRC.GroupRing

/-!
# Integral saturation of powers of the augmentation ideal

Project away one coordinate. The difference is divisible by X(u)-1,
and its divided difference lowers the filtration by at most one.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC

variable {L : Type*} [AddCommGroup L]

theorem push_depth (p : L →+ L) (n : ℕ) (x : Laurent L)
    (hx : x ∈ augmentation L ^ n) : push p x ∈ augmentation L ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Ideal.smul_eq_mul] at hx
    rw [pow_succ']
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_mul ((aug_push p a).trans ha : push p a ∈ augmentation L) (ih b hb)
    · intro a b ha hb
      rw [map_add]
      exact Submodule.add_mem _ ha hb

theorem X_diff_int (v u : L) (k : ℤ) :
    X u - 1 ∣ X (v + k • u) - X v := by
  have hn (n : ℕ) : X u - 1 ∣ X (n • u) - 1 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, X_add, show X (n • u)*X u - 1 =
        X (n • u)*(X u-1) + (X (n • u) - 1) by ring]
      exact dvd_add (dvd_mul_left _ _) ih
  have h : X u - 1 ∣ X (k • u) - 1 := by
    rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
    · simpa using hn n
    · rw [neg_smul, Nat.cast_smul_eq_nsmul]
      have h₁ := dvd_mul_of_dvd_right (hn n) (X (-(n • u)))
      rw [mul_sub, mul_one, ← X_add, neg_add_cancel, X_zero] at h₁
      simpa only [neg_sub] using (dvd_neg.mpr h₁)
  rw [X_add]
  simpa only [mul_sub, mul_one] using dvd_mul_of_dvd_right h (X v)

def killCoord (u : L) (f : L →ₗ[ℤ] ℤ) : L →+ L :=
  (LinearMap.id - f.smulRight u : L →ₗ[ℤ] L).toAddMonoidHom

lemma diff_dvd (u : L) (f : L →ₗ[ℤ] ℤ) (x : Laurent L) :
    X u - 1 ∣ x - push (killCoord u f) x := by
  induction x using laurent_induction with
  | monomial v =>
    rw [push_X]
    have h := X_diff_int (v - f v • u) u (f v)
    rw [sub_add_cancel] at h
    exact h
  | add a b ha hb => rw [map_add, add_sub_add_comm]; exact dvd_add ha hb
  | smul k a ha =>
    rw [map_zsmul, ← smul_sub, zsmul_eq_mul]
    exact dvd_mul_of_dvd_right ha _

theorem difference_depth (u : L) (f : L →ₗ[ℤ] ℤ) (n : ℕ) (x : Laurent L)
    (hx : x ∈ augmentation L ^ (n+1)) :
    ∃ y ∈ augmentation L ^ n, x - push (killCoord u f) x = (X u - 1) * y := by
  let p := killCoord u f
  induction n generalizing x with
  | zero =>
    obtain ⟨y, hy⟩ := diff_dvd u f x
    exact ⟨y, by simp, hy⟩
  | succ n ih =>
    rw [pow_succ', ← Ideal.smul_eq_mul] at hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨s, hs⟩ := diff_dvd u f a
      obtain ⟨t, ht, he⟩ := ih b hb
      have hp : push p a ∈ augmentation L := (aug_push p a).trans ha
      refine ⟨s*b + push p a*t, ?_, ?_⟩
      · apply Submodule.add_mem _ (Ideal.mul_mem_left _ _ hb)
        rw [pow_succ']
        exact Ideal.mul_mem_mul hp ht
      · rw [smul_eq_mul, map_mul]
        change a - push p a = _ at hs
        change b - push p b = _ at he
        change a * b - push p a * push p b = _
        calc
          _ = (a - push p a)*b + push p a*(b - push p b) := by ring
          _ = _ := by rw [hs, he]; ring
    · rintro a b ⟨s, hs, es⟩ ⟨t, ht, et⟩
      exact ⟨s+t, Submodule.add_mem _ hs ht, by rw [map_add, add_sub_add_comm, es, et, mul_add]⟩

variable {ι : Type*}

def erase (b : Module.Basis ι ℤ L) (s : Finset ι) : L →+ L :=
  (LinearMap.id - ∑ i ∈ s, (b.coord i).smulRight (b i) : L →ₗ[ℤ] L).toAddMonoidHom

lemma erase_apply (b : Module.Basis ι ℤ L) (s : Finset ι) (v : L) :
    erase b s v = v - ∑ i ∈ s, (b.repr v i) • b i := by
  simp [erase, LinearMap.sum_apply, Module.Basis.coord_apply]

lemma erase_insert (b : Module.Basis ι ℤ L) [DecidableEq ι]
    (i : ι) (s : Finset ι) (hi : i ∉ s) :
    erase b (insert i s) = (killCoord (b i) (b.coord i)).comp (erase b s) := by
  ext v
  rw [AddMonoidHom.comp_apply]
  change _ = erase b s v - (b.coord i) (erase b s v) • b i
  have hc : (b.coord i) (erase b s v) = b.repr v i := by
    rw [erase_apply, map_sub, map_sum]
    have hz : ∑ j ∈ s, (b.coord i) (b.repr v j • b j) = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hn : j ≠ i := by rintro rfl; exact hi hj
      rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self_apply, ite_eq_right hn, smul_zero]
    rw [hz, sub_zero, Module.Basis.coord_apply]
  rw [hc, erase_apply, erase_apply, Finset.sum_insert hi, add_comm, ← sub_sub]

/-- Saturation works even when k shares all its prime factors with the rank. -/
theorem saturation [IsDomain (Laurent L)] [Fintype ι] (b : Module.Basis ι ℤ L)
    (n k : ℕ) (x : Laurent L) (hk : 0 < k)
    (hx : (k : Laurent L)*x ∈ augmentation L ^ n) : x ∈ augmentation L ^ n := by
  classical
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    have he : aug L x = 0 := by
      have h₀ := Ideal.pow_le_self (Nat.succ_ne_zero n) hx
      change aug L ((k : Laurent L)*x) = 0 at h₀
      rw [map_mul, map_natCast] at h₀
      exact (mul_eq_zero.mp h₀).resolve_left (Int.natCast_ne_zero.mpr hk.ne')
    have step (i : ι) (y : Laurent L)
        (hy : (k : Laurent L)*y ∈ augmentation L ^ (n+1)) :
        y - push (killCoord (b i) (b.coord i)) y ∈ augmentation L ^ (n+1) := by
      obtain ⟨z,hz⟩ := diff_dvd (b i) (b.coord i) y
      obtain ⟨w,hw,hw'⟩ := difference_depth (b i) (b.coord i) n _ hy
      have hq : X (b i) - 1 ≠ 0 := sub_ne_zero.mpr (fun h =>
        b.ne_zero i (X_injective (h.trans X_zero.symm)))
      rw [map_mul, map_natCast, ← mul_sub, hz, mul_left_comm] at hw'
      have hkw := mul_left_cancel₀ hq hw'
      rw [hz, pow_succ']
      exact Ideal.mul_mem_mul (show X (b i) - 1 ∈ augmentation L by
        change aug L _ = 0; simp) (ih z (hkw.symm ▸ hw))
    have hs (s : Finset ι) : x - push (erase b s) x ∈ augmentation L ^ (n+1) := by
      induction s using Finset.induction_on with
      | empty =>
        have h : erase b ∅ = AddMonoidHom.id L := by ext v; simp [erase_apply]
        rw [h, push_id, sub_self]; exact Submodule.zero_mem _
      | @insert i s hi hs =>
        have ht := push_depth (erase b s) _ _ hx
        rw [map_mul, map_natCast] at ht
        have hadd := Submodule.add_mem _ hs (step i _ ht)
        rwa [sub_add_sub_cancel, ← push_comp, ← erase_insert b i s hi] at hadd
    have hz : erase b Finset.univ = 0 := by ext v; simp [erase_apply, b.sum_repr]
    have h := hs Finset.univ
    rwa [hz, push_zero, he, Int.cast_zero, sub_zero] at h

lemma cancel_aug [IsDomain (Laurent L)] [Module.Finite ℤ L] [Module.Free ℤ L]
    (n k : ℕ) (x : Laurent L) (hk : 0 < k) (h : (k : Laurent L)*x ∈ augmentation L ^ n) :
    x ∈ augmentation L ^ n := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  have : Finite (Module.Free.ChooseBasisIndex ℤ L) := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite (Module.Free.ChooseBasisIndex ℤ L)
  exact saturation b n k x hk h

end LiuLiuMath.CRC
