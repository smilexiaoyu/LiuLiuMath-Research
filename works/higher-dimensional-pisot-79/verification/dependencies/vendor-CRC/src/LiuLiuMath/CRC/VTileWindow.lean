import LiuLiuMath.CRC.PhysicalAPI

/-! # Uniform symbolic windows and physical margins -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Suspension
variable {A : Type} {S : RealSubstitution A}

lemma length_append (S : RealSubstitution A) (l r : List A) :
    total S.ℓ (l ++ r) = total S.ℓ l + total S.ℓ r := by
  induction l with
  | nil => simp [total]
  | cons a l ih => rw [List.cons_append,total,ih,total,add_assoc]

lemma length_bound {B : ℝ} (hb : ∀ a, S.ℓ a ≤ B) (w : List A) :
    total S.ℓ w ≤ w.length * B := by
  induction w with
  | nil => simp [total]
  | cons a w ih =>
    rw [total,List.length_cons,Nat.cast_succ,add_mul,one_mul,add_comm _ B]
    exact add_le_add (hb a) ih

lemma word_cut {w : List A} {t : ℝ} (ht : 0 ≤ t) (ht' : t < total S.ℓ w) :
    ∃ l r a, w = l ++ a :: r ∧ total S.ℓ l ≤ t ∧ t < total S.ℓ l + S.ℓ a := by
  induction w generalizing t with
  | nil => exact (ht.not_gt ht').elim
  | cons a w ih =>
    rw [total] at ht'
    rcases lt_or_ge t (S.ℓ a) with h|h
    · exact ⟨[],w,a,rfl,ht,by simpa [total] using h⟩
    obtain ⟨l,r,b,he,h₁,h₂⟩ := ih (sub_nonneg.mpr h)
      (show t - S.ℓ a < total S.ℓ w by linarith)
    refine ⟨a::l,r,b,by rw [he]; rfl,?_,?_⟩ <;> rw [total] <;> linarith

/-- A physical margin leaves at least k complete tiles on each side. -/
lemma deep_cut [Finite A] (S : RealSubstitution A) (k : ℕ) :
    ∃ R : ℝ, 0 < R ∧ ∀ (w : List A) (t : ℝ), R < t → t + R < total S.ℓ w →
      ∃ l r a, ∃ s : unitInterval, w = l ++ a :: r ∧ k ≤ l.length ∧ k ≤ r.length ∧
        t = total S.ℓ l + s.val * S.ℓ a := by
  obtain ⟨M,hM⟩ := Finite.bddAbove_range S.ℓ
  let B := max M 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hb (a : A) : S.ℓ a ≤ B := (hM (mem_range_self a)).trans (le_max_left _ _)
  let R := ((k:ℝ)+1)*B
  have hR : 0 < R := mul_pos (by positivity) hB
  refine ⟨R,hR,?_⟩
  intro w t ht ht'
  obtain ⟨l,r,a,rfl,hl,hr⟩ := word_cut (hR.trans ht).le
    (show t < total S.ℓ w by linarith)
  rw [length_append,total] at ht'
  have hk (z : List A) (hz : R < total S.ℓ z + S.ℓ a) : k ≤ z.length := by
    by_contra! h
    have h' : (z.length : ℝ) ≤ k := by exact_mod_cast h.le
    have h'' := (length_bound hb z).trans (mul_le_mul_of_nonneg_right h' hB.le)
    unfold R at hz
    linarith [hb a]
  let s : unitInterval := ⟨(t - total S.ℓ l) / S.ℓ a,
    div_nonneg (sub_nonneg.mpr hl) (S.pos _).le,
    (div_le_one (S.pos _)).mpr (by linarith)⟩
  refine ⟨l,r,a,s,rfl,hk l (ht.trans hr),hk r (by linarith),?_⟩
  have hs : s.val * S.ℓ a = t - total S.ℓ l := div_mul_cancel₀ _ (S.pos _).ne'
  rw [hs]
  linarith

variable [TopologicalSpace A] [DiscreteTopology A] [Finite A]

/-- Compactness makes a common finite window suffice at all normalized heights. -/
lemma arc_window {Y : Type} [MetricSpace Y] (g : S.hull → Y) (hg : Continuous g)
    (ε : ℝ) (he : 0 < ε) :
    ∃ k : ℕ, ∀ (x y : Subshift S.σ) (s : unitInterval),
      (∀ j : ℤ, -(k:ℤ) ≤ j → j < k → x.val j = y.val j) →
      dist (g (arc (symbolic S.σ).shift S.physicalRoof x s))
        (g (arc (symbolic S.σ).shift S.physicalRoof y s)) < ε := by
  let f (x : Subshift S.σ) (s : unitInterval) := g (arc (symbolic S.σ).shift S.physicalRoof x s)
  let U (k : ℕ) : Set ((Subshift S.σ × Subshift S.σ) × unitInterval) :=
    {p | dist (f p.1.1 p.2) (f p.1.2 p.2) < ε} ∪
    ⋃ j : Set.Ico (-(k:ℤ)) k, {p | p.1.1.val j.val ≠ p.1.2.val j.val}
  have hc : Continuous (fun p : Subshift S.σ × unitInterval => f p.1 p.2) :=
    hg.comp (continuous_arc _ _)
  have ho (k : ℕ) : IsOpen (U k) := by
    refine IsOpen.union ?_ (isOpen_iUnion fun j =>
      isOpen_ne_fun ((coord j.val).comp (continuous_fst.comp continuous_fst))
        ((coord j.val).comp (continuous_snd.comp continuous_fst)))
    exact isOpen_lt ((hc.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).dist
      (hc.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))) continuous_const
  have cover : univ ⊆ ⋃ k, U k := by
    rintro ⟨⟨x,y⟩,s⟩ -
    apply mem_iUnion.mpr
    by_cases h : x = y
    · subst y
      exact ⟨0,Or.inl (by change dist (f x s) (f x s) < ε; rwa [dist_self])⟩
    have hn : ¬ ∀ j, x.val j = y.val j := fun e => h (Subtype.ext (funext e))
    obtain ⟨j,hj⟩ := not_forall.mp hn
    exact ⟨j.natAbs+1,Or.inr (mem_iUnion.mpr ⟨⟨j,by constructor <;> omega⟩,hj⟩)⟩
  have mono : Monotone U := by
    intro k m h p hp
    rcases hp with e|e
    · exact Or.inl e
    obtain ⟨⟨j,hj,hj'⟩,hne⟩ := mem_iUnion.mp e
    exact Or.inr (mem_iUnion.mpr ⟨⟨j,by constructor <;> omega⟩,hne⟩)
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover U ho cover mono.directed_le
  refine ⟨k,fun x y s h => ?_⟩
  rcases hk (mem_univ ((x,y),s)) with e|e
  · exact e
  obtain ⟨j,hj⟩ := mem_iUnion.mp e
  exact (hj (h j.val j.property.1 j.property.2)).elim

end LiuLiuMath.CRC.RealSubstitution.VTile
