import LiuLiuMath.CRC.PhysicalAPI

/-! # An atlas without a prescribed substitution action -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open Suspension Set Filter Topology
variable {A B : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B]
    {S : RealSubstitution A} {v : Flow ℝ S.hull}


structure Atlas (S : RealSubstitution A) (v : Flow ℝ S.hull) : Prop where
  center : ∀ x, ∃ u a, S.At v x u a ∧ u ≤ 0 ∧ 0 < u + S.ℓ a
  realizes : ∀ a, ∃ x, S.At v x 0 a
  next : ∀ {x u a}, S.At v x u a → ∃ b, S.At v x (u + S.ℓ a) b
  unique : ∀ {x u w a b t}, S.At v x u a → S.At v x w b →
    t ∈ Ico u (u + S.ℓ a) → t ∈ Ico w (w + S.ℓ b) → u = w ∧ a = b
  lattice : ∀ {x u w a b}, S.At v x u a → S.At v x w b → u - w ∈ S.lattice
  localMatch : ∀ {x u a}, S.At v x u a → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ y in 𝓝 x, ∃ w, S.At v y w a ∧ |w-u| < ε
  ext : ∀ x y, (∀ t a, S.At v x t a → S.At v y t a) → x=y
  minimal : ∀ x, DenseRange (fun t => v t x)
  metric : ∀ {Y : Type} [MetricSpace Y] (g : S.hull → Y), Continuous g →
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧ ∀ x y u w' w t,
      S.Reads (S.At v) x u w → S.Reads (S.At v) y w' w → R < t → t + R < total S.ℓ w →
      dist (g (v (u+t) x)) (g (v (w'+t) y)) < ε

lemma At.moved {x u a} (h : S.At v x u a) (t : ℝ) : S.At v (v t x) (u-t) a := by
  obtain ⟨z,e,hz⟩ := h
  exact ⟨z,by rw [← v.map_add,sub_add_cancel,e],hz⟩

lemma Atlas.covers (H : S.Atlas v) (x : S.hull) (t : ℝ) :
    ∃ u a, S.At v x u a ∧ u ≤ t ∧ t < u+S.ℓ a := by
  obtain ⟨u,a,h,l,r⟩ := H.center (v t x)
  have h' := h.moved (-t)
  rw [← v.map_add,neg_add_cancel,v.map_zero_apply] at h'
  exact ⟨_,a,h',by linarith,by linarith⟩

lemma Atlas.same (H : S.Atlas v) {x u a b} (ha : S.At v x u a) (hb : S.At v x u b) :
    a = b :=
  (H.unique ha hb (t := u) ⟨le_rfl,lt_add_of_pos_right _ (S.pos _)⟩
    ⟨le_rfl,lt_add_of_pos_right _ (S.pos _)⟩).2

lemma read_front {x t a l} (h : S.Reads (S.At v) x t (a :: l)) : S.At v x t a := by
  simpa only [total,add_zero] using h [] l a rfl

lemma read_tail {x t a l} (h : S.Reads (S.At v) x t (a :: l)) :
    S.Reads (S.At v) x (t + S.ℓ a) l := by
  intro p q b e
  simpa only [total,add_assoc] using h (a::p) q b (by rw [List.cons_append,e])

lemma read_cross {x t u w} (h : S.Reads (S.At v) x u w)
    (hl : u ≤ t) (hr : t < u + total S.ℓ w) :
    ∃ z b, S.At v x z b ∧ t ∈ Ico z (z + S.ℓ b) ∧ b ∈ w := by
  induction w generalizing u with
  | nil => simp only [total,add_zero] at hr; exact (not_lt.mpr hl hr).elim
  | cons a w ih =>
    by_cases e : t < u + S.ℓ a
    · exact ⟨_,a,read_front h,⟨hl,e⟩,List.mem_cons_self⟩
    rw [total,← add_assoc] at hr
    obtain ⟨z,b,k,m,hb⟩ := ih (read_tail h) (le_of_not_gt e) hr
    exact ⟨z,b,k,m,List.mem_cons_of_mem _ hb⟩

lemma Atlas.same_gap_word (H : S.Atlas v) {x t a l r} (hl : a ∉ l) (hr : a ∉ r)
    (h : S.Reads (S.At v) x t (l ++ [a])) (k : S.Reads (S.At v) x t (r ++ [a])) :
    l = r := by
  induction l generalizing t r with
  | nil =>
    cases r with
    | nil => rfl
    | cons c r => exact (hr (List.mem_cons.mpr (.inl (H.same (read_front h) (read_front k))))).elim
  | cons b l ih =>
    cases r with
    | nil => exact (hl (List.mem_cons.mpr (.inl (H.same (read_front k) (read_front h))))).elim
    | cons c r =>
      have e : b = c := H.same (read_front h) (read_front k)
      subst c
      exact congrArg (List.cons b) (ih (fun m => hl (List.mem_cons_of_mem _ m))
        (fun m => hr (List.mem_cons_of_mem _ m)) (read_tail h) (read_tail k))

end LiuLiuMath.CRC.RealSubstitution
