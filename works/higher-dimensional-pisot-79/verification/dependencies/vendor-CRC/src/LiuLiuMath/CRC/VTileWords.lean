import LiuLiuMath.CRC.VTileBase

/-! # Reading symbolic words at physical vertices -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

lemma reads_head {p : S.hull} {u : ℝ} {a : A} {w : List A}
    (h : S.Reads (S.At v) p u (a :: w)) : S.At v p u a := by
  simpa only [total,add_zero] using h [] w a rfl

lemma reads_tail {p : S.hull} {u : ℝ} {a : A} {w : List A}
    (h : S.Reads (S.At v) p u (a :: w)) : S.Reads (S.At v) p (u + S.ℓ a) w := by
  intro l r b e
  have hw := h (a :: l) r b (by rw [e]; rfl)
  rwa [total,← add_assoc] at hw

lemma reads_symbolic (hv : S.Physical v) {p : S.hull} {u : ℝ} {x : Subshift S.σ}
    {w : List A} (hx : v u p = S.origin x) (h : S.Reads (S.At v) p u w) :
    (symbolic S.σ).Reads x w := by
  induction w generalizing x u with
  | nil => trivial
  | cons a w ih =>
    obtain ⟨z,hz,ha⟩ := reads_head h
    have e := origin_injective S (hx.symm.trans hz)
    subst z
    refine ⟨ha,ih (u := u + S.ℓ a) ?_ (reads_tail h)⟩
    rw [add_comm,v.map_add,hx,← ha,step hv]

lemma move_word (hv : S.Physical v) {x : Subshift S.σ} {w : List A}
    (h : (symbolic S.σ).Reads x w) :
    v (total S.ℓ w) (S.origin x) = S.origin ((symbolic S.σ).shift^[w.length] x) := by
  induction w generalizing x with
  | nil => exact v.map_zero_apply _
  | cons a w ih =>
    have ha : x.val 0 = a := h.1
    rw [total,add_comm,v.map_add,← ha,step hv,List.length_cons,Function.iterate_succ_apply]
    exact ih h.2

lemma reads_of_symbolic (hv : S.Physical v) {p : S.hull} {u : ℝ} {x : Subshift S.σ}
    {w : List A} (hx : v u p = S.origin x) (h : (symbolic S.σ).Reads x w) :
    S.Reads (S.At v) p u w := by
  rintro l r b rfl
  obtain ⟨hl,hr⟩ := ((symbolic S.σ).reads_append _ _ _).mp h
  exact ⟨_,by rw [add_comm,v.map_add,hx,move_word hv hl],hr.1⟩

/-- The observation time is measured from the vertex following the prefix l. -/
lemma read_arc (hv : S.Physical v) {p : S.hull} {u : ℝ} {x : Subshift S.σ}
    {l r : List A} {a : A} (hx : v u p = S.origin x)
    (h : (symbolic S.σ).Reads x (l ++ a :: r)) (s : unitInterval) :
    v (u + (total S.ℓ l + s.val * S.ℓ a)) p =
      arc (symbolic S.σ).shift S.physicalRoof ((symbolic S.σ).shift^[l.length] x) s := by
  obtain ⟨hl,hr⟩ := ((symbolic S.σ).reads_append _ _ _).mp h
  have ha : ((symbolic S.σ).shift^[l.length] x).val 0 = a := hr.1
  rw [add_comm u,v.map_add,hx,add_comm (total S.ℓ l),v.map_add,move_word hv hl,← ha]
  exact hv _ _

lemma reads_lift (hv : S.Physical v) {p : S.hull} {u : ℝ} {w : List A}
    (h : S.Reads (S.At v) p u w) (hw : w ≠ []) :
    ∃ x : Subshift S.σ, v u p = S.origin x ∧ (symbolic S.σ).Reads x w := by
  obtain ⟨a,r,rfl⟩ := List.exists_cons_of_ne_nil hw
  obtain ⟨x,hx,_⟩ := reads_head h
  exact ⟨x,hx,reads_symbolic hv hx h⟩

omit [TopologicalSpace A] [DiscreteTopology A] in
lemma read_window {x y : Subshift S.σ} {l r : List A} {a : A}
    (hx : (symbolic S.σ).Reads x (l ++ a :: r)) (hy : (symbolic S.σ).Reads y (l ++ a :: r))
    {k : ℕ} (hl : k ≤ l.length) (hr : k ≤ r.length) (j : ℤ)
    (hj : -(k:ℤ) ≤ j) (hj' : j < k) :
    ((symbolic S.σ).shift^[l.length] x).val j = ((symbolic S.σ).shift^[l.length] y).val j := by
  let i := (j + l.length).toNat
  have hi : i < (l ++ a :: r).length := by
    rw [List.length_append,List.length_cons]
    unfold i
    omega
  have he := (spells_of_reads _ _ hx i hi).trans (spells_of_reads _ _ hy i hi).symm
  rw [iterate_val,iterate_val,show j + l.length = 0 + (i:ℤ) by unfold i; omega]
  exact he

end LiuLiuMath.CRC.RealSubstitution.VTile
