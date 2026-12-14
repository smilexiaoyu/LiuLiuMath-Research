import LiuLiuMath.CRC.RecognizeWords

/-! # Existence of a parent

Extend a legal superword at one level lower to a point of the shift. Translating
that point gives an exact match on the chosen window. The image of the compact
space of phases and parents is closed, so it contains the entire limit sequence.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine.Recognize

open Filter Topology Set

variable {A : Type*} {σ : A → List A} {q : ℕ}

/-- A legal word extends in both directions, with its first letter at site zero. -/
theorem realize (len : ∀ a, (σ a).length = q) (hq : 1 < q) (hp : Positive σ)
    {w : List A} (hw : Legal σ w) : ∃ x : X σ, Spells x.val 0 w := by
  have prim : Primitive σ := ⟨1, by rw [block_one]; exact hp⟩
  have grow : Growing σ := by
    intro a k
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [block_length len]
    exact hn.trans (Nat.lt_pow_self hq).le
  have inside := interior_of_primitive prim grow
  have hn : ∀ n a, blockWord σ n a ≠ [] := by
    intro n a he
    have hlen := block_length len n a
    rw [he, List.length_nil] at hlen
    exact (pow_pos (show 0 < q by omega) n).ne hlen
  let step (v : {u // Legal σ u}) : {u // Legal σ u} :=
    let h := extend_word inside hn v.val v.property
    ⟨h.choose :: (v.val ++ [h.choose_spec.choose]), h.choose_spec.choose_spec⟩
  let s (n : ℕ) := step^[n] ⟨w,hw⟩
  have hs (n : ℕ) : ∃ a b, (s (n+1)).val = a :: ((s n).val ++ [b]) := by
    unfold s
    rw [Function.iterate_succ_apply']
    exact ⟨_,_,rfl⟩
  exact extend_point (fun n => (s n).val) rfl hs (fun n => (s n).property)

theorem point_exists [Nonempty A] (len : ∀ a, (σ a).length = q) (hq : 1 < q)
    (hp : Positive σ) : Nonempty (X σ) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  have hl : Legal σ [a] := ⟨0,a,[],[],rfl⟩
  obtain ⟨x,_⟩ := realize len hq hp hl
  exact ⟨x⟩

/-- The full sequence obtained from one phase and a legal parent. -/
def code (len : ∀ a, (σ a).length = q) (hq : 1 < q) (p : Fin q × X σ) : ℤ → A :=
  assemble len (by omega) p.1.val p.2.val

lemma code_tiled (len : ∀ a, (σ a).length = q) (hq : 1 < q) (p : Fin q × X σ) :
    Tiled σ q (code len hq p) p.2.val p.1.val :=
  assemble_tiled len (by omega) _ _

/-- No a priori global alignment of the windows is required. -/
lemma approximate (len : ∀ a, (σ a).length = q) (hq : 1 < q) (hp : Positive σ)
    (x : X σ) (r : ℕ) :
    ∃ p : Fin q × X σ, ∀ j : ℤ, j.natAbs ≤ r → code len hq p j = x.val j := by
  let w := List.ofFn fun i : Fin (2*r+2) => x.val (-(r:ℤ)+i.val)
  have hw : Spells x.val (-(r:ℤ)) w := by
    intro i hi
    simp only [w, List.getElem_ofFn]
  obtain ⟨m,b,u,v,he⟩ := x.property _ _ hw
  cases m with
  | zero =>
    have hl := congrArg List.length he
    simp only [blockWord, List.length_singleton, List.length_append, w, List.length_ofFn] at hl
    omega
  | succ n =>
    rw [block_add σ n 1 b, block_one] at he
    have hl : Legal σ (blockWord σ n b) := ⟨n,b,[],[],by simp⟩
    obtain ⟨y,hy⟩ := realize len hq hp hl
    let t : ℤ := u.length + (r : ℤ)
    let k := t / q
    have hq' : 0 < q := by omega
    let p := (offset hq' t, shift k y)
    have hs : Spells p.2.val (-k) (blockWord σ n b) := by
      intro i hi
      change y.val (k + (-k + i)) = _
      rw [← add_assoc, add_neg_cancel]
      exact hy i hi
    have hbig := (code_tiled len hq p).expand len hs
    rw [he] at hbig
    have hsmall := spells_part hbig
    have hstart : -k * q - (p.1.val : ℤ) + u.length = -(r:ℤ) := by
      have ht : t = k * q + p.1.val := locate hq' t
      rw [neg_mul]
      change (u.length : ℤ) + r = _ at ht
      omega
    rw [hstart] at hsmall
    refine ⟨p, fun j hj => ?_⟩
    let i := ((r : ℤ) + j).toNat
    have hi : i < w.length := by simp only [w, List.length_ofFn]; unfold i; omega
    have hj' : -(r:ℤ) + i = j := by unfold i; omega
    simpa only [hj'] using (hsmall i hi).trans (hw i hi).symm

variable [TopologicalSpace A] [DiscreteTopology A]

lemma continuous_code (len : ∀ a, (σ a).length = q) (hq : 1 < q) :
    Continuous (code len hq) := by
  apply continuous_prod_of_discrete_left.mpr
  intro d
  apply continuous_pi
  intro j
  have hc : Continuous (letter len (offset (show 0 < q by omega) (j+d.val))) :=
    continuous_of_discreteTopology
  exact hc.comp ((continuous_apply ((j+(d.val : ℤ)) / q)).comp continuous_subtype_val)

/-- Every legal point is in the image of one substitution with a phase. -/
theorem code_exists [Finite A] (len : ∀ a, (σ a).length = q) (hq : 1 < q)
    (hp : Positive σ) (x : X σ) : ∃ p : Fin q × X σ, code len hq p = x.val := by
  let _ := compact_shift σ
  choose p h using approximate len hq hp x
  have ht : Tendsto (fun r => code len hq (p r)) atTop (𝓝 x.val) := by
    apply tendsto_pi_nhds.mpr
    intro j
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop j.natAbs] with r hr
    exact (h r j hr).symm
  have hc := (isCompact_range (continuous_code len hq)).isClosed
  exact hc.mem_of_tendsto ht (Eventually.of_forall fun r => mem_range_self (p r))

end LiuLiuMath.CRC.Nine.Recognize

