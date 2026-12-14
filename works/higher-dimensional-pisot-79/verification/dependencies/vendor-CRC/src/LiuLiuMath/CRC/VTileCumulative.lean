import LiuLiuMath.CRC.VTileBase

/-! # Signed lengths and the exact return times to the vertex section -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Suspension
variable {A : Type} {S : RealSubstitution A}

/-- Signed physical length from the vertex at index zero to the vertex at index n. -/
def cumulative (S : RealSubstitution A) (x : Subshift S.σ) (n : ℤ) : ℝ :=
  Int.inductionOn' (motive := fun _ => ℝ) n 0 0
    (fun i _ d => d + S.ℓ (x.val i)) (fun i _ d => d - S.ℓ (x.val (i-1)))

@[simp] lemma cumulative_zero (S : RealSubstitution A) (x : Subshift S.σ) :
    cumulative S x 0 = 0 := by
  unfold cumulative
  rw [Int.inductionOn'_self]

lemma cumulative_succ (S : RealSubstitution A) (x : Subshift S.σ) (n : ℤ) :
    cumulative S x (n+1) = cumulative S x n + S.ℓ (x.val n) := by
  rcases le_or_gt 0 n with hn|hn
  · unfold cumulative
    rw [Int.inductionOn'_add_one hn]
  · have hh : cumulative S x (n+1-1) = cumulative S x (n+1) - S.ℓ (x.val (n+1-1)) := by
      unfold cumulative
      rw [Int.inductionOn'_sub_one (show n+1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at hh
    exact (sub_eq_iff_eq_add.mp hh.symm)

lemma cumulative_pred (S : RealSubstitution A) (x : Subshift S.σ) (n : ℤ) :
    cumulative S x (n-1) = cumulative S x n - S.ℓ (x.val (n-1)) := by
  have h := cumulative_succ S x (n-1)
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

lemma cumulative_mono (S : RealSubstitution A) (x : Subshift S.σ) :
    StrictMono (cumulative S x) := by
  apply strictMono_int_of_lt_succ
  intro n
  rw [cumulative_succ]
  exact lt_add_of_pos_right _ (S.pos _)

lemma cumulative_mem (S : RealSubstitution A) (x : Subshift S.σ) (n : ℤ) :
    cumulative S x n ∈ S.lattice := by
  induction n using Int.induction_on with
  | zero => rw [cumulative_zero]; exact S.lattice.zero_mem
  | succ n ih =>
    rw [cumulative_succ]
    exact S.lattice.add_mem ih (S.liftLength _).property
  | pred n ih =>
    rw [cumulative_pred]
    exact S.lattice.sub_mem ih (S.liftLength _).property

lemma exists_index [Finite A] (S : RealSubstitution A) (x : Subshift S.σ) (t : ℝ) :
    ∃ n : ℤ, t ∈ Ico (cumulative S x n) (cumulative S x n + S.ℓ (x.val n)) := by
  let : Nonempty A := ⟨x.val 0⟩
  obtain ⟨a,ha⟩ := Finite.exists_min S.ℓ
  have hm : Monotone (fun i : ℤ => cumulative S x i - (i:ℝ) * S.ℓ a) := by
    apply monotone_int_of_le_succ
    intro i
    rw [cumulative_succ,Int.cast_add,Int.cast_one,add_mul,one_mul]
    linarith [ha (x.val i)]
  obtain ⟨k,hk⟩ := exists_nat_gt (|t| / S.ℓ a)
  have h := (div_lt_iff₀ (S.pos a)).mp hk
  have hl := hm (show -(k:ℤ) ≤ 0 by omega)
  have hr := hm (show 0 ≤ (k:ℤ) by omega)
  simp only [Int.cast_neg,Int.cast_natCast,cumulative_zero,Int.cast_zero,zero_mul] at hl hr
  have hb : ∃ b : ℤ, ∀ z, cumulative S x z ≤ t → z ≤ b := by
    refine ⟨k,fun z hz => (cumulative_mono S x).le_iff_le.mp ?_⟩
    linarith [le_abs_self t]
  have he : ∃ z, cumulative S x z ≤ t := ⟨-(k:ℤ),by linarith [neg_le_abs t]⟩
  obtain ⟨n,hn,hn'⟩ := Int.exists_greatest_of_bdd hb he
  refine ⟨n,hn,?_⟩
  rw [← cumulative_succ]
  exact lt_of_not_ge fun e => (show n < n+1 by omega).not_ge (hn' _ e)

lemma translate_zero (x : Subshift S.σ) : translate x 0 = x := by
  apply Subtype.ext
  funext j
  exact congrArg x.val (add_zero j)

lemma translate_succ (x : Subshift S.σ) (n : ℤ) :
    translate x (n+1) = (symbolic S.σ).shift (translate x n) := by
  apply Subtype.ext
  funext j
  exact congrArg x.val (show j+(n+1) = j+1+n by omega)

lemma translate_symbol (x : Subshift S.σ) (n : ℤ) :
    (translate x n).val 0 = x.val n := congrArg x.val (zero_add n)

variable [TopologicalSpace A] [DiscreteTopology A] {v : Flow ℝ S.hull}

lemma move_cumulative (hv : S.Physical v) (x : Subshift S.σ) (n : ℤ) :
    v (cumulative S x n) (S.origin x) = S.origin (translate x n) := by
  have hs (i : ℤ) : v (S.ℓ (x.val i)) (S.origin (translate x i)) =
      S.origin (translate x (i+1)) := by
    rw [translate_succ,← step hv,translate_symbol]
  induction n using Int.induction_on with
  | zero => rw [cumulative_zero,v.map_zero_apply,translate_zero]
  | succ n ih =>
    rw [cumulative_succ,add_comm,v.map_add,ih,hs]
  | pred n ih =>
    let d := S.ℓ (x.val (-(n:ℤ)-1))
    apply (v.toHomeomorph d).injective
    change v d (v _ _) = v d _
    unfold d
    rw [← v.map_add,add_comm,← cumulative_succ,hs,sub_add_cancel,ih]

lemma at_cumulative (hv : S.Physical v) (x : Subshift S.σ) (n : ℤ) :
    S.At v (S.origin x) (cumulative S x n) (x.val n) :=
  ⟨translate x n,move_cumulative hv x n,translate_symbol x n⟩

/-- A time hits a vertex precisely when it is the signed length to a symbolic index. -/
theorem at_origin_iff [Finite A] (hv : S.Physical v) (x : Subshift S.σ) (t : ℝ) (a : A) :
    S.At v (S.origin x) t a ↔ ∃ n : ℤ, t = cumulative S x n ∧ x.val n = a := by
  constructor
  · intro h
    obtain ⟨n,hn⟩ := exists_index S x t
    obtain ⟨e,f⟩ := unique hv h (at_cumulative hv x n)
      (show t ∈ Ico t (t + S.ℓ a) from ⟨le_rfl,lt_add_of_pos_right _ (S.pos _)⟩) hn
    exact ⟨n,e,f.symm⟩
  · rintro ⟨n,rfl,rfl⟩
    exact at_cumulative hv x n

theorem lattice [Finite A] (hv : S.Physical v) {p : S.hull} {u w : ℝ} {a b : A}
    (hu : S.At v p u a) (hw : S.At v p w b) : u - w ∈ S.lattice := by
  obtain ⟨x,hx,_⟩ := hw
  have h := moved hu w
  rw [hx] at h
  obtain ⟨n,he,_⟩ := (at_origin_iff hv x _ _).mp h
  rw [he]
  exact cumulative_mem S x n

end LiuLiuMath.CRC.RealSubstitution.VTile
