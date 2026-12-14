import LiuLiuMath.CRC.EdgeCechSquare

/-!
# Integration within the current block

The primitive is the initial vertex potential plus the sum of the
centered function up to, and excluding, the current site. At a seam, the
whole-block formula and the path identity give the next initial value.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
namespace EdgeCech

variable {A V : Type*} {σ : A → List A} {q : ℕ}

lemma orbitSum_succ (f : X σ → ℚ) (m : ℕ) (x : X σ) :
    orbitSum f (m+1) x = orbitSum f m x + f (shift m x) :=
  Finset.sum_range_succ _ _

lemma orbitSum_zero (f : X σ → ℚ) (x : X σ) : orbitSum f 0 x = 0 := by
  simp [orbitSum]

variable [TopologicalSpace A] (D : Tower σ q)

lemma orbitSum_local {f : X σ → ℚ} (hf : IsLocallyConstant f) (m : ℕ) :
    IsLocallyConstant (orbitSum f m) := by
  induction m with
  | zero =>
    rw [show orbitSum f 0 = Function.const _ 0 from funext (orbitSum_zero f)]
    exact IsLocallyConstant.const _
  | succ m ih =>
    rw [show orbitSum f (m+1) = orbitSum f m + f ∘ shift m from funext (orbitSum_succ f m)]
    exact ih.add (hf.comp_continuous (shift_continuous _))

variable [DecidableEq A] (E : Edges σ q V)

def primitive (g : X σ → ℚ) (n : ℕ) (P : V → ℚ) (x : X σ) : ℚ :=
  P (E.src ((D.parent n x).val 0)) +
    orbitSum g (pos (D.addr x) n) (shift (-(pos (D.addr x) n : ℤ)) x)

lemma primitive_local [DiscreteTopology A] {g : X σ → ℚ} (hg : IsLocallyConstant g)
    (n : ℕ) (P : V → ℚ) : IsLocallyConstant (primitive D E g n P) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  have hs := (orbitSum_local hg (pos (D.addr x) n)).comp_continuous
    (shift_continuous (σ := σ) (-(pos (D.addr x) n : ℤ)))
  filter_upwards [(D.phase_local n).eventually_eq x,
    (D.parent_coord_local E.data n 0).eventually_eq x, hs.eventually_eq x] with y hy hp he
  change pos (D.addr y) n = pos (D.addr x) n at hy
  change (D.parent n y).val 0 = (D.parent n x).val 0 at hp
  unfold primitive
  rw [hy, hp]
  exact congrArg (_ + ·) he

/-- The coboundary identity, including the last site of every block. -/
lemma primitive_step {g : X σ → ℚ} {n : ℕ} {P : V → ℚ}
    (h : ReadsBlock D g n (fun a => P (E.dst a) - P (E.src a))) (x : X σ) :
    g x = primitive D E g n P (shift 1 x) - primitive D E g n P x := by
  by_cases hi : pos (D.addr x) n + 1 < q^n
  · obtain ⟨hz,hp⟩ := D.parent_step_inside E.data n x hi
    unfold primitive
    rw [hz, hp, shift_shift, show 1 + (-(↑(pos (D.addr x) n + 1 : ℕ) : ℤ)) =
      -(pos (D.addr x) n : ℤ) by omega, orbitSum_succ, shift_shift, neg_add_cancel, shift_zero]
    rw [← add_assoc, add_sub_cancel_left]
  · have hend : pos (D.addr x) n + 1 = q^n := by
      have := pos_lt (D.addr x) n
      omega
    obtain ⟨hz,hp⟩ := D.parent_step_end E.data n x hend
    have hpath : E.src ((D.parent n (shift 1 x)).val 0) = E.dst ((D.parent n x).val 0) := by
      rw [hp]
      change E.src ((D.parent n x).val (1+0)) = _
      rw [add_comm, E.path]
    obtain ⟨h₀,he⟩ := D.parent_rewind E.data n x
    have hb := h _ _ h₀ (aligned_origin D n _ h₀)
    rw [he, ← hend, orbitSum_succ, shift_shift, neg_add_cancel, shift_zero] at hb
    unfold primitive
    rw [hz, hpath, orbitSum_zero, add_zero]
    linarith only [hb]

omit [TopologicalSpace A] [DecidableEq A] in
lemma symbolic_step (x : Subshift σ) : (symbolic σ).shift x = shift (σ := σ) 1 x := by
  apply Subtype.ext
  funext j
  exact congrArg x.val (add_comm j 1)

include D E in
/-- Every local rational function is cohomologous to a constant via a local
rational transfer function. -/
theorem local_coboundary [Finite A] [DiscreteTopology A] (f : (symbolic σ).locals) :
    ∃ (c : ℚ) (u : (symbolic σ).locals), ∀ x : Subshift σ,
      f.val x - c = u.val ((symbolic σ).shift x) - u.val x := by
  have hf : IsLocallyConstant (f.val : X σ → ℚ) := Suspension.local_constant f
  obtain ⟨n,c,P,h⟩ := centered_blocks D E f.val hf
  have hg : IsLocallyConstant (fun x : X σ => f.val x - c) :=
    hf.sub (IsLocallyConstant.const c)
  refine ⟨c, ⟨primitive D E (fun y => f.val y - c) n P, Suspension.mem_locals (primitive_local D E hg n P)⟩, ?_⟩
  intro x
  rw [symbolic_step (σ := σ) x]
  exact primitive_step D E (P := P) h x

end EdgeCech
end LiuLiuMath.CRC.Nine
