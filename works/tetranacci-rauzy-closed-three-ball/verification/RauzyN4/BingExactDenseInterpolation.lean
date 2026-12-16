import RauzyN4.BingRelativePointMotion
import RauzyN4.BingOriginalDenseMarks
import Mathlib

/-! The stage numbered `n` fixes the complement of a common work ball and
interpolates the first `n` source and target pairs. Its inverse recovers
the same source points at every later stage. -/

noncomputable section

open Set Topology Metric
open DifferentialGeometry.Topology

namespace RauzyN4.BingExactDenseInterpolation

local notation "E" => EuclideanSpace ℝ (Fin 3)

/- The small invariant carried by the recursion.  `sourceBall` is needed
   because an earlier supported move is allowed to act on every future source
   point, but it preserves the work ball setwise. -/
private structure InterpolationStage
    (x y : ℕ → E) (R : ℝ) (n : ℕ) where
  home : E ≃ₜ E
  fixedOutside : EqOn home id (ball (0 : E) R)ᶜ
  sourceBall : ∀ j, home (x j) ∈ ball (0 : E) R
  interpolates : ∀ i, i < n → home (x i) = y i

private theorem mapsTo_ball_of_eqOn_compl
    {g : E ≃ₜ E} {R : ℝ}
    (hfix : EqOn g id (ball (0 : E) R)ᶜ) :
    MapsTo g (ball (0 : E) R) (ball (0 : E) R) := by
  intro z hz
  by_contra hzg
  have hgg : g (g z) = g z := by
    simpa only [id_eq] using hfix hzg
  have hgz : g z = z := g.injective hgg
  apply hzg
  simpa [hgz] using hz

/- The actual step has the target-ball hypotheses as explicit arguments. -/
private noncomputable def nextStageWithTargets
    {x y : ℕ → E} {R : ℝ}
    (hinj : Function.Injective x)
    (hyinj : Function.Injective y)
    (hyball : ∀ j, y j ∈ ball (0 : E) R)
    (n : ℕ) (s : InterpolationStage x y R n)
    (_hR : 0 < R) : InterpolationStage x y R (n + 1) := by
  classical
  let F : Finset E := (Finset.range n).image y
  have hu : s.home (x n) ∈ ball (0 : E) R := s.sourceBall n
  have hv : y n ∈ ball (0 : E) R := hyball n
  have huF : s.home (x n) ∉ F := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hil : i < n := Finset.mem_range.mp hi
    have hhome : s.home (x i) = s.home (x n) :=
      (s.interpolates i hil).trans heq
    have hidx : i = n := hinj (s.home.injective hhome)
    exact (Nat.ne_of_lt hil) hidx
  have hvF : y n ∉ F := by
    intro hmem
    obtain ⟨i, hi, heq⟩ := Finset.mem_image.mp hmem
    have hil : i < n := Finset.mem_range.mp hi
    exact (Nat.ne_of_lt hil) (hyinj heq)
  let hex :=
    BingRelativePointMotion.exists_in_ball_avoiding
      (0 : E) R F hu hv huF hvF
  let g := hex.choose
  obtain ⟨hguv, hgout, hgF⟩ := hex.choose_spec
  have hmaps : MapsTo g (ball (0 : E) R) (ball (0 : E) R) :=
    mapsTo_ball_of_eqOn_compl hgout
  refine
    { home := s.home.trans g
      fixedOutside := ?_
      sourceBall := ?_
      interpolates := ?_ }
  · intro z hz
    change g (s.home z) = z
    rw [s.fixedOutside hz]
    simpa only [id_eq] using hgout hz
  · intro j
    change g (s.home (x j)) ∈ ball (0 : E) R
    exact hmaps (s.sourceBall j)
  · intro i hi
    change g (s.home (x i)) = y i
    by_cases hil : i < n
    · have hmem : y i ∈ F := by
        exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hil, rfl⟩
      calc
        g (s.home (x i)) = g (y i) := congrArg g (s.interpolates i hil)
        _ = y i := hgF (y i) hmem
    · have hle : i ≤ n := Nat.le_of_lt_succ hi
      have hge : n ≤ i := Nat.le_of_not_gt hil
      have hieq : i = n := Nat.le_antisymm hle hge
      subst i
      exact hguv

private noncomputable def buildStages
    {x y : ℕ → E} {R : ℝ}
    (H₀ : E ≃ₜ E)
    (hH₀ : EqOn H₀ id (ball (0 : E) R)ᶜ)
    (hsource : ∀ j, H₀ (x j) ∈ ball (0 : E) R)
    (hinj : Function.Injective x)
    (hyinj : Function.Injective y)
    (hyball : ∀ j, y j ∈ ball (0 : E) R)
    (hR : 0 < R) :
    ∀ n, InterpolationStage x y R n := by
  let s₀ : InterpolationStage x y R 0 :=
    { home := H₀
      fixedOutside := hH₀
      sourceBall := hsource
      interpolates := by simp }
  exact Nat.rec s₀
    (fun n s => nextStageWithTargets hinj hyinj hyball n s hR)

/--
  General exact finite interpolation lemma.

  The initial ambient homeomorphism may be arbitrary, provided it fixes the
  complement of one work ball and sends the prescribed source sequence into
  that ball.  The target sequence is injective and stays in the same ball.
  Stage `n` fixes the complement of the ball, interpolates the first `n`
  source/target pairs, and every later inverse recovers those source points.
-/
theorem exists_exact_finite_interpolation
    (H₀ : E ≃ₜ E) (x y : ℕ → E) (R : ℝ)
    (hR : 0 < R)
    (hH₀ : EqOn H₀ id (ball (0 : E) R)ᶜ)
    (hsource : ∀ j, H₀ (x j) ∈ ball (0 : E) R)
    (hyball : ∀ j, y j ∈ ball (0 : E) R)
    (hinj : Function.Injective x)
    (hyinj : Function.Injective y) :
    ∃ H : ℕ → E ≃ₜ E,
      H 0 = H₀ ∧
      (∀ n, EqOn (H n) id (ball (0 : E) R)ᶜ) ∧
      (∀ n j, H n (x j) ∈ ball (0 : E) R) ∧
      (∀ n i, i < n → H n (x i) = y i) ∧
      (∀ n i, i < n → (H n).symm (y i) = x i) := by
  let S := buildStages H₀ hH₀ hsource hinj hyinj hyball hR
  refine ⟨fun n => (S n).home, ?_, ?_, ?_, ?_, ?_⟩
  · change (S 0).home = H₀
    rfl
  · intro n
    exact (S n).fixedOutside
  · intro n j
    exact (S n).sourceBall j
  · intro n i hi
    exact (S n).interpolates i hi
  · intro n i hi
    have h := (S n).interpolates i hi
    rw [← h]
    exact (S n).home.symm_apply_apply _

open BingOriginalDenseMarks
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

/--
  The actual fixed-word boundary has one strict finite-to-dense interpolation
  chain.  The same radius contains the round source sphere and the compact
  original boundary range.  The nth stage is the identity outside that ball,
  sends the first `n` sphere parameters to their exact boundary marks, and
  its inverse sends those marks back to the original parameters.

  `denseRange_mark` is retained in the conclusion so this root can be used by
  a later perfect-set or closure argument without re-opening the enumeration.
-/
theorem exists_fixed_word_exact_dense_interpolation :
    ∃ (R : ℝ) (H : ℕ → E ≃ₜ E),
      0 < R ∧
      H 0 = Homeomorph.refl E ∧
      (∀ n, EqOn (H n) id (ball (0 : E) R)ᶜ) ∧
      (∀ n j, H n (sphereParameter j : E) ∈ ball (0 : E) R) ∧
      (∀ n i, i < n →
        H n (sphereParameter i : E) = (mark i : E)) ∧
      (∀ n i, i < n →
        (H n).symm (mark i : E) = (sphereParameter i : E)) ∧
      DenseRange mark := by
  classical
  let e := boundaryEmbedding
  let B : Set E := range e
  have hB : IsCompact B := by
    exact isCompact_range e.continuous
  obtain ⟨r, hr, hBr⟩ := hB.isBounded.subset_closedBall_lt 0 (0 : E)
  let R : ℝ := max r 1 + 1
  have hR : 0 < R := by
    dsimp [R]
    linarith [le_max_right r (1 : ℝ)]
  have hrR : r < R := by
    dsimp [R]
    linarith [le_max_left r 1]
  have h1R : (1 : ℝ) < R := by
    dsimp [R]
    linarith [le_max_right r 1]
  have hsource : ∀ j, (sphereParameter j : E) ∈ ball (0 : E) R := by
    intro j
    have hjnorm : ‖(sphereParameter j : E)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (sphereParameter j).property
    rw [Metric.mem_ball, dist_zero_right, hjnorm]
    exact h1R
  have hyball : ∀ j, (mark j : E) ∈ ball (0 : E) R := by
    intro j
    have hjB : (mark j : E) ∈ B := by
      change (mark j : E) ∈ range e
      rw [mark_val_eq]
      exact mem_range_self (sphereParameter j)
    have hjclosed : (mark j : E) ∈ closedBall (0 : E) r := hBr hjB
    exact (closedBall_subset_ball hrR) hjclosed
  have hH₀ : EqOn (Homeomorph.refl E) id (ball (0 : E) R)ᶜ := by
    intro z hz
    rfl
  have hsource' : ∀ j, (Homeomorph.refl E) (sphereParameter j : E) ∈
      ball (0 : E) R := by
    intro j
    simpa using hsource j
  have hxinj : Function.Injective (fun j : ℕ => (sphereParameter j : E)) := by
    intro i j hij
    apply sphereParameter_injective
    exact Subtype.ext hij
  have hyinj : Function.Injective (fun j : ℕ => (mark j : E)) := by
    intro i j hij
    apply mark_injective
    exact Subtype.ext hij
  obtain ⟨H, hH0, houtside, hball, hinterp, hinv⟩ :=
    exists_exact_finite_interpolation
      (H₀ := Homeomorph.refl E)
      (x := fun j : ℕ => (sphereParameter j : E))
      (y := fun j : ℕ => (mark j : E))
      R hR hH₀ hsource' hyball hxinj hyinj
  refine ⟨R, H, hR, hH0, houtside, hball, ?_, ?_, denseRange_mark⟩
  · intro n i hi
    exact hinterp n i hi
  · intro n i hi
    exact hinv n i hi

end RauzyN4.BingExactDenseInterpolation

