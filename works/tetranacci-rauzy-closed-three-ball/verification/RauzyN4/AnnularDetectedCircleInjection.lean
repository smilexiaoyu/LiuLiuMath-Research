import RauzyN4.AnnularHomologicalWalkTransport

/-!
Nonzero rational first homology of an actual loop in a PL circle forces
the circle's fundamental-group map to be injective.  This uses the actual
circle generator and the torsion-free rational chain quotient, rather
than inferring injectivity from mere non-nullhomotopy.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDetectedCircleInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

open AnnularHomologicalGraphCycle AnnularHomologicalWalkTransport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem injective_of_detected_generator (f : C(X, Y)) {x : X} (p : Path x x)
    (hgen : ∀ q : Path x x, ∃ n : ℤ, q.Homotopic (loopZPow p n))
    (hp : pathClass (k := ℚ) (p.map f.continuous) ≠ 0) :
    Function.Injective (FundamentalGroup.map f x) := by
  apply (injective_iff_map_eq_one (FundamentalGroup.map f x)).mpr
  intro a ha
  induction a using Path.Homotopic.Quotient.ind with
  | mk q =>
      change Path.Homotopic.Quotient.mk (q.map f.continuous) =
        Path.Homotopic.Quotient.refl (f x) at ha
      have hnull := Path.Homotopic.Quotient.eq.mp ha
      have hzero : pathClass (k := ℚ) (q.map f.continuous) = 0 :=
        (pathClass_homotopic hnull).trans (pathClass_refl _)
      obtain ⟨n, hn⟩ := hgen q
      have heq := pathClass_homotopic (k := ℚ) (hn.map f)
      rw [loopZPow_map, pathClass_loopZPow] at heq
      have hz : (n : ℚ) • pathClass (k := ℚ) (p.map f.continuous) = 0 := by
        rw [Int.cast_smul_eq_zsmul]
        exact heq.symm.trans hzero
      have hnzero : n = 0 := by
        rcases smul_eq_zero.mp hz with hnzero | hpzero
        · exact_mod_cast hnzero
        · exact (hp hpzero).elim
      subst n
      have hrefl : loopZPow p (0 : ℤ) = Path.refl x :=
        (loopZPow_natCast p 0).trans (loopPow_zero p)
      rw [hrefl] at hn
      exact Path.Homotopic.Quotient.eq.mpr hn

theorem injective_at_joined_point (f : C(X, Y)) {x y : X}
    (hf : Function.Injective (FundamentalGroup.map f x)) (r : Path x y) :
    Function.Injective (FundamentalGroup.map f y) := by
  intro a b hab
  apply (fundamentalGroupChangeBasepoint r).injective
  apply hf
  rw [← fundamentalGroupChangeBasepoint_map f r a,
    ← fundamentalGroupChangeBasepoint_map f r b]
  exact congrArg (fundamentalGroupChangeBasepoint (r.map f.continuous)) hab

/-- The circle model and its cyclic generator are produced internally.
The witness loop may be based anywhere in the actual PL circle. -/
theorem injective_of_actual_detected_circle
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {J : Set E} (hJ : IsPLSphere 1 J) (f : C(J, Y))
    {y : J} (q : Path y y)
    (hq : fieldLoopHomologyClass (k := ℚ) (q.map f.continuous) ≠ 0) :
    ∀ x : J, Function.Injective (FundamentalGroup.map f x) := by
  obtain ⟨e⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hJ
  let p : Path (e 0) (e 0) := circleGeneratorPath.map e.continuous
  have hgen : ∀ r : Path (e 0) (e 0), ∃ n : ℤ, r.Homotopic (loopZPow p n) :=
    exists_homotopic_loopZPow_of_homeomorph e
      exists_homotopic_loopZPow_circleGeneratorPath
  letI : PathConnectedSpace J := e.surjective.pathConnectedSpace e.continuous
  have hp : pathClass (k := ℚ) (p.map f.continuous) ≠ 0 := by
    intro hpzero
    exact hq ((pathClass_eq_zero_iff _).mp
      (zero_all_loops_of_zero_generator f hgen hpzero
        ⟨PathConnectedSpace.somePath (e 0) y⟩ q))
  have hinj := injective_of_detected_generator f p hgen hp
  intro x
  exact injective_at_joined_point f hinj (PathConnectedSpace.somePath (e 0) x)

end RauzyN4.AnnularDetectedCircleInjection
