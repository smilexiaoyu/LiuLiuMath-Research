import RauzyN4.FrozenSameKernelCommutatorGoal

noncomputable section
open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.IntegralLoopCommutator
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {X : Type} [TopologicalSpace X] {x y : X}

theorem source_pathSimplex (p : Path x y) :
    simplexSourceVertex (integralPathSimplex p) = x := by
  simp only [simplexSourceVertex, integralPathSimplex, TopCat.δ_one_toSSetObj₁Equiv.symm]
  change p 0 = x
  exact p.source

theorem target_pathSimplex (p : Path x y) :
    simplexTargetVertex (integralPathSimplex p) = y := by
  simp only [simplexTargetVertex, integralPathSimplex, TopCat.δ_zero_toSSetObj₁Equiv.symm]
  change p 1 = y
  exact p.target

theorem simplexPath_pathSimplex_apply (p : Path x y) (t : unitInterval) :
    integralSimplexPath (integralPathSimplex p) t = p t := by
  have he : integralSimplexPath (integralPathSimplex p) t =
      (integralSingularSimplexEquiv 1 X (integralPathSimplex p))
        (stdSimplexHomeomorphUnitInterval.symm t) := by
    rw [integralSimplexPath]
    rfl
  exact he.trans ((integralPathSimplex_apply p (stdSimplexHomeomorphUnitInterval.symm t)).trans
    (congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply t)))

/-- The actual loop simplex gives a conjugate of the SAME loop. -/
theorem loopOf_pathSimplex [PathConnectedSpace X] (p : Path x x) :
    pathLoopOfSimplex x (integralPathSimplex p) =
      (PathConnectedSpace.somePath x x).trans
        (p.trans (PathConnectedSpace.somePath x x).symm) := by
  unfold pathLoopOfSimplex
  apply pathLoop_conj_eq
  · intro t
    exact congrArg (fun z => PathConnectedSpace.somePath x z t) (source_pathSimplex p)
  · intro t
    exact simplexPath_pathSimplex_apply p t
  · intro t
    exact congrArg (fun z => PathConnectedSpace.somePath x z t) (target_pathSimplex p)

/-- Integral chain pairing recovers abelianization of the original loop.
The arbitrary basepoint connectors cancel by COMMUTATIVITY, not by assuming
the connectors themselves nullhomotopic. -/
theorem pairing_loop [PathConnectedSpace X] (p : Path x x) :
    hurewiczPairing x (integralPathChain p) =
      Additive.ofMul (Abelianization.of (G := FundamentalGroup X x) (Path.Homotopic.Quotient.mk p : FundamentalGroup X x)) := by
  rw [integralPathChain, hurewiczPairing_simplex, loopOf_pathSimplex]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  let q : FundamentalGroup X x := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x x)
  let z : FundamentalGroup X x := Path.Homotopic.Quotient.mk p
  change Additive.ofMul (Abelianization.of (G := FundamentalGroup X x) (q⁻¹ * z * q)) = Additive.ofMul (Abelianization.of (G := FundamentalGroup X x) z)
  congr 1
  simp only [map_mul, map_inv]
  rw [mul_comm (Abelianization.of (G := FundamentalGroup X x) q)⁻¹ (Abelianization.of (G := FundamentalGroup X x) z), mul_assoc, inv_mul_cancel, mul_one]

/-- Actual INTEGER bounding chains place the SAME loop in the commutator.
No field-coefficient vanishing, abstract Hurewicz axiom or surface word is used. -/
theorem loop_mem_commutator_of_integral_boundary [PathConnectedSpace X]
    (p : Path x x) (c : (integralSingularChains X).X 2)
    (hc : (integralSingularChains X).d 2 1 c = integralPathChain p) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroup X x) ∈ commutator (FundamentalGroup X x) := by
  have h := hurewiczPairing_boundary x c
  rw [hc, pairing_loop] at h
  rw [← Abelianization.ker_of (G := FundamentalGroup X x)]
  exact congrArg Additive.toMul h

end RauzyN4.IntegralLoopCommutator
