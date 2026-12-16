import RauzyN4.FinitePLNetworkFaithfulCover
import RauzyN4.OpenCoverFreeKernel

/-! The free-kernel conclusion now concerns the actual fundamental group of
the literal finite PL carrier.  All mixed graph words are included.  The
only faithful factors are the actual embedded pieces; the graph part may
map arbitrarily to the ambient group. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.FinitePLNetworkKernel
open FinitePLNetwork FinitePLNetworkFaithfulCover
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {I : Type*} [Finite I] {P : I → Set E} {A T : Set E}

theorem actual_kernel_free (d : NormalForm P A) (hAT : A ⊆ T)
    (hd : Pairwise fun i j => Disjoint (P i) (P j)) (hPT : ∀ i, P i ⊆ T)
    (hf : ∀ i (x : P i), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion (hPT i)) x)) (x : A) :
    IsFreeGroup (FundamentalGroup.map (ContinuousMap.inclusion hAT) x).ker := by
  let c := actual_cover d hAT hd hPT hf
  exact OpenCoverFreeKernel.map_kernel_free c.left c.right (ContinuousMap.inclusion hAT)
    c.left_open c.right_open c.cover c.overlap c.left_faithful c.right_faithful x

/-- The paths may live in a later compact original layer while the evaluated
map is the literal inclusion into the fixed earlier closed end. -/
theorem finite_paths_kernel_free {J : Type*} [Finite J] {U : Set E}
    (hUT : U ⊆ T) (P : I → Set E) (hPU : ∀ i, P i ⊆ U) (b : U) (a : ∀ i, P i)
    (p : ∀ i, Path b (Set.inclusion (hPU i) (a i))) (q : J → Path b b)
    (hP : ∀ i, IsPolyhedron (P i)) (hp : ∀ i, IsPLPath (p i))
    (hq : ∀ j, IsPLPath (q j)) (hd : Pairwise fun i j => Disjoint (P i) (P j))
    (hf : ∀ i (x : P i), Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion ((hPU i).trans hUT)) x))
    (x : FinitePathCarrier.carrier P hPU b a p q) :
    IsFreeGroup (FundamentalGroup.map
      (ContinuousMap.inclusion ((FinitePathCarrier.inside P hPU b a p q).trans hUT)) x).ker := by
  obtain ⟨d⟩ := finite_paths_normal_form P hPU b a p q hP hp hq
  exact actual_kernel_free d ((FinitePathCarrier.inside P hPU b a p q).trans hUT)
    hd (fun i => (hPU i).trans hUT) hf x

end RauzyN4.FinitePLNetworkKernel
