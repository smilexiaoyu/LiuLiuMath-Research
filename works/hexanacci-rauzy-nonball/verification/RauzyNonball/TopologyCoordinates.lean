import RauzyNonball.Topology
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Transfer of the local topology obstruction to a standard Euclidean ball
when the tile is realized in a different linear coordinate plane. -/

open Set Metric
open scoped Topology

namespace RauzyNonball.Topology

/-- The domain of the tile may carry any coordinates homeomorphic to the
Euclidean model; all hypotheses involve the original ambient topology. -/
theorem not_homeomorphic_closedBall_of_ambient_homeomorph
    {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : X ≃ₜ E)
    {K N A B : Set X} {x : X}
    (hxK : x ∈ K) (hN : IsOpen N) (hxN : x ∈ N)
    (hA : IsClosed A) (hB : IsClosed B) (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hcover : K ∩ N ⊆ A ∪ B) (hsep : Disjoint (interior K ∩ N) (A ∩ B))
    (hxA : x ∈ closure (interior A)) (hxB : x ∈ closure (interior B)) :
    ¬ Nonempty ((closedBall (0 : E) 1) ≃ₜ K) := by
  have image_mem {s : Set X} {z : X} : φ z ∈ φ '' s ↔ z ∈ s := by
    constructor
    · rintro ⟨y,hy,h⟩
      simpa [φ.injective h] using hy
    · exact fun h => ⟨z,h,rfl⟩
  have hc : (φ '' K) ∩ (φ '' N) ⊆ (φ '' A) ∪ (φ '' B) := by
    rintro _ ⟨⟨z,hz,rfl⟩,hzN⟩
    rcases hcover ⟨hz,image_mem.mp hzN⟩ with hl | hr
    · exact Or.inl (image_mem.mpr hl)
    · exact Or.inr (image_mem.mpr hr)
  have hs : Disjoint (interior (φ '' K) ∩ (φ '' N)) ((φ '' A) ∩ (φ '' B)) := by
    rw [← φ.image_interior]
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨z,hz,rfl⟩,hzN⟩ ⟨hzA,hzB⟩
    exact Set.disjoint_left.mp hsep ⟨hz,image_mem.mp hzN⟩ ⟨image_mem.mp hzA,image_mem.mp hzB⟩
  have accrues (T : Set X) (hxT : x ∈ closure (interior T)) :
      φ x ∈ closure (interior (φ '' T)) := by
    rw [← φ.image_interior, ← φ.image_closure]
    exact image_mem.mpr hxT
  rintro ⟨e⟩
  exact not_homeomorphic_closedBall_of_local_separation (image_mem.mpr hxK)
    (φ.isOpenMap _ hN) (image_mem.mpr hxN) (φ.isClosedMap _ hA) (φ.isClosedMap _ hB)
    (image_mono hAK) (image_mono hBK) hc hs (accrues A hxA) (accrues B hxB)
    ⟨e.trans (φ.image K)⟩

/-- Explicit standard Euclidean-ball conclusion for a finite-dimensional
normed realization, with no inner-product instance required in its coordinates. -/
theorem not_homeomorphic_euclideanClosedBall_of_local_separation
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (d : ℕ) (hd : Module.finrank ℝ X = d)
    {K N A B : Set X} {x : X}
    (hxK : x ∈ K) (hN : IsOpen N) (hxN : x ∈ N)
    (hA : IsClosed A) (hB : IsClosed B) (hAK : A ⊆ K) (hBK : B ⊆ K)
    (hcover : K ∩ N ⊆ A ∪ B) (hsep : Disjoint (interior K ∩ N) (A ∩ B))
    (hxA : x ∈ closure (interior A)) (hxB : x ∈ closure (interior B)) :
    ¬ Nonempty ((closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) ≃ₜ K) := by
  let φ : X ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearEquiv.ofFinrankEq (hd.trans finrank_euclideanSpace_fin.symm)
  exact not_homeomorphic_closedBall_of_ambient_homeomorph φ.toHomeomorph hxK hN hxN
    hA hB hAK hBK hcover hsep hxA hxB

end RauzyNonball.Topology
