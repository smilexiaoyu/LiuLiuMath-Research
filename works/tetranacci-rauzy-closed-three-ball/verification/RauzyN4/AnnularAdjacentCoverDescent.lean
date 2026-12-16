import RauzyN4.AnnularAdjacentCoverNormalization
import RauzyN4.AnnularNormalElimination
import RauzyN4.AnnularDoubleFold

/-!
Actual annular descent through one actual two-sheeted cover.
The projected late circle is formed directly from the given embedded
annulus and the actual covering map.  Its non-nullity is transported
through the literal fold of the double.  Relative normalization,
finite branch elimination, and the final embedded annulus in the
original carrier are all constructed internally.

The marked interface also keeps the early boundary in any specified
relatively clopen region of the actual common boundary buffer.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularAdjacentCoverDescent

open AnnularNormalization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The actual projected late circle, including its actual subtype
codomain, is constructed from the supplied annulus and covering. -/
def projectedLateLoop
    (N : Geometry.SimplicialComplex ℝ E) (Q : Geometry.SimplicialComplex ℝ F)
    (q : Q.space → N.space) (hq : IsCoveringMap q)
    (a : (Fin 3 → ℝ) × ℝ → F) (ha : IsPiecewiseAffineOn a Cylinder)
    (haQ : MapsTo a Cylinder Q.space) : C(Circle, N.space) := by
  let t : C(Circle, Cylinder) :=
    ⟨fun z => ⟨((z : Fin 3 → ℝ), 1), z.property, zero_le_one, le_rfl⟩,
      (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  let aC : C(Cylinder, Q.space) :=
    ⟨fun p => ⟨a p, haQ p.property⟩, ha.continuousOn.domRestrict.subtype_mk _⟩
  exact ⟨fun z => q (aC (t z)),
    hq.isLocalHomeomorph.continuous.comp (aC.continuous.comp t.continuous)⟩

theorem projectedLateLoop_val
    (N : Geometry.SimplicialComplex ℝ E) (Q : Geometry.SimplicialComplex ℝ F)
    (π : F → E) (q : Q.space → N.space) (hq : IsCoveringMap q)
    (hqval : ∀ x : Q.space, (q x : E) = π x)
    (a : (Fin 3 → ℝ) × ℝ → F) (ha : IsPiecewiseAffineOn a Cylinder)
    (haQ : MapsTo a Cylinder Q.space) (z : Circle) :
    (projectedLateLoop N Q q hq a ha haQ z : E) = π (a ((z : Fin 3 → ℝ), 1)) :=
  hqval ⟨a ((z : Fin 3 → ℝ), 1), haQ ⟨z.property, zero_le_one, le_rfl⟩⟩

/-- One genuine adjacent two-cover descends an embedded annulus to an
actual embedded annulus downstairs.  The actual finite normalizer,
normal source sheets, all three surgery cases, their strict rebuilt
branch-count induction, and the double-return map are internal. -/
theorem exists_embedded_annulus_descending_two_cover
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces]
    (π : F → E) (hπ : IsPiecewiseAffineOn π Q.space)
    (q : Q.space → N.space) (hq : IsCoveringMap q)
    (hqval : ∀ x : Q.space, (q x : E) = π x)
    (hcard : ∀ y : N.space, (q ⁻¹' {y}).encard = 2)
    (a : (Fin 3 → ℝ) × ℝ → F) (ha : IsPiecewiseAffineOn a Cylinder)
    (haQ : MapsTo a Cylinder Q.space) (hainj : InjOn a Cylinder)
    (hproper : ∀ p ∈ Cylinder,
      π (a p) ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    (hlate : ∀ z ∈ Circle, ∀ p ∈ Cylinder, π (a p) = π (a (z, 1)) → p = (z, 1))
    (hnon : ¬ (projectedLateLoop N Q q hq a ha haQ).Nullhomotopic)
    (V : Set E)
    (hV : ∀ p ∈ Ends, V ∈ 𝓝[(boundaryComplex 3 N).space] (π (a p))) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
      (∀ z ∈ Circle, k (z, 1) = π (a (z, 1))) ∧
      (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
      MapsTo k Ends ((boundaryComplex 3 N).space ∩ V) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  obtain ⟨K, hKfin, φ, A, u', v, hK, hφ, hKbd, hAdom,
    hu'PL, hu'Q, hu'inj, hvPL, hvN, hprojection, hval, hvproper,
    hAC, hAloc, hAfiber, hAproper, hAbuffer, hvV, hlateLift, hlateA, hcleanA, hnormal, _⟩ :=
    exists_actual_adjacent_cover_annular_normalization N hN Q π hπ q hq hqval hcard
      a ha haQ hainj hproper hlate V hV
  letI : Finite K.faces := hKfin
  have hφA : IsPLHomeomorphOn φ Cylinder A.domain := hAdom.symm ▸ hφ
  have hclean : ∀ z ∈ Circle,
      A.domain ∩ (⇑A) ⁻¹' {A (φ (z, 1))} = {φ (z, 1)} := by
    intro z hz
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      exact hcleanA z hz x (hAdom ▸ hx) hxy
    · intro hx
      have hxeq : x = φ (z, (1 : ℝ)) := hx
      subst x
      exact ⟨hφA.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩, rfl⟩
  let γ := projectedLateLoop N Q q hq a ha haQ
  let δ := AnnularEssentialLoop.levelMap hφA A.carrierMap 1
  have hδvalues (z : Circle) :
      (δ z : E × E × ℝ) = AnnularDoubleModel.inclusion N (γ z : E) := by
    change (A (φ ((z : Fin 3 → ℝ), 1)) : E × E × ℝ) =
      AnnularDoubleModel.inclusion N (projectedLateLoop N Q q hq a ha haQ z : E)
    rw [projectedLateLoop_val N Q π q hq hqval a ha haQ]
    exact hlateA z z.property
  have hδnon : ¬ δ.Nullhomotopic :=
    AnnularDoubleFold.not_nullhomotopic_of_original_values N γ δ hδvalues hnon
  have hγN : MapsTo (fun z : Fin 3 → ℝ => π (a (z, 1))) Circle N.space := by
    intro z hz
    change π (a (z, 1)) ∈ N.space
    have hqz : (q ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩ : E) =
        π (a (z, 1)) := hqval ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩
    rw [← hqz]
    exact (q ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩).property
  exact AnnularElimination.exists_embedded_annulus_from_actual_normal_map N hN horN
    A φ hφA hAC hAproper hAloc hAfiber hnormal hclean hδnon V hAbuffer
    (fun z => π (a (z, 1))) hγN hlateA

/-- The actual adjacent-cover descent preserves an assigned early
boundary region.  Its preservation is proved first along the actual
normalizing homotopy and then throughout the finite surgery descent. -/
theorem exists_embedded_annulus_descending_two_cover_in_region
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) (horN : IsOrientable 3 N)
    (Q : Geometry.SimplicialComplex ℝ F) [Finite Q.faces]
    (π : F → E) (hπ : IsPiecewiseAffineOn π Q.space)
    (q : Q.space → N.space) (hq : IsCoveringMap q)
    (hqval : ∀ x : Q.space, (q x : E) = π x)
    (hcard : ∀ y : N.space, (q ⁻¹' {y}).encard = 2)
    (a : (Fin 3 → ℝ) × ℝ → F) (ha : IsPiecewiseAffineOn a Cylinder)
    (haQ : MapsTo a Cylinder Q.space) (hainj : InjOn a Cylinder)
    (hproper : ∀ p ∈ Cylinder,
      π (a p) ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1)
    (hlate : ∀ z ∈ Circle, ∀ p ∈ Cylinder, π (a p) = π (a (z, 1)) → p = (z, 1))
    (hnon : ¬ (projectedLateLoop N Q q hq a ha haQ).Nullhomotopic)
    (V : Set E)
    (hV : ∀ p ∈ Ends, V ∈ 𝓝[(boundaryComplex 3 N).space] (π (a p)))
    (R : Set E)
    (hR : IsClopen (((↑) : ↥(AnnularDoubleModel.markedBoundary N V ∩
      AnnularDoubleModel.boundaryWall N) → (double 3 N).space) ⁻¹'
        AnnularDoubleModel.markedBoundary N R))
    (hearly : MapsTo (π ∘ a) (Circle ×ˢ ({0} : Set ℝ)) R) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder N.space ∧
      (∀ z ∈ Circle, k (z, 1) = π (a (z, 1))) ∧
      (∀ p ∈ Cylinder, k p ∈ (boundaryComplex 3 N).space ↔ p.2 = 0 ∨ p.2 = 1) ∧
      MapsTo k Ends ((boundaryComplex 3 N).space ∩ V) ∧
      MapsTo k (Circle ×ˢ ({0} : Set ℝ)) ((boundaryComplex 3 N).space ∩ R) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  obtain ⟨K, hKfin, φ, A, u', v, hK, hφ, hKbd, hAdom,
    hu'PL, hu'Q, hu'inj, hvPL, hvN, hprojection, hval, hvproper,
    hAC, hAloc, hAfiber, hAproper, hAbuffer, hvV, hlateLift, hlateA, hcleanA, hnormal, hregions⟩ :=
    exists_actual_adjacent_cover_annular_normalization N hN Q π hπ q hq hqval hcard
      a ha haQ hainj hproper hlate V hV
  letI : Finite K.faces := hKfin
  have hφA : IsPLHomeomorphOn φ Cylinder A.domain := hAdom.symm ▸ hφ
  have hclean : ∀ z ∈ Circle,
      A.domain ∩ (⇑A) ⁻¹' {A (φ (z, 1))} = {φ (z, 1)} := by
    intro z hz
    ext x
    constructor
    · rintro ⟨hx, hxy⟩
      exact hcleanA z hz x (hAdom ▸ hx) hxy
    · intro hx
      have hxeq : x = φ (z, (1 : ℝ)) := hx
      subst x
      exact ⟨hφA.bijOn.mapsTo ⟨hz, zero_le_one, le_rfl⟩, rfl⟩
  let γ := projectedLateLoop N Q q hq a ha haQ
  let δ := AnnularEssentialLoop.levelMap hφA A.carrierMap 1
  have hδvalues (z : Circle) :
      (δ z : E × E × ℝ) = AnnularDoubleModel.inclusion N (γ z : E) := by
    change (A (φ ((z : Fin 3 → ℝ), 1)) : E × E × ℝ) =
      AnnularDoubleModel.inclusion N (projectedLateLoop N Q q hq a ha haQ z : E)
    rw [projectedLateLoop_val N Q π q hq hqval a ha haQ]
    exact hlateA z z.property
  have hδnon : ¬ δ.Nullhomotopic :=
    AnnularDoubleFold.not_nullhomotopic_of_original_values N γ δ hδvalues hnon
  have hγN : MapsTo (fun z : Fin 3 → ℝ => π (a (z, 1))) Circle N.space := by
    intro z hz
    change π (a (z, 1)) ∈ N.space
    have hqz : (q ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩ : E) =
        π (a (z, 1)) := hqval ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩
    rw [← hqz]
    exact (q ⟨a (z, 1), haQ ⟨hz, zero_le_one, le_rfl⟩⟩).property
  exact AnnularElimination.exists_embedded_annulus_from_actual_normal_map_in_region N hN horN
    A φ hφA hAC hAproper hAloc hAfiber hnormal hclean hδnon V hAbuffer
    R hR (hregions R hR hearly) (fun z => π (a (z, 1))) hγN hlateA

end RauzyN4.AnnularAdjacentCoverDescent
