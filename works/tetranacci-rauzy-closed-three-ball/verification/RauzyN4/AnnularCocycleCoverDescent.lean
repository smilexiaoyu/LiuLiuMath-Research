import RauzyN4.AnnularAdjacentCoverDescent
import RauzyN4.AnnularLiftRelativeGeometry

/-!
The one-cover descent is applied to the literal geometric cover of an
actual Bool cocycle.  Its covering map, two-point fibers, projected
properness and projected late singleton fibers are proved internally.
The marked late loop is given in the actual downstairs carrier.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCocycleCoverDescent

open AnnularAdjacentCoverDescent AnnularLiftRelativeGeometry

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Ends : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0, 1} : Set ℝ)

/-- Strict properness leaves only the two end circles in a late fiber.
Disjoint end images exclude the early one; the late parameterization
then proves the full-source singleton conclusion. -/
theorem late_fiber_unique_of_proper_disjoint_ends
    {X Y : Type*} (C : Set X) (f : X × ℝ → Y) (Bd : Set Y)
    (hproper : ∀ p ∈ C ×ˢ Icc (0 : ℝ) 1,
      f p ∈ Bd ↔ p.2 = 0 ∨ p.2 = 1)
    (hlate : InjOn (fun z : X => f (z, 1)) C)
    (hends : Disjoint ((fun z : X => f (z, 0)) '' C)
      ((fun z : X => f (z, 1)) '' C)) :
    ∀ z ∈ C, ∀ p ∈ C ×ˢ Icc (0 : ℝ) 1, f p = f (z, 1) → p = (z, 1) := by
  intro z hz p hp heq
  rcases p with ⟨x, t⟩
  have hb : f (x, t) ∈ Bd := by
    rw [heq]
    exact (hproper (z, 1) ⟨hz, zero_le_one, le_rfl⟩).mpr (Or.inr rfl)
  rcases (hproper (x, t) hp).mp hb with ht | ht
  · change t = 0 at ht
    subst t
    exact False.elim (disjoint_left.mp hends ⟨x, hp.1, heq⟩ ⟨z, hz, rfl⟩)
  · change t = 1 at ht
    subst t
    exact Prod.ext (hlate hp.1 hz heq) rfl

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance euclideanDecidableEq (n : ℕ) :
    DecidableEq (EuclideanSpace ℝ (Fin n)) := Classical.decEq _

local instance finiteCocycleCoveringVertex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (ε : SimplicialBoolCocycle K) :
    Finite (coveringVertex K ε.toBoolCocycle.toFiberBundleCore.proj) :=
  SimplicialBoolCocycle.finite_coveringVertex ε

/-- The literal cocycle cover has the actual one-cover annular descent
property.  No covering map, fiber count or projected clean-fiber proof
is supplied separately.  The two projected end images are disjoint,
as will follow from the marked early region in the tower consumer. -/
theorem exists_embedded_annulus_descending_cocycle_cover
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (horK : IsOrientable 3 K)
    (ε : SimplicialBoolCocycle K) :
    let p := ε.toBoolCocycle.toFiberBundleCore.proj
    let L := coveringComplex K p
    ∀ (a : (Fin 3 → ℝ) × ℝ → EuclideanSpace ℝ (Fin (Nat.card (coveringVertex K p)))),
      IsPiecewiseAffineOn a Cylinder → MapsTo a Cylinder L.space → InjOn a Cylinder →
      (∀ x ∈ Cylinder, a x ∈ (boundaryComplex 3 L).space ↔ x.2 = 0 ∨ x.2 = 1) →
      ∀ γ : C(Circle, K.space), Function.Injective γ →
      (∀ z (hz : z ∈ Circle), coveringBaseMap K p (a (z, 1)) = (γ ⟨z, hz⟩ : E)) →
      Disjoint ((fun z : Fin 3 → ℝ => coveringBaseMap K p (a (z, 0))) '' Circle)
        (range fun z : Circle => (γ z : E)) →
      ¬ γ.Nullhomotopic →
      ∀ V : Set E,
      (∀ x ∈ Ends, V ∈ 𝓝[(boundaryComplex 3 K).space] (coveringBaseMap K p (a x))) →
      ∃ k : (Fin 3 → ℝ) × ℝ → E,
        IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
        (∀ z (hz : z ∈ Circle), k (z, 1) = (γ ⟨z, hz⟩ : E)) ∧
        (∀ x ∈ Cylinder, k x ∈ (boundaryComplex 3 K).space ↔ x.2 = 0 ∨ x.2 = 1) ∧
        MapsTo k Ends ((boundaryComplex 3 K).space ∩ V) := by
  intro p L a ha haL hainj haproper γ hγinj halate hends hnon V hV
  letI : Finite L.faces := (coveringComplex_faces_finite K p).to_subtype
  have hL : IsCombinatorialManifoldWithBoundary 3 L :=
    isCombinatorialManifoldWithBoundary_coveringComplex K p ε.isCoveringMap hK
  let q : L.space → K.space :=
    (coveringBaseMap_mapsTo K p).restrict (coveringBaseMap K p) L.space K.space
  have hq : IsCoveringMap q := isCoveringMap_coveringBaseMap_restrict K p ε.isCoveringMap
  have hqval : ∀ x : L.space, (q x : E) = coveringBaseMap K p x := fun _ => rfl
  have hqcard : ∀ y : K.space, (q ⁻¹' {y}).encard = 2 :=
    encard_cocycle_geometric_fiber K ε
  have hπ := isPiecewiseAffineOn_coveringBaseMap K p
  have hproper : ∀ x ∈ Cylinder,
      coveringBaseMap K p (a x) ∈ (boundaryComplex 3 K).space ↔ x.2 = 0 ∨ x.2 = 1 := by
    intro x hx
    have hbd := hπ.mem_boundaryComplex_iff_of_isCoveringMap L K hL hK
      (coveringBaseMap_mapsTo K p) hq (haL hx)
    exact hbd.trans (haproper x hx)
  have hlateinj : InjOn (fun z : Fin 3 → ℝ => coveringBaseMap K p (a (z, 1))) Circle := by
    intro x hx y hy hxy
    have hγeq : γ ⟨x, hx⟩ = γ ⟨y, hy⟩ :=
      Subtype.ext ((halate x hx).symm.trans (hxy.trans (halate y hy)))
    exact congrArg Subtype.val (hγinj hγeq)
  have hends' : Disjoint ((fun z : Fin 3 → ℝ => coveringBaseMap K p (a (z, 0))) '' Circle)
      ((fun z : Fin 3 → ℝ => coveringBaseMap K p (a (z, 1))) '' Circle) := by
    apply hends.mono_right
    rintro y ⟨z, hz, rfl⟩
    exact ⟨⟨z, hz⟩, (halate z hz).symm⟩
  have hclean := late_fiber_unique_of_proper_disjoint_ends Circle
    (coveringBaseMap K p ∘ a) (boundaryComplex 3 K).space hproper hlateinj hends'
  have hloop : projectedLateLoop K L q hq a ha haL = γ := by
    apply ContinuousMap.ext
    intro z
    apply Subtype.ext
    exact (projectedLateLoop_val K L (coveringBaseMap K p) q hq hqval a ha haL z).trans
      (halate z z.property)
  have hnon' : ¬ (projectedLateLoop K L q hq a ha haL).Nullhomotopic := by
    rwa [hloop]
  obtain ⟨k, hk, hkK, hklate, hkproper, hkV⟩ :=
    exists_embedded_annulus_descending_two_cover K hK horK L (coveringBaseMap K p) hπ
      q hq hqval hqcard a ha haL hainj hproper hclean hnon' V hV
  exact ⟨k, hk, hkK, fun z hz => (hklate z hz).trans (halate z hz), hkproper, hkV⟩

end RauzyN4.AnnularCocycleCoverDescent
