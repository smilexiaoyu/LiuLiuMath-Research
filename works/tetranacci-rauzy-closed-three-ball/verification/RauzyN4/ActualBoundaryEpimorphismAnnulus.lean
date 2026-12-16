import RauzyN4.ActualHomotopyAnnulus
import RauzyN4.SurfaceInteriorPLLoop

/-!
The marked annulus needed at every stage of a cut hierarchy, produced
from the actual early boundary epimorphism in the current carrier.
No early representative, inward push, homotopy, proper annular map,
normalization, covering tower, or surgery outcome is supplied.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualBoundaryEpimorphismAnnulus

open AnnularTowerTopEmbedding

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1
private abbrev Early : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ ({0} : Set ℝ)
local instance : DecidableEq E3 := Classical.decEq _

def horizontalInclusion (K A : Geometry.SimplicialComplex ℝ E3)
    (hABd : A.space ⊆ (boundaryComplex 3 K).space) : C(A.space, K.space) :=
  ContinuousMap.inclusion (hABd.trans (boundaryComplex_space_subset 3 K))

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The entire annulus is in the original current carrier, with the
late loop fixed pointwise and with no point on an old closed wall. -/
theorem exists_actual_annulus
    (K A : Geometry.SimplicialComplex ℝ E3) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hKconn : IsConnected K.space)
    (hA : IsCombinatorialManifoldWithBoundary 2 A)
    (hABd : A.space ⊆ (boundaryComplex 3 K).space)
    (x₀ : A.space)
    (hsurj : Function.Surjective
      (FundamentalGroup.map (horizontalInclusion K A hABd) x₀))
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (e₀ : loopCircle ≃ₜ J.space)
    (e : (Fin 3 → ℝ) → F) (he : IsPLHomeomorphOn e Circle J.space)
    (b : F → E3) (hb : IsPiecewiseAffineOn b J.space)
    (hbBd : MapsTo b J.space (boundaryComplex 3 K).space) (hbinj : InjOn b J.space)
    {z₀ : Circle} (q : Path z₀ z₀)
    (hnon : ¬ (q.map ((ActualHomotopyAnnulus.boundaryMap K J b hb hbBd).comp
      (circleMap J e he)).continuous).Homotopic
      (Path.refl (ActualHomotopyAnnulus.boundaryMap K J b hb hbBd (circleMap J e he z₀))))
    (H₁ Walls : Set E3) (hLateClosed : IsClosed H₁) (hWalls : IsClosed Walls)
    (hdis : Disjoint A.space H₁)
    (hcover : (boundaryComplex 3 K).space ⊆ A.space ∪ H₁ ∪ Walls)
    (hWallsBd : Walls ⊆ (boundaryComplex 3 K).space)
    (hAWalls : A.space ∩ Walls ⊆ (boundaryComplex 2 A).space)
    (hlate : MapsTo b J.space (H₁ \ Walls)) :
    ∃ k : (Fin 3 → ℝ) × ℝ → E3,
      IsPLHomeomorphOn k Cylinder (k '' Cylinder) ∧ MapsTo k Cylinder K.space ∧
      (∀ z ∈ Circle, k (z, 1) = b (e z)) ∧
      MapsTo k Early (A.space \ Walls) ∧ Disjoint (k '' Cylinder) Walls ∧
      (∀ z ∈ Cylinder, k z ∈ (boundaryComplex 3 K).space ↔ z.2 = 0 ∨ z.2 = 1) := by
  have hcompact := (isPolyhedron_space K).isCompact
  obtain ⟨T, _, hTcard, hKT⟩ := exists_affineIndependent_openSimplex_superset 3
    (by simp [E3]) hcompact.isBounded
  have hor : IsOrientable 3 K := isOrientable_of_space_subset_convexHull K hK T hTcard
    (hKT.trans (openSimplex_subset_convexHull T))
  let L := boundaryComplex 3 K
  letI : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex K hK
  have hLor : IsOrientable 2 L := IsOrientable.boundary K hK hor
  letI : PathConnectedSpace K.space := isPathConnected_iff_pathConnectedSpace.mp
    (SimplicialComplex.isPathConnected_geometricSpace K hKconn)
  let c : C(A.space, K.space) := horizontalInclusion K A hABd
  let γ : C(J.space, K.space) := ActualHomotopyAnnulus.boundaryMap K J b hb hbBd
  obtain ⟨a, ha, hamap, haavoid, H, hHend₀, hHend₁⟩ :=
    SurfaceInteriorPLLoop.exists_interior_pl_representative L A hL hLor hA hABd
      c x₀ hsurj J e₀ γ
  have haBd : MapsTo a J.space (boundaryComplex 3 K).space :=
    fun _ hx => hABd (hamap hx)
  have hearly : MapsTo a J.space (A.space \ Walls) := by
    intro x hx
    exact ⟨hamap hx, fun hw => haavoid x hx (hAWalls ⟨hamap hx, hw⟩)⟩
  exact ActualHomotopyAnnulus.exists_embedding_avoiding_walls K hK hor J e₀ e he
    a b ha hb haBd hbBd hbinj H
    (fun x => congrArg Subtype.val (hHend₀ x))
    (fun x => congrArg Subtype.val (hHend₁ x)) q hnon
    A.space H₁ Walls (isPolyhedron_space A).isClosed hLateClosed hWalls hdis hcover hWallsBd hearly hlate

end RauzyN4.ActualBoundaryEpimorphismAnnulus
