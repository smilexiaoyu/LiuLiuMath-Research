import RauzyN4.InfiniteProductGluing
import RauzyN4.OriginalFaithfulSlabExhaustion
import RauzyN4.OriginalOuterExhaustionGeometry
import DifferentialGeometry.Topology.PiecewiseLinear.VertexChart

/-!
Every product hypothesis below concerns a literal consecutive compact slab
of the given actual System. All seam parametrizations and the entire tail
product are constructed, not passed in as hypotheses.
-/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem
open SphericalCoreDomains FiniteCapDecomposition OriginalPLSurfaceCore
open OriginalSurfaceCoreExhaustion OriginalComplementComponents
open OriginalIncompressibleEndSurfaces OriginalFaithfulTailCollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
local instance slabProductsDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

abbrev SlabInterval := InfiniteProductGluing.I

theorem System.boundaryWithin_compact (d : System O hO p hp)
    (j : ℕ) (i : Index O) : IsCompact (d.boundaryWithin j i) := by
  apply (OriginalOuterExhaustionGeometry.compact_relative_carrier O (d.original j i)
    (d.original_compact j i) (d.original_subset_domain j i)).of_isClosed_subset
  · rw [← d.frontier_openTailWithin j i]
    exact isClosed_frontier
  · exact fun _ hx => d.new_surface_subset_original j i hx

def System.boundaryWithinHomeomorph (d : System O hO p hp)
    (j : ℕ) (i : Index O) : d.boundaryWithin j i ≃ₜ d.newSurface j i :=
  ((Topology.IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : O → SphereThree)).homeomorphImage
    (d.boundaryWithin j i)).trans (Homeomorph.setCongr (d.boundaryWithin_image j i))

/-- The actual surface atlas is paid from its finite PL boundary complex. -/
def System.boundaryWithinChartedSpace (d : System O hO p hp)
    (j : ℕ) (i : Index O) : ChartedSpace (EuclideanSpace ℝ (Fin 2)) (d.boundaryWithin j i) := by
  let C := (d.core j i).state.core.complex
  let t := d.newIndex j i
  let L := connectedComponentComplex (boundaryComplex 3 C) t
  letI : Finite (boundaryComplex 3 C).faces := (boundaryComplex_faces_finite 3 C).to_subtype
  letI : Finite L.faces := (connectedComponentComplex_faces_finite (boundaryComplex 3 C) t).to_subtype
  have hL : IsCombinatorialManifold 2 L :=
    (isCombinatorialManifold_boundaryComplex C (d.core j i).state.core.manifold).connectedComponentComplex t
  letI : ChartedSpace (EuclideanSpace ℝ (Fin 2)) L.space := combinatorialChartedSpace L hL
  let e : L.space ≃ₜ d.newSurface j i :=
    (coordinateChart_open p).isEmbedding.homeomorphImage L.space
  exact (e.trans (d.boundaryWithinHomeomorph j i).symm).chartedSpace

/-- The geometric input still to be produced: a genuine product of the
actual slab, with its lower face fixed and its upper face exactly marked.
No whole-tail product or seam compatibility is a field. -/
structure System.MarkedSlabProduct (d : System O hO p hp) (j : ℕ) (i : Index O) where
  product : (d.boundaryWithin j i × SlabInterval) ≃ₜ d.slabWithin j (j + 1) i
  lower : ∀ s, (product (s, InfiniteProductGluing.zero)).val = s.val
  upper : range (fun s => (product (s, InfiniteProductGluing.one)).val) =
    d.boundaryWithin (j + 1) i

/-- A product with only its two actual boundary sets identified. The
pointwise lower marking is derived below by reparametrizing the surface. -/
structure System.BoundarySlabProduct (d : System O hO p hp) (j : ℕ) (i : Index O) where
  product : (d.boundaryWithin j i × SlabInterval) ≃ₜ d.slabWithin j (j + 1) i
  lower : range (fun s => (product (s, InfiniteProductGluing.zero)).val) =
    d.boundaryWithin j i
  upper : range (fun s => (product (s, InfiniteProductGluing.one)).val) =
    d.boundaryWithin (j + 1) i

namespace System.BoundarySlabProduct

variable {d : System O hO p hp} {j : ℕ} {i : Index O}

def lowerParam (a : d.BoundarySlabProduct j i) :
    d.boundaryWithin j i ≃ₜ d.boundaryWithin j i :=
  ((Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : d.slabWithin j (j + 1) i → O)).comp
      (a.product.isEmbedding.comp (isEmbedding_prodMkLeft InfiniteProductGluing.zero))).toHomeomorph.trans
        (Homeomorph.setCongr a.lower)

theorem lowerParam_val (a : d.BoundarySlabProduct j i) (s : d.boundaryWithin j i) :
    (a.lowerParam s).val = (a.product (s, InfiniteProductGluing.zero)).val := rfl

/-- Lower-face normalization does not require any extension theorem. -/
def marked (a : d.BoundarySlabProduct j i) : d.MarkedSlabProduct j i where
  product := (a.lowerParam.symm.prodCongr (Homeomorph.refl SlabInterval)).trans a.product
  lower := by
    intro s
    change (a.product (a.lowerParam.symm s, InfiniteProductGluing.zero)).val = s.val
    rw [← a.lowerParam_val, Homeomorph.apply_symm_apply]
  upper := by
    change range ((fun s => (a.product (s, InfiniteProductGluing.one)).val) ∘
      a.lowerParam.symm) = _
    rw [range_comp, a.lowerParam.symm.surjective.range_eq, image_univ]
    exact a.upper

end System.BoundarySlabProduct

namespace System.MarkedSlabProduct

variable {d : System O hO p hp} {j : ℕ} {i : Index O}

/-- The upper boundary parametrization follows from the actual product map. -/
def upperParam (a : d.MarkedSlabProduct j i) :
    d.boundaryWithin j i ≃ₜ d.boundaryWithin (j + 1) i :=
  ((Topology.IsEmbedding.subtypeVal :
    IsEmbedding (Subtype.val : d.slabWithin j (j + 1) i → O)).comp
      (a.product.isEmbedding.comp (isEmbedding_prodMkLeft InfiniteProductGluing.one))).toHomeomorph.trans
        (Homeomorph.setCongr a.upper)

theorem upperParam_val (a : d.MarkedSlabProduct j i) (s : d.boundaryWithin j i) :
    (a.upperParam s).val = (a.product (s, InfiniteProductGluing.one)).val := rfl

end System.MarkedSlabProduct

namespace System

variable (d : System O hO p hp) (j : ℕ) (i : Index O)
  (a : ∀ n : ℕ, d.MarkedSlabProduct (j + n) i)

/-- Recursive matching is only a change in the surface coordinate. -/
def slabFrames : ∀ n : ℕ, d.boundaryWithin j i ≃ₜ d.boundaryWithin (j + n) i :=
  fun n => Nat.rec
    (motive := fun n => d.boundaryWithin j i ≃ₜ d.boundaryWithin (j + n) i)
    (Homeomorph.refl _) (fun n e => e.trans (a n).upperParam) n

def matchedSlabMap (n : ℕ) (x : d.boundaryWithin j i × SlabInterval) : O :=
  ((a n).product (d.slabFrames j i a n x.1, x.2)).val

theorem matchedSlabMap_continuous (n : ℕ) : Continuous (d.matchedSlabMap j i a n) :=
  continuous_subtype_val.comp ((a n).product.continuous.comp
    (((d.slabFrames j i a n).continuous.comp continuous_fst).prodMk continuous_snd))

theorem matchedSlabMap_injective (n : ℕ) :
    Function.Injective (d.matchedSlabMap j i a n) := by
  intro x y hxy
  have h := (a n).product.injective (Subtype.ext hxy)
  have hfirst : d.slabFrames j i a n x.1 = d.slabFrames j i a n y.1 :=
    congrArg (fun z : d.boundaryWithin (j + n) i × SlabInterval => z.1) h
  have hsecond : x.2 = y.2 :=
    congrArg (fun z : d.boundaryWithin (j + n) i × SlabInterval => z.2) h
  exact Prod.ext ((d.slabFrames j i a n).injective hfirst) hsecond

theorem matchedSlabMap_range (n : ℕ) :
    range (d.matchedSlabMap j i a n) = d.slabWithin (j + n) (j + n + 1) i := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact ((a n).product _).property
  · intro hx
    obtain ⟨y, hy⟩ := (a n).product.surjective ⟨x, hx⟩
    refine ⟨((d.slabFrames j i a n).symm y.1, y.2), ?_⟩
    change ((a n).product ((d.slabFrames j i a n)
      ((d.slabFrames j i a n).symm y.1), y.2)).val = x
    rw [Homeomorph.apply_symm_apply]
    exact congrArg Subtype.val hy

theorem matchedSlabMap_upper_range (n : ℕ) :
    range (fun s => d.matchedSlabMap j i a n (s, InfiniteProductGluing.one)) =
      d.boundaryWithin (j + n + 1) i := by
  change range ((fun s => ((a n).product (s, InfiniteProductGluing.one)).val) ∘
    d.slabFrames j i a n) = _
  rw [range_comp, (d.slabFrames j i a n).surjective.range_eq, image_univ]
  exact (a n).upper

theorem matchedSlabMap_seam (n : ℕ) (s : d.boundaryWithin j i) :
    d.matchedSlabMap j i a (n + 1) (s, InfiniteProductGluing.zero) =
      d.matchedSlabMap j i a n (s, InfiniteProductGluing.one) := by
  change ((a (n + 1)).product
    (d.slabFrames j i a (n + 1) s, InfiniteProductGluing.zero)).val = _
  rw [(a (n + 1)).lower]
  exact (a n).upperParam_val (d.slabFrames j i a n s)

theorem matchedSlabMap_adjacent (n : ℕ) :
    range (d.matchedSlabMap j i a n) ∩ range (d.matchedSlabMap j i a (n + 1)) =
      range (fun s => d.matchedSlabMap j i a n (s, InfiniteProductGluing.one)) := by
  rw [d.matchedSlabMap_range, d.matchedSlabMap_range,
    d.matchedSlabMap_upper_range]
  exact d.adjacentSlabsWithin_inter (j + n) i

theorem matchedSlabMap_separated (m n : ℕ) (hmn : m + 1 < n) :
    Disjoint (range (d.matchedSlabMap j i a m)) (range (d.matchedSlabMap j i a n)) := by
  rw [d.matchedSlabMap_range, d.matchedSlabMap_range]
  exact d.slabsWithin_disjoint_of_gap (by omega : j + m + 1 < j + n) i

theorem matchedSlabMap_locallyFinite :
    LocallyFinite (fun n => range (d.matchedSlabMap j i a n)) := by
  simpa only [d.matchedSlabMap_range] using d.adjacentSlabsWithin_locallyFinite j i

theorem matchedSlabMap_cover :
    (⋃ n, range (d.matchedSlabMap j i a n)) = d.closedTailWithin j i := by
  simpa only [d.matchedSlabMap_range] using d.adjacentSlabsWithin_union j i

/-- The full actual tail product, constructed from the individual actual
marked slab products. -/
def closedTailRayProduct :
    (d.boundaryWithin j i × InfiniteProductGluing.Ray) ≃ₜ d.closedTailWithin j i := by
  letI : CompactSpace (d.boundaryWithin j i) :=
    isCompact_iff_compactSpace.mp (d.boundaryWithin_compact j i)
  exact (InfiniteProductGluing.productHomeomorph (d.matchedSlabMap j i a)
    (d.matchedSlabMap_seam j i a) (d.matchedSlabMap_injective j i a)
    (d.matchedSlabMap_adjacent j i a) (d.matchedSlabMap_separated j i a)
    (d.matchedSlabMap_continuous j i a) (d.matchedSlabMap_locallyFinite j i a)).trans
      (Homeomorph.setCongr (d.matchedSlabMap_cover j i a))

end System
end RauzyN4.OriginalFaithfulEndSystem
