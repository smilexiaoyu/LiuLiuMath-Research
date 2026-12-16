import RauzyN4.CollarPositivePush
import RauzyN4.OriginalFaithfulSlabLoopHomotopy
import RauzyN4.RootSurfaceCollar
import RauzyN4.TerminalCollarOrientation

/-!
The same finite slab has an actual positive-time inward push.  Applying it
with time 4t(1-t) makes the actual annular maps relative to the two boundary
faces, while preserving both prescribed end maps pointwise.  No embedding
or product-recognition conclusion is asserted.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.OriginalFaithfulEndSystem

open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open FiniteCapDecomposition OriginalFaithfulTailCollar GeometricEngulfingGoal

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
local instance relativeAnnulusDecidableEq : DecidableEq R3Coordinates := Classical.decEq _

variable {O : Set SphereThree} {hO : ControlledDomain O} {p : SphereThree}
  {hp : p ∉ O}

/-- The collar is produced on the entire actual boundary complex at once;
its two components need not be treated as one connected surface. -/
theorem SlabTriangulation.exists_coordinate_positive_push
    {d : System O hO p hp} {j k : ℕ} {i : Index O}
    (N : SlabTriangulation d j k i) (hjk : j < k) :
    ∃ r : C(I × N.complex.space, N.complex.space),
      (∀ x, r (0, x) = x) ∧
      ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∈ interior N.complex.space := by
  let L := boundaryComplex 3 N.complex
  letI : Finite L.faces := (boundaryComplex_faces_finite 3 N.complex).to_subtype
  letI : CompactSpace L.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  have hL : IsCombinatorialManifold 2 L :=
    isCombinatorialManifold_boundaryComplex N.complex N.manifold
  obtain ⟨c⟩ := RootSurfaceCollar.exists_collar L hL (by simp [R3Coordinates])
    univ isOpen_univ (subset_univ _)
  let cE : ThreeManifold.TwoSidedCollar (Subtype.val : L.space → R3Coordinates) := {
    toFun := Subtype.val ∘ c.toFun
    isOpenEmbedding_toFun := isOpen_univ.isOpenEmbedding_subtypeVal.comp
      c.isOpenEmbedding_toFun
    zero_eq := fun s => congrArg Subtype.val (c.zero_eq s)
  }
  have hfront : frontier N.complex.space = Set.range (Subtype.val : L.space → R3Coordinates) := by
    rw [Subtype.range_val]
    exact frontier_space_eq_boundaryComplex_space_of_finrank
      (by simp [R3Coordinates]) N.complex N.manifold
  have hzero (q : L.space × ℝ) : cE.toFun q ∈ frontier N.complex.space ↔ q.2 = 0 := by
    rw [hfront]
    constructor
    · rintro ⟨s, hs⟩
      have he := cE.isOpenEmbedding_toFun.injective ((cE.zero_eq s).trans hs)
      exact (congrArg Prod.snd he).symm
    · intro hq
      rw [show q = (q.1, 0) from Prod.ext rfl hq, cE.zero_eq]
      exact ⟨q.1, rfl⟩
  have hreg : closure (interior N.complex.space) = N.complex.space := by
    rw [N.space_eq]
    exact d.slab_coordinate_regular hjk i
  obtain ⟨cOut, _, hside⟩ := TerminalCollarOrientation.exists_outward_collar cE hreg hzero
  exact ⟨CollarPositivePush.inwardMap cOut hfront.subset hside,
    CollarPositivePush.inwardMap_zero cOut hfront.subset hside,
    CollarPositivePush.inwardMap_positive cOut hfront.subset hside⟩

/-- Every positive time enters the interior of the same literal slab in
the original sphere.  The triangulation and collar are chosen internally. -/
theorem System.exists_positive_inward_push (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O) :
    ∃ r : C(I × d.slab j k i, d.slab j k i),
      (∀ x, r (0, x) = x) ∧
      ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∈ interior (d.slab j k i) := by
  obtain ⟨N⟩ := d.exists_slabTriangulation hjk i
  obtain ⟨r, hr0, hrpos⟩ := N.exists_coordinate_positive_push hjk
  let e := N.carrierHomeomorph
  let R : C(I × d.slab j k i, d.slab j k i) :=
    ⟨fun q => e (r (q.1, e.symm q.2)),
      e.continuous.comp (r.continuous.comp
        (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)))⟩
  refine ⟨R, ?_, ?_⟩
  · intro x
    change e (r (0, e.symm x)) = x
    rw [hr0, e.apply_symm_apply]
  · intro t ht x
    change coordinateChart p (r (t, e.symm x)).val ∈ interior (d.slab j k i)
    exact (congrArg interior N.original_image).subset
      ((coordinateChart_open p).isOpenMap.image_interior_subset N.complex.space
        ⟨(r (t, e.symm x)).val, hrpos t ht (e.symm x), rfl⟩)

private def endpointBump (t : I) : I :=
  ⟨4 * t.val * (1 - t.val), by
    have hmul := mul_nonneg t.property.1 (sub_nonneg.mpr t.property.2)
    have hsq := sq_nonneg (2 * t.val - 1)
    constructor <;> nlinarith [t.property.1, t.property.2]⟩

private theorem continuous_endpointBump : Continuous endpointBump :=
  (((continuous_const.mul continuous_subtype_val).mul
    (continuous_const.sub continuous_subtype_val))).subtype_mk _

private theorem endpointBump_zero : endpointBump 0 = 0 := by
  apply Subtype.ext
  norm_num [endpointBump]

private theorem endpointBump_one : endpointBump 1 = 0 := by
  apply Subtype.ext
  norm_num [endpointBump]

private theorem endpointBump_positive (t : I) (h0 : 0 < t.val) (h1 : t.val < 1) :
    0 < (endpointBump t).val :=
  mul_pos (mul_pos (by norm_num) h0) (sub_pos.mpr h1)

/-- The cylinder interior enters the same slab interior, with both end
maps unchanged pointwise.  This is the relative-boundary condition only. -/
theorem System.exists_relative_annular_map (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (γ : freeLoop (d.newSurface k i)) :
    ∃ δ : freeLoop (d.newSurface j i),
      ∃ H : C(I × loopCircle, d.slab j k i),
        (∀ θ, H (0, θ) = d.earlyBoundaryToSlab hjk i (δ θ)) ∧
        (∀ θ, H (1, θ) = d.lateBoundaryToSlab hjk i (γ θ)) ∧
        (∀ t : I, 0 < t.val → t.val < 1 →
          ∀ θ, (H (t, θ)).val ∈ interior (d.slab j k i)) := by
  obtain ⟨δ, H, hH0, hH1⟩ := d.exists_annular_map hjk i γ
  obtain ⟨r, hr0, hrpos⟩ := d.exists_positive_inward_push hjk i
  let H' : C(I × loopCircle, d.slab j k i) :=
    ⟨fun q => r (endpointBump q.1, H q),
      r.continuous.comp ((continuous_endpointBump.comp continuous_fst).prodMk H.continuous)⟩
  refine ⟨δ, H', ?_, ?_, ?_⟩
  · intro θ
    change r (endpointBump 0, H (0, θ)) = _
    rw [endpointBump_zero, hr0, hH0]
  · intro θ
    change r (endpointBump 1, H (1, θ)) = _
    rw [endpointBump_one, hr0, hH1]
  · intro t h0 h1 θ
    exact hrpos (endpointBump t) (endpointBump_positive t h0 h1) (H (t, θ))

/-- Exact boundary preimage, in addition to the specified end values. -/
theorem System.exists_annular_map_exact_boundary (d : System O hO p hp)
    {j k : ℕ} (hjk : j < k) (i : Index O)
    (γ : freeLoop (d.newSurface k i)) :
    ∃ δ : freeLoop (d.newSurface j i),
      ∃ H : C(I × loopCircle, d.slab j k i),
        (∀ θ, H (0, θ) = d.earlyBoundaryToSlab hjk i (δ θ)) ∧
        (∀ θ, H (1, θ) = d.lateBoundaryToSlab hjk i (γ θ)) ∧
        (∀ q, (H q).val ∈ frontier (d.slab j k i) ↔ q.1 = 0 ∨ q.1 = 1) := by
  obtain ⟨δ, H, hH0, hH1, hHi⟩ := d.exists_relative_annular_map hjk i γ
  refine ⟨δ, H, hH0, hH1, ?_⟩
  intro q
  constructor
  · intro hf
    by_cases h0 : q.1 = 0
    · exact Or.inl h0
    by_cases h1 : q.1 = 1
    · exact Or.inr h1
    have ht0 : 0 < q.1.val := by
      rcases eq_or_lt_of_le q.1.property.1 with he | he
      · exact False.elim (h0 (Subtype.ext he.symm))
      · exact he
    have ht1 : q.1.val < 1 := by
      rcases eq_or_lt_of_le q.1.property.2 with he | he
      · exact False.elim (h1 (Subtype.ext he))
      · exact he
    exact False.elim (hf.2 (hHi q.1 ht0 ht1 q.2))
  · rintro (h0 | h1)
    · rw [show q = (0, q.2) from Prod.ext h0 rfl, hH0]
      exact (d.slab_frontier hjk i).symm.subset (Or.inl (δ q.2).property)
    · rw [show q = (1, q.2) from Prod.ext h1 rfl, hH1]
      exact (d.slab_frontier hjk i).symm.subset (Or.inr (γ q.2).property)

/-- Original terminal-branch inputs produce the same system and actual
relative annular maps.  Neither the system nor an inward push is an input. -/
theorem original_terminal_relative_annular_maps
    (O : Set SphereThree) (hO : ControlledDomain O) (p : SphereThree) (hp : p ∉ O)
    (hSF : ChartwiseSphereFilling O) (hno : ¬ BallEngulfing O p) :
    ∃ d : System O hO p hp, ∀ j k : ℕ, ∀ hjk : j < k, ∀ i : Index O,
      ∀ γ : freeLoop (d.newSurface k i),
        ∃ δ : freeLoop (d.newSurface j i),
          ∃ H : C(I × loopCircle, d.slab j k i),
            (∀ θ, H (0, θ) = d.earlyBoundaryToSlab hjk i (δ θ)) ∧
            (∀ θ, H (1, θ) = d.lateBoundaryToSlab hjk i (γ θ)) ∧
            (∀ q, (H q).val ∈ frontier (d.slab j k i) ↔ q.1 = 0 ∨ q.1 = 1) := by
  obtain ⟨d⟩ := exists_system O hO p hp hSF hno
  exact ⟨d, fun _ _ hjk i γ => d.exists_annular_map_exact_boundary hjk i γ⟩

end RauzyN4.OriginalFaithfulEndSystem
