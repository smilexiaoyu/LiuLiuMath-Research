import RauzyN4.AnnularDoubleModel

/-!
The marked original boundary neighborhood and the actual ambient PL
map are transported through the literal second copy of the double.
This supplies both the initial normalizer buffer and the return to the
original finite three-manifold after normalization or surgery.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularDoubleModel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def markedBoundary (N : Geometry.SimplicialComplex ℝ E) (V : Set E) : Set (double 3 N).space :=
  Subtype.val ⁻¹' (inclusion N '' ((boundaryComplex 3 N).space ∩ V))

theorem markedBoundary_subset_wall (N : Geometry.SimplicialComplex ℝ E) (V : Set E) :
    markedBoundary N V ⊆ boundaryWall N :=
  preimage_mono (image_mono inter_subset_left)

/-- A genuine relative boundary neighborhood in the original manifold
becomes a genuine neighborhood in the distinguished wall of its double. -/
theorem markedBoundary_mem_nhdsWithin
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    {x : E} (hx : x ∈ (boundaryComplex 3 N).space)
    {y : (double 3 N).space} (hy : (y : E × E × ℝ) = inclusion N x)
    {V : Set E} (hV : V ∈ 𝓝[(boundaryComplex 3 N).space] x) :
    markedBoundary N V ∈ 𝓝[boundaryWall N] y := by
  let A := glued₂ N (boundaryComplex 3 N) id
  have hι : IsPLHomeomorphOn (inclusion N) N.space A.space := inclusion_isPLHomeomorphOn N
  let r : (double 3 N).space → E := fun z => Function.invFunOn (inclusion N) N.space z
  have hwallA : MapsTo (Subtype.val : (double 3 N).space → E × E × ℝ)
      (boundaryWall N) A.space := by
    intro z hz
    exact hι.image_eq.subset ((image_mono (boundaryComplex_space_subset 3 N)) hz)
  have hwallr : MapsTo r (boundaryWall N) (boundaryComplex 3 N).space := by
    rintro z ⟨a, ha, haz⟩
    have hra : r z = a := by
      change Function.invFunOn (inclusion N) N.space (z : E × E × ℝ) = a
      rw [← haz]
      exact hι.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset 3 N ha)
    rwa [hra]
  have hcont : ContinuousOn r (boundaryWall N) :=
    hι.isPiecewiseAffineOn_invFunOn.continuousOn.comp continuous_subtype_val.continuousOn hwallA
  have hywall : y ∈ boundaryWall N := ⟨x, hx, hy.symm⟩
  have hry : r y = x := by
    change Function.invFunOn (inclusion N) N.space (y : E × E × ℝ) = x
    rw [hy]
    exact hι.bijOn.invOn_invFunOn.1 (boundaryComplex_space_subset 3 N hx)
  have hV' : V ∈ 𝓝[(boundaryComplex 3 N).space] (r y) := hry.symm ▸ hV
  have hpre : r ⁻¹' V ∈ 𝓝[boundaryWall N] y :=
    ((hcont y hywall).tendsto_nhdsWithin hwallr) hV'
  apply Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin hpre)
  rintro z ⟨hz, hrz⟩
  exact ⟨r z, ⟨hwallr hz, hrz⟩, hι.bijOn.invOn_invFunOn.2 (hwallA hz)⟩

/-- The whole returned map is an actual PA map in the original
ambient vector space, with exact copy values and exact wall membership.
Injectivity is equivalent pointwise, so a nonsingular final stage gives
an actual embedded annulus in the original manifold. -/
theorem exists_piecewiseAffine_return
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N) :
    letI := combinatorialChartedSpace (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN)
    ∀ D : RauzyN4.AnnularNormalization.FiniteSurfaceMap (double 3 N).space,
      MapsTo (⇑D) D.domain (copyCarrier N) →
      ∃ f : EuclideanSpace ℝ (Fin 2) → E,
        IsPiecewiseAffineOn f D.domain ∧ MapsTo f D.domain N.space ∧
        (∀ x ∈ D.domain, inclusion N (f x) = (D x : E × E × ℝ)) ∧
        (∀ x ∈ D.domain, f x ∈ (boundaryComplex 3 N).space ↔ D x ∈ boundaryWall N) ∧
        (∀ x ∈ D.domain, ∀ z ∈ D.domain, f x = f z ↔ D x = D z) ∧
        (∀ x ∈ D.domain, ∀ V : Set E, D x ∈ markedBoundary N V → f x ∈ V) := by
  let _ := combinatorialChartedSpace (double 3 N)
    (isCombinatorialManifold_double_succ_succ N hN)
  intro D hDC
  let A := glued₂ N (boundaryComplex 3 N) id
  have hι : IsPLHomeomorphOn (inclusion N) N.space A.space := inclusion_isPLHomeomorphOn N
  let f : EuclideanSpace ℝ (Fin 2) → E :=
    fun x => Function.invFunOn (inclusion N) N.space (D x)
  have hvalPL : IsPiecewiseAffineOn (fun x => (D x : E × E × ℝ)) D.domain :=
    isPiecewiseAffineOn_val_comp_of_isPLOn (double 3 N)
      (isCombinatorialManifold_double_succ_succ N hN) D.domain D.toFun D.isPLOn
  have hvalA : MapsTo (fun x => (D x : E × E × ℝ)) D.domain A.space :=
    fun x hx => hι.image_eq.subset (hDC hx)
  have hfPL : IsPiecewiseAffineOn f D.domain :=
    (hι.isPiecewiseAffineOn_invFunOn.comp hvalPL).mono_of_isPolyhedron
      D.domainData.isPolyhedron (fun x hx => ⟨hx, hvalA hx⟩)
  have hfN : MapsTo f D.domain N.space := fun x hx =>
    hι.symm.bijOn.mapsTo (hvalA hx)
  have hval (x : EuclideanSpace ℝ (Fin 2)) (hx : x ∈ D.domain) :
      inclusion N (f x) = (D x : E × E × ℝ) :=
    hι.bijOn.invOn_invFunOn.2 (hvalA hx)
  refine ⟨f, hfPL, hfN, hval, ?_, ?_, ?_⟩
  · intro x hx
    constructor
    · intro hxb
      exact ⟨f x, hxb, hval x hx⟩
    · rintro ⟨z, hzb, hzx⟩
      have hsame : z = f x := hι.bijOn.injOn
        (boundaryComplex_space_subset 3 N hzb) (hfN hx) (hzx.trans (hval x hx).symm)
      exact hsame ▸ hzb
  · intro x hx z hz
    constructor
    · intro heq
      apply Subtype.ext
      exact (hval x hx).symm.trans ((congrArg (inclusion N) heq).trans (hval z hz))
    · intro heq
      apply hι.bijOn.injOn (hfN hx) (hfN hz)
      exact (hval x hx).trans ((congrArg Subtype.val heq).trans (hval z hz).symm)
  · intro x hx V hxV
    obtain ⟨z, ⟨hzb, hzV⟩, hzx⟩ := hxV
    have hsame : z = f x := hι.bijOn.injOn
      (boundaryComplex_space_subset 3 N hzb) (hfN hx) (hzx.trans (hval x hx).symm)
    exact hsame ▸ hzV

end RauzyN4.AnnularDoubleModel
