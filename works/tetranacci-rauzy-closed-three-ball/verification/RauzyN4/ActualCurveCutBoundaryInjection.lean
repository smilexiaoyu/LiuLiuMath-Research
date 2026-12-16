import RauzyN4.ActualCurveProductTopology
import RauzyN4.CollaredSeamInjection
import RauzyN4.SurfaceBoundaryCircleInjection

/-!
The new boundary circles of a nonseparating actual surface cut are
internally detected in that same cut.  Thus the actual cut includes
injectively into the original surface, without assuming the original
core circle is already essential.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualCurveCutBoundaryInjection

open ActualCurveProductTopology ActualSurfaceProductTopology
open AnnularPrismClosedCut AnnularPrismHalfCollars
open SurfaceBoundaryCircleInjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private theorem map_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_bijective {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T] (e : S ≃ₜ T) (x : S) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective
    (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl) at h
  have hm : FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(S, T)) rfl =
      FundamentalGroup.map (⟨e, e.continuous⟩ : C(S, T)) x := by
    apply MonoidHom.ext
    intro p
    simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
    rfl
  rwa [hm] at h

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {N : Geometry.SimplicialComplex ℝ E} {A : Geometry.SimplicialComplex ℝ F}
  [Finite A.faces] {f : F × ℝ → E} {W : Set E}
  (T : Data N A f)
  (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
  (hWN : W ⊆ N.space)

def endCircle (i : Bool) : Set E := f '' (A.space ×ˢ {(seamTime i : ℝ)})

private theorem end_subset_product (i : Bool) :
    A.space ×ˢ {(seamTime i : ℝ)} ⊆ A.space ×ˢ Icc (0 : ℝ) 1 := by
  intro p hp
  exact ⟨hp.1, (show p.2 = (seamTime i : ℝ) from hp.2).symm ▸ (seamTime i).property⟩

include hf in
private theorem end_parameter (hA : IsPLSphere 1 A.space) (i : Bool) :
    IsPLHomeomorphOn (fun x => f (x, (seamTime i : ℝ))) A.space (endCircle (A := A) (f := f) i) :=
  (hA.isPolyhedron.isPLHomeomorphOn_prod_const (seamTime i : ℝ)).trans
    (hf.restrict (isPolyhedron_prod_singleton hA.isPolyhedron (seamTime i : ℝ))
      (end_subset_product i))

include hf in
theorem end_circle (hA : IsPLSphere 1 A.space) (i : Bool) :
    IsPLSphere 1 (endCircle (A := A) (f := f) i) := hA.of_isPLHomeomorphOn (end_parameter hf hA i)

theorem end_boundary (i : Bool) :
    endCircle (A := A) (f := f) i ⊆ (boundaryComplex 2 T.cut.remainder).space := by
  rw [T.cut.remainder_boundary]
  rintro x ⟨p, hp, rfl⟩
  refine Or.inr ⟨p, ⟨hp.1, ?_⟩, rfl⟩
  have ht : p.2 = (seamTime i : ℝ) := hp.2
  rw [ht]
  cases i <;> norm_num

include hf in
theorem end_disjoint (i : Bool) :
    Disjoint (endCircle (A := A) (f := f) i) (endCircle (A := A) (f := f) (!i)) := by
  apply disjoint_left.mpr
  rintro x ⟨p, hp, hpx⟩ ⟨q, hq, hqx⟩
  have he := hf.bijOn.injOn (end_subset_product i hp)
    (end_subset_product (!i) hq) (hpx.trans hqx.symm)
  have ht : (seamTime i : ℝ) = (seamTime (!i) : ℝ) :=
    (show p.2 = (seamTime i : ℝ) from hp.2).symm.trans
      ((congrArg Prod.snd he).trans (show q.2 = (seamTime (!i) : ℝ) from hq.2))
  cases i <;> norm_num at ht

/-- Both edge injections are paid by the literal new boundary circles
of the finite remainder, each with the other new circle as witness. -/
theorem cut_seams_injective
    (hA : IsPLSphere 1 A.space) (hRconn : IsPreconnected T.cut.remainder.space)
    (i : Bool) (a : A.space) :
    Function.Injective (FundamentalGroup.map
      (CollaredSeamInjection.cutSeam (productWithinHomeomorph N A hf hWN) i) a) := by
  letI : Finite T.cut.remainder.faces := T.cut.finite_remainder.to_subtype
  let J := endCircle (A := A) (f := f) i
  have hJ := end_circle hf hA i
  have hJB := end_boundary T i
  have hJR : J ⊆ T.cut.remainder.space := hJB.trans (boundaryComplex_space_subset 2 _)
  have hother : ((boundaryComplex 2 T.cut.remainder).space \ J).Nonempty := by
    obtain ⟨y, hy⟩ := (end_circle hf hA (!i)).nonempty
    exact ⟨y, end_boundary T (!i) hy, fun hyJ => disjoint_left.mp (end_disjoint hf i) hyJ hy⟩
  let ep : A.space ≃ₜ J := (end_parameter hf hA i).homeomorph
  let m : C(A.space, T.cut.remainder.space) :=
    (circleInclusion T.cut.remainder hJR).comp (⟨ep, ep.continuous⟩ : C(_, _))
  have hm : Function.Injective (FundamentalGroup.map m a) := by
    change Function.Injective (FundamentalGroup.map
      ((circleInclusion T.cut.remainder hJR).comp
        (⟨ep, ep.continuous⟩ : C(_, _))) a)
    rw [← map_comp]
    exact (circle_inclusion_injective_of_other_boundary_point T.cut.remainder
      T.cut.remainder_manifold hRconn hJ hJB hother (ep a)).comp
        (homeomorph_bijective ep a).1
  let er := T.remainderHomeomorph hf hWN
  let erC : C(T.cut.remainder.space,
      ↥((band (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))ᶜ)) := ⟨er, er.continuous⟩
  have heq : erC.comp m =
      CollaredSeamInjection.cutSeam (productWithinHomeomorph N A hf hWN) i := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  have hcomp : Function.Injective (FundamentalGroup.map (erC.comp m) a) := by
    rw [← map_comp]
    exact (homeomorph_bijective er (m a)).1.comp hm
  exact Eq.mp (congrArg (fun k : C(A.space,
    ↥((band (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))ᶜ)) =>
      Function.Injective (FundamentalGroup.map k a)) heq) hcomp

def remainderInclusion : C(T.cut.remainder.space, N.space) :=
  ⟨inclusion T.cut.remainder_subset, continuous_inclusion T.cut.remainder_subset⟩

/-- The actual finite cut, with its exact old boundary retained,
includes injectively into the original surface whenever the original
core complement is connected. -/
theorem remainder_injective_of_nonseparating_core [Finite N.faces]
    (hA : IsPLSphere 1 A.space) (a0 : A.space)
    (hcore : IsPreconnected (level (productWithinHomeomorph N A hf hWN) (1 / 2))ᶜ)
    (x : T.cut.remainder.space) :
    Function.Injective (FundamentalGroup.map (remainderInclusion T) x) := by
  let e := productWithinHomeomorph N A hf hWN
  letI : CompactSpace A.space := isCompact_iff_compactSpace.mp (isPolyhedron_space A).isCompact
  letI : PathConnectedSpace A.space := isPathConnected_iff_pathConnectedSpace.mp hA.isPathConnected_one
  have hRpath := T.remainder_pathConnected_of_nonseparating_core hf hWN a0 hcore
  letI : PathConnectedSpace T.cut.remainder.space := isPathConnected_iff_pathConnectedSpace.mp hRpath
  let er := T.remainderHomeomorph hf hWN
  letI : PathConnectedSpace ↥((band e (1 / 4) (3 / 4))ᶜ) :=
    er.surjective.pathConnectedSpace er.continuous
  have hPpath : IsPathConnected (band e (1 / 4) (3 / 4))ᶜ :=
    isPathConnected_iff_pathConnectedSpace.mpr inferInstance
  have hseams : ∀ i a, Function.Injective (FundamentalGroup.map
      (CollaredSeamInjection.cutSeam e i) a) :=
    fun i a => cut_seams_injective T hf hWN hA hRpath.isConnected.isPreconnected i a
  have hP := CollaredSeamInjection.closed_cut_inclusion_injective_of_cut_seams_and_connected_cut
    e a0 T.complement_closed hPpath (T.complement_cover hf)
      (T.complement_end_trace hf hWN) hseams
  let erC : C(T.cut.remainder.space, ↥((band e (1 / 4) (3 / 4))ᶜ)) := ⟨er, er.continuous⟩
  have h := (hP (er x)).comp (homeomorph_bijective er x).1
  change Function.Injective ((FundamentalGroup.map (subsetToAmbient (band e (1 / 4) (3 / 4))ᶜ)
    (erC x)).comp (FundamentalGroup.map erC x)) at h
  rw [map_comp] at h
  exact h

end RauzyN4.ActualCurveCutBoundaryInjection
