import RauzyN4.PartialDoubleSeam

/-! The actual fold transfers the original early-face injection to
the literal seam in the actual partial double. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualPartialDouble

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {K B : Geometry.SimplicialComplex ℝ E}

theorem Data.seam_subset_carrier (D : Data K B) : D.seam.space ⊆ D.complex.space :=
  fun _ hx => D.union_eq.symm.subset (Or.inl (D.inter_eq.symm.subset hx).1)

def Data.seamInclusion (D : Data K B) : C(D.seam.space, D.complex.space) :=
  ContinuousMap.inclusion D.seam_subset_carrier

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

/-- No fundamental-group conclusion about the double is an input.
Its actual fold and the actual first-copy seam parameter pay every
comparison with the original inclusion. -/
theorem Data.seam_fundamentalGroup_injective (D : Data K B) [Finite B.faces]
    (hi : ∀ x : B.space, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion D.seam_source_subset) x))
    (x : D.seam.space) :
    Function.Injective (FundamentalGroup.map D.seamInclusion x) := by
  let e : B.space ≃ₜ D.seam.space := D.seam_pl.homeomorph
  let ec : C(B.space, D.seam.space) := ⟨e, e.continuous⟩
  let f := D.fold.comp D.seamInclusion
  have hcomm : f.comp ec = ContinuousMap.inclusion D.seam_source_subset := by
    apply ContinuousMap.ext
    intro y
    apply Subtype.ext
    exact D.fold_first y (D.seam_source_subset y.property)
  obtain ⟨b, rfl⟩ := e.surjective x
  have he : Function.Bijective (FundamentalGroup.map ec b) :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      e.symm.toHomotopyEquiv ec (fun y => e.symm_apply_apply y) b
  have hcomp : Function.Injective (FundamentalGroup.map (f.comp ec) b) := by
    rw [hcomm]
    exact hi b
  rw [← map_comp] at hcomp
  have hf : Function.Injective (FundamentalGroup.map f (ec b)) := by
    intro u v huv
    obtain ⟨u', rfl⟩ := he.2 u
    obtain ⟨v', rfl⟩ := he.2 v
    exact congrArg (FundamentalGroup.map ec b) (hcomp huv)
  change Function.Injective
    (FundamentalGroup.map (D.fold.comp D.seamInclusion) (ec b)) at hf
  rw [← map_comp] at hf
  intro u v huv
  exact hf (congrArg (FundamentalGroup.map D.fold (D.seamInclusion (ec b))) huv)

end RauzyN4.ActualPartialDouble
