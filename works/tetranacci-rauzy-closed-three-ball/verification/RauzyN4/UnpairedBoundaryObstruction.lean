import RauzyN4.UnpairedQuotientPatch
import DifferentialGeometry.Topology.InvarianceOfDomainManifold
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Geometry.Manifold.Instances.Real

/-! A genuine unpaired boundary point of the raw disk quotient obstructs
ANY atlas modelled on the whole plane. The obstruction is invariance of
domain applied to a literal chart, not an assumed boundary classification. -/
noncomputable section
open Set Topology
open scoped Manifold ContinuousMap
namespace RauzyN4.UnpairedBoundaryObstruction
open CanonicalRim UnpairedQuotientPatch
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

abbrev Plane := EuclideanSpace ℝ (Fin 2)

theorem disk_boundary_no_openEmbedding
    (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]
    (U : Set Disk) (u : U) (hu : ‖(u.val:ℂ)‖=1)
    (g : U → S) (hg : IsOpenEmbedding g) : False := by
  letI : Nonempty U := ⟨u⟩
  let e := hg.toOpenPartialHomeomorph g
  let c := chartAt Plane (g u)
  let a := e.trans c
  have hua : u ∈ a.source := by
    change u ∈ e.source ∧ e u ∈ c.source
    constructor
    · exact Set.mem_univ _
    · exact mem_chart_source Plane (g u)
  let F : Plane → ℂ := fun v => ((a.symm v).val:ℂ)
  have hc : ContinuousOn F a.target :=
    continuous_subtype_val.comp_continuousOn
      (continuous_subtype_val.comp_continuousOn a.continuousOn_symm)
  have hi : InjOn F a.target := by
    intro x hx y hy he
    apply a.symm.injOn hx hy
    exact Subtype.ext (Subtype.ext he)
  have hopen : IsOpen (F '' a.target) :=
    DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq
      (by simp [Plane]) a.open_target hc hi
  have hmem : (u.val:ℂ) ∈ F '' a.target := by
    refine ⟨a u,a.map_source hua,?_⟩
    exact congrArg (fun x : U => (x.val:ℂ)) (a.left_inv hua)
  have hsub : F '' a.target ⊆ Metric.closedBall (0:ℂ) 1 := by
    rintro y ⟨v,hv,rfl⟩
    exact (a.symm v).val.property
  have hint : (u.val:ℂ) ∈ interior (Metric.closedBall (0:ℂ) 1) :=
    interior_maximal hsub hopen hmem
  rw [interior_closedBall (0:ℂ) (by norm_num : (1:ℝ) ≠ 0)] at hint
  have hlt : ‖(u.val:ℂ)‖<1 := by simpa only [Metric.mem_ball,dist_zero_right] using hint
  rw [hu] at hlt
  exact lt_irrefl 1 hlt

/-- Direct original-object exclusion: the free point is never supplied as an
assumed manifold-boundary theorem. Only raw relation support and its witness occur. -/
theorem no_plane_homeomorph_of_unpaired_point
    (R : Disk → Disk → Prop) (K : Set Disk) (hc : IsClosed K)
    (hs : ∀ x y, R x y → x ∈ K ∧ y ∈ K)
    (z : Disk) (hz : z∉K) (hznorm : ‖(z:ℂ)‖=1)
    (S : Type*) [TopologicalSpace S] [ChartedSpace Plane S]
    (e : S ≃ₜ Quot R) : False := by
  let u : ↥Kᶜ := ⟨z,hz⟩
  let g : ↥Kᶜ → S := fun x => e.symm (inclusion R K x)
  have hg : IsOpenEmbedding g := e.symm.isOpenEmbedding.comp (inclusion_openEmbedding R K hc hs)
  exact disk_boundary_no_openEmbedding S Kᶜ u hznorm g hg

end RauzyN4.UnpairedBoundaryObstruction
