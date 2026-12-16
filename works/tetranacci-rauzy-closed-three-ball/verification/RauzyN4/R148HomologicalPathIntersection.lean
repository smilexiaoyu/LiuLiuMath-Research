import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.TotallyDisconnectedZero
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Algebra.Indicator

/-! Actual H0 classes and Mayer--Vietoris give a path-intersection theorem
under H1=0. No simple-connectivity premise is imposed. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology DifferentialGeometry.Homology
namespace RauzyN4.R148HomologicalPathIntersection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
variable {X : Type} [TopologicalSpace X]

abbrev vertexClass (x : X) := integralZeroChainClass (integralVertexChain x)

@[simp] theorem vertexClass_map {Y : Type} [TopologicalSpace Y]
    (f : C(X,Y)) (x : X) : integralSingularHomologyMap 0 f (vertexClass x) =
      vertexClass (f x) := by
  rw [vertexClass, integralZeroChainClass_map, integralVertexChain_map]

theorem joined_of_vertexClass_eq [LocallyPathConnectedSpace X] (a b : X)
    (h : vertexClass a = vertexClass b) : Joined a b := by
  classical
  by_contra hn
  let f : C(X,ℤ) := ⟨(pathComponent a).indicator (fun _ => 1),
    (IsClopen.pathComponent a).continuous_indicator continuous_const⟩
  have fa : f a = 1 := by simp [f, mem_pathComponent_self]
  have fb : f b = 0 := by simp [f, mem_pathComponent_iff, hn]
  have he := congrArg (integralSingularHomologyMap 0 f) h
  rw [vertexClass_map, vertexClass_map, fa, fb] at he
  have hc := congrArg (integralTotallyDisconnectedZeroEquiv (X := ℤ)) he
  rw [vertexClass, vertexClass, integralTotallyDisconnectedZeroEquiv_vertex,
    integralTotallyDisconnectedZeroEquiv_vertex] at hc
  have hz := congrArg (fun v : ℤ →₀ ℤ => v 1) hc
  norm_num at hz

/-- H1 of the actual union, not of a nerve, makes the genuine H0 difference map injective. -/
theorem differenceMap_injective (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hH : Subsingleton (integralSingularHomology 1 X)) :
    Function.Injective
      (singularMayerVietorisDifferenceMap integralSingularCoefficients (TopCat.of X) U V 0) := by
  let δ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  let d := singularMayerVietorisDifferenceMap integralSingularCoefficients
    (TopCat.of X) U V 0
  have hex := singularMayerVietoris_exact_difference integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  intro a b hab
  have hz : d (a-b) = 0 := by rw [map_sub]; exact sub_eq_zero.mpr hab
  obtain ⟨c,hc⟩ := (hex (a-b)).mp hz
  have hc0 : c = 0 := hH.elim c 0
  rw [hc0,map_zero] at hc
  exact sub_eq_zero.mp hc.symm

/-- Paths in both open cover members can be replaced by a path in their
actual intersection. The endpoint classes and maps keep their literal points. -/
theorem joinedIn_inter_of_H1_zero [LocallyPathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hH : Subsingleton (integralSingularHomology 1 X)) {a b : X}
    (hUa : a ∈ U) (hUb : b ∈ U) (hVa : a ∈ V) (hVb : b ∈ V)
    (hu : JoinedIn U a b) (hv : JoinedIn V a b) : JoinedIn (U ∩ V) a b := by
  let ia : (U ∩ V : Set X) := ⟨a,hUa,hVa⟩
  let ib : (U ∩ V : Set X) := ⟨b,hUb,hVb⟩
  let u : C((U ∩ V : Set X),U) := ContinuousMap.inclusion inter_subset_left
  let v : C((U ∩ V : Set X),V) := ContinuousMap.inclusion inter_subset_right
  have hue : vertexClass (u ia) = vertexClass (u ib) :=
    integralZeroVertexClass_eq_of_joined hu.joined_subtype
  have hve : vertexClass (v ia) = vertexClass (v ib) :=
    integralZeroVertexClass_eq_of_joined hv.joined_subtype
  have hdiff : singularMayerVietorisDifferenceMap integralSingularCoefficients
      (TopCat.of X) U V 0 (vertexClass ia) =
      singularMayerVietorisDifferenceMap integralSingularCoefficients
        (TopCat.of X) U V 0 (vertexClass ib) := by
    change (integralSingularHomologyMap 0 u (vertexClass ia),
      -integralSingularHomologyMap 0 v (vertexClass ia)) =
      (integralSingularHomologyMap 0 u (vertexClass ib),
      -integralSingularHomologyMap 0 v (vertexClass ib))
    simp only [vertexClass_map,hue,hve]
  have he := differenceMap_injective U V hU hV hcover hH hdiff
  letI := (hU.inter hV).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  have hj : Joined ia ib := joined_of_vertexClass_eq ia ib he
  exact (joinedIn_iff_joined (show a ∈ U ∩ V from ia.property)
    (show b ∈ U ∩ V from ib.property)).mpr hj

end RauzyN4.R148HomologicalPathIntersection
