import RauzyN4.R148CyclicH1ComponentBound
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ConnectedZeroHomology

/-! Exact Mayer--Vietoris interfaces for the forthcoming actual crosscut
partition. The three test points need only belong to the same component in
each cover member; the whole members need not be connected. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology DifferentialGeometry.Homology
namespace RauzyN4.R148CrosscutMayerVietoris
open R148HomologicalPathIntersection R148CyclicH1ComponentBound
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {X : Type} [TopologicalSpace X]

/-- A connected intersection makes the actual degree-one sum map surjective. -/
theorem sum_surjective_of_pathConnected_inter
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUc : IsPathConnected U) (hIc : IsPathConnected (U ∩ V)) :
    Function.Surjective (singularMayerVietorisSumMap integralSingularCoefficients
      (TopCat.of X) U V 1) := by
  letI : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hUc
  letI : PathConnectedSpace (U ∩ V : Set X) := isPathConnected_iff_pathConnectedSpace.mp hIc
  let δ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  let inc : C((U ∩ V : Set X),U) := ContinuousMap.inclusion inter_subset_left
  intro z
  have hd := (singularMayerVietoris_exact_difference integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0).apply_apply_eq_zero z
  have hf : integralSingularHomologyMap 0 inc (δ z) = 0 := congrArg Prod.fst hd
  have hz : δ z = 0 := (integralSingularHomologyZeroMapEquiv inc).injective
    (hf.trans (map_zero (integralSingularHomologyMap 0 inc)).symm)
  exact (singularMayerVietoris_exact_connecting integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0 z).mp hz

/-- Only the specified pair's actual paths in the two open sets are needed. -/
theorem difference_in_connecting_cyclic_image
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (h : ℤ →ₗ[ℤ] integralSingularHomology 1 X) (hh : Function.Surjective h)
    (a b : (U ∩ V : Set X))
    (habU : JoinedIn U a.val b.val) (habV : JoinedIn V a.val b.val) :
    ∃ n : ℤ, n • (singularMayerVietorisConnectingMap integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover 0 (h 1)) = vertexClass a - vertexClass b := by
  let δ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  let u : C((U ∩ V : Set X),U) := ContinuousMap.inclusion inter_subset_left
  let v : C((U ∩ V : Set X),V) := ContinuousMap.inclusion inter_subset_right
  have hu : vertexClass (u a) = vertexClass (u b) :=
    integralZeroVertexClass_eq_of_joined habU.joined_subtype
  have hv : vertexClass (v a) = vertexClass (v b) :=
    integralZeroVertexClass_eq_of_joined habV.joined_subtype
  have hd : singularMayerVietorisDifferenceMap integralSingularCoefficients
      (TopCat.of X) U V 0 (vertexClass a-vertexClass b) = 0 := by
    change (integralSingularHomologyMap 0 u (vertexClass a-vertexClass b),
      -integralSingularHomologyMap 0 v (vertexClass a-vertexClass b)) = 0
    simp only [map_sub,vertexClass_map,hu,hv,sub_self,neg_zero]
    rfl
  obtain ⟨z,hz⟩ := (singularMayerVietoris_exact_difference integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0 (vertexClass a-vertexClass b)).mp hd
  obtain ⟨n,rfl⟩ := hh z
  refine ⟨n,?_⟩
  have hn : (δ.hom.comp h) n = n • (δ.hom.comp h) 1 := by
    simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using map_zsmul (δ.hom.comp h) n (1 : ℤ)
  exact hn.symm.trans hz

theorem intersection_three_points_of_joined [LocallyPathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (h : ℤ →ₗ[ℤ] integralSingularHomology 1 X) (hh : Function.Surjective h)
    (a b c : (U ∩ V : Set X))
    (habU : JoinedIn U a.val b.val) (hacU : JoinedIn U a.val c.val)
    (habV : JoinedIn V a.val b.val) (hacV : JoinedIn V a.val c.val) :
    Joined a b ∨ Joined a c ∨ Joined b c := by
  classical
  letI := (hU.inter hV).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let g := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0 (h 1)
  by_contra hn
  have hab : ¬ Joined a b := fun x => hn (Or.inl x)
  have hac : ¬ Joined a c := fun x => hn (Or.inr (Or.inl x))
  have hbc : ¬ Joined b c := fun x => hn (Or.inr (Or.inr x))
  obtain ⟨m,hm⟩ := difference_in_connecting_cyclic_image U V hU hV hcover h hh a b habU habV
  obtain ⟨n,hn⟩ := difference_in_connecting_cyclic_image U V hU hV hcover h hh a c hacU hacV
  have hcomm : n • (vertexClass a-vertexClass b) = m • (vertexClass a-vertexClass c) := by
    rw [← hm,← hn]
    exact smul_comm n m g
  have hab' : ¬ Joined b a := fun h => hab h.symm
  have hval := congrArg (componentCoordinate b) hcomm
  simp only [map_zsmul,map_sub,componentCoordinate_vertex,if_neg hab',if_neg hbc,
    if_pos (Joined.refl b),zero_sub,sub_self,zsmul_eq_mul,Int.cast_id,mul_neg,
    mul_one,mul_zero] at hval
  have hn0 : n = 0 := neg_eq_zero.mp hval
  rw [hn0,zero_smul] at hn
  exact hac (joined_of_vertexClass_eq a c (sub_eq_zero.mp hn.symm))

end RauzyN4.R148CrosscutMayerVietoris
