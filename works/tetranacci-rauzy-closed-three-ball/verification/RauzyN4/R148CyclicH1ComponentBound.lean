import RauzyN4.R148HomologicalPathIntersection

/-! Two actual path-connected open sets, covering a space with cyclic integer
H1, have an intersection with at most two actual path components. This is
an integral Mayer--Vietoris argument on the fixed singular complexes. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology DifferentialGeometry.Homology
namespace RauzyN4.R148CyclicH1ComponentBound
open R148HomologicalPathIntersection
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
attribute [local instance] Classical.propDecidable
variable {X : Type} [TopologicalSpace X]

/-- An actual component indicator, evaluated through actual singular H0. -/
def componentCoordinate [LocallyPathConnectedSpace X] (a : X) :
    integralSingularHomology 0 X →ₗ[ℤ] ℤ := by
  classical
  let f : C(X,ℤ) := ⟨(pathComponent a).indicator (fun _ => 1),
    (IsClopen.pathComponent a).continuous_indicator continuous_const⟩
  exact (Finsupp.lapply 1).comp
    ((integralTotallyDisconnectedZeroEquiv (X := ℤ)).toLinearMap.comp
      (integralSingularHomologyMap 0 f))

@[simp] theorem componentCoordinate_vertex [LocallyPathConnectedSpace X] (a b : X) :
    componentCoordinate a (vertexClass b) = if Joined a b then 1 else 0 := by
  classical
  simp only [componentCoordinate, LinearMap.comp_apply, vertexClass_map,
    LinearEquiv.coe_coe, vertexClass, integralTotallyDisconnectedZeroEquiv_vertex]
  by_cases h : Joined a b
  · simp [mem_pathComponent_iff,h]
  · simp [mem_pathComponent_iff,h]

/-- No rank computation or field coefficients: three different components
would give two independent integral vertex differences inside a cyclic image. -/
theorem intersection_three_points [LocallyPathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUc : IsPathConnected U) (hVc : IsPathConnected V)
    (h : ℤ →ₗ[ℤ] integralSingularHomology 1 X) (hh : Function.Surjective h)
    (a b c : (U ∩ V : Set X)) :
    Joined a b ∨ Joined a c ∨ Joined b c := by
  classical
  letI := (hU.inter hV).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let δ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0
  let d := singularMayerVietorisDifferenceMap integralSingularCoefficients
    (TopCat.of X) U V 0
  let g := δ (h 1)
  let u : C((U ∩ V : Set X),U) := ContinuousMap.inclusion inter_subset_left
  let v : C((U ∩ V : Set X),V) := ContinuousMap.inclusion inter_subset_right
  have lift (x y : (U ∩ V : Set X)) :
      ∃ n : ℤ, n • g = vertexClass x - vertexClass y := by
    have hu : vertexClass (u x) = vertexClass (u y) :=
      integralZeroVertexClass_eq_of_joined
        (hUc.joinedIn x.val x.property.1 y.val y.property.1).joined_subtype
    have hv : vertexClass (v x) = vertexClass (v y) :=
      integralZeroVertexClass_eq_of_joined
        (hVc.joinedIn x.val x.property.2 y.val y.property.2).joined_subtype
    have hd : d (vertexClass x - vertexClass y) = 0 := by
      change (integralSingularHomologyMap 0 u (vertexClass x - vertexClass y),
        -integralSingularHomologyMap 0 v (vertexClass x - vertexClass y)) = 0
      simp only [map_sub,vertexClass_map,hu,hv,sub_self,neg_zero]
      rfl
    obtain ⟨z,hz⟩ := (singularMayerVietoris_exact_difference integralSingularCoefficients
      (TopCat.of X) U V hU hV hcover 0 (vertexClass x - vertexClass y)).mp hd
    obtain ⟨n,rfl⟩ := hh z
    refine ⟨n,?_⟩
    have hn : (δ.hom.comp h) n = n • (δ.hom.comp h) 1 := by
      simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using map_zsmul (δ.hom.comp h) n (1 : ℤ)
    exact hn.symm.trans hz
  by_contra hn
  have hab : ¬ Joined a b := fun x => hn (Or.inl x)
  have hac : ¬ Joined a c := fun x => hn (Or.inr (Or.inl x))
  have hbc : ¬ Joined b c := fun x => hn (Or.inr (Or.inr x))
  obtain ⟨m,hm⟩ := lift a b
  obtain ⟨n,hn⟩ := lift a c
  have hcomm : n • (vertexClass a - vertexClass b) =
      m • (vertexClass a - vertexClass c) := by
    rw [← hm,← hn]
    exact smul_comm n m g
  have hab' : ¬ Joined b a := fun h => hab h.symm
  have hval := congrArg (componentCoordinate b) hcomm
  simp only [map_zsmul,map_sub,componentCoordinate_vertex,
    if_neg hab',if_neg hbc,if_pos (Joined.refl b),zero_sub,sub_self,
    zsmul_zero,zsmul_eq_mul,Int.cast_id,mul_neg,mul_one,mul_zero] at hval
  have hn0 : n = 0 := neg_eq_zero.mp hval
  rw [hn0,zero_smul] at hn
  have he : vertexClass a = vertexClass c := sub_eq_zero.mp hn.symm
  exact hac (joined_of_vertexClass_eq a c he)

end RauzyN4.R148CyclicH1ComponentBound
