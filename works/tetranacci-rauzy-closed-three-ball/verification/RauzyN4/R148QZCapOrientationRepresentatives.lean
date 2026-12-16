import DifferentialGeometry.Topology.Homology.SmallRelativeRepresentatives
import DifferentialGeometry.Topology.Homology.ModuleHomologyDegree
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.OpenExcision
import DifferentialGeometry.Topology.Homology.TwoSetCoverSubdivision

/-! Simultaneous small representatives of the genuine integral orientation
classes used in the Q/Z cap square. This is coefficient-independent input
geometry; no Q/Z homology or cohomology is replaced by an integer object. -/
noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCapOrientationRepresentatives
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X]

private theorem exists_integralRelativeCycle_projection_of_eq {n t : ℕ} (h : n = t)
    (A B : Set X) (hAB : A ⊆ B) (c : (integralSingularChains X).X n)
    (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom)
    (hz : (integralRelativeChainSequence A).g.f n c = z.val) :
    ∃ zB : LinearMap.ker ((integralRelativeChains B).sc t).g.hom,
      zB.val = (integralRelativeChainSequence B).g.f t
        (((integralSingularChains X).XIsoOfEq h).hom c) ∧
      moduleHomologyClass ((integralRelativeChains B).sc t) zB =
        eqToHom (congrArg (fun i => integralRelativeHomology i B) h)
          (integralRelativeHomologyMap n (ContinuousMap.id X) hAB
            (moduleHomologyClass ((integralRelativeChains A).sc n) z)) := by
  obtain ⟨zB, hval, hclass⟩ := exists_moduleCycle_map_of_eq
    (integralRelativeChainMap (ContinuousMap.id X) hAB) h z
  refine ⟨zB, ?_, hclass⟩
  rw [hval, ← hz]
  have hπ := integralRelativeChainMap_π (ContinuousMap.id X) hAB
  rw [integralSingularChainMap_id, Category.id_comp] at hπ
  have hπc := congrArg (fun f => f.f n c) hπ
  have hcast := congrArg (fun f => f c)
    (HomologicalComplex.XIsoOfEq_hom_naturality (integralRelativeChainSequence B).g h)
  change (integralRelativeChainMap (ContinuousMap.id X) hAB).f n
    ((integralRelativeChainSequence A).g.f n c) =
      (integralRelativeChainSequence B).g.f n c at hπc
  rw [hπc]
  exact hcast


private theorem moduleHomologyClass_eq_of_openExcision
    (n : ℕ) (A W : Set X) (hA : IsOpen A) (hW : IsOpen W) (hcover : A ∪ W = univ)
    (w : LinearMap.ker ((integralRelativeChains (subspaceIntersection A W)).sc n).g.hom)
    (z : LinearMap.ker ((integralRelativeChains A).sc n).g.hom)
    (hw : (integralRelativeChainMap (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)).f n w.val = z.val)
    (ω : integralRelativeHomology n (subspaceIntersection A W))
    (hω : integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W) ω =
        moduleHomologyClass ((integralRelativeChains A).sc n) z) :
    moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w = ω := by
  have hmap : integralRelativeHomologyMap n (singularSubspaceInclusion W)
      (subspaceIntersection_mapsTo A W)
      (moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w) =
        moduleHomologyClass ((integralRelativeChains A).sc n) z := by
    let f := integralRelativeChainMap (singularSubspaceInclusion W) (subspaceIntersection_mapsTo A W)
    let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).map f
    change ShortComplex.homologyMap φ
      (moduleHomologyClass ((integralRelativeChains (subspaceIntersection A W)).sc n) w) = _
    rw [moduleHomologyClass_map]
    congr 1
    exact Subtype.ext hw
  apply (ModuleCat.mono_iff_injective
    (integralRelativeOpenExcisionIso n A W hA hW hcover).hom).mp inferInstance
  exact hmap.trans hω.symm


private theorem integralSingularSmallChains_cast {n t : ℕ} (h : n = t)
    {ι : Type*} (U : ι → Set X) (c : (integralSingularChains X).X n)
    (hc : c ∈ integralSingularSmallChains n U) :
    ((integralSingularChains X).XIsoOfEq h).hom c ∈ integralSingularSmallChains t U := by
  subst t
  exact hc

omit [TopologicalSpace X] in
private theorem inter_union_cover (U V A B : Set X)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ) :
    (A ∪ B) ∪ (U ∩ V) = univ := by
  apply Set.eq_univ_of_forall
  intro x
  have hxUA : x ∈ U ∪ A := by rw [hUA]; trivial
  have hxVB : x ∈ V ∪ B := by rw [hVB]; trivial
  rcases hxUA with hxU | hxA
  · rcases hxVB with hxV | hxB
    · exact Or.inr ⟨hxU, hxV⟩
    · exact Or.inl (Or.inr hxB)
  · exact Or.inl (Or.inl hxA)

theorem exists_relative_cap_mayerVietoris_representatives
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (γ : integralRelativeHomology (k + m + 1) (A ∩ B))
    (ω : integralRelativeHomology ((k + 1) + m) (subspaceIntersection (A ∪ B) (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) γ)) :
    ∃ (c : (integralSingularChains X).X (k + m + 1))
      (z : LinearMap.ker ((integralRelativeChains (A ∩ B)).sc (k + m + 1)).g.hom)
      (a : (integralSingularChains ↥(U ∩ V)).X ((k + 1) + m))
      (w : LinearMap.ker
        ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)).g.hom),
      c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A) ∧
      c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B) ∧
      (integralSingularChains X).d (k + m + 1) (k + m) c ∈
        integralSingularChainsIn (k + m) (A ∩ B) ∧
      (integralRelativeChainSequence (A ∩ B)).g.f (k + m + 1) c = z.val ∧
      moduleHomologyClass ((integralRelativeChains (A ∩ B)).sc (k + m + 1)) z = γ ∧
      (integralRelativeChainSequence (subspaceIntersection (A ∪ B) (U ∩ V))).g.f
        ((k + 1) + m) a = w.val ∧
      ((integralSingularChains X).XIsoOfEq
          (show k + m + 1 = (k + 1) + m by omega)).hom c -
        (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f ((k + 1) + m) a ∈
          integralSingularChainsIn ((k + 1) + m) (A ∪ B) ∧
      moduleHomologyClass
        ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w = ω := by
  let T : Fin 3 → Bool → Set X := ![twoSetCover U A, twoSetCover V B,
    twoSetCover (U ∩ V) (A ∪ B)]
  have hT : ∀ j i, IsOpen (T j i) := by
    intro j
    fin_cases j
    · exact twoSetCover_isOpen U A hU hA
    · exact twoSetCover_isOpen V B hV hB
    · exact twoSetCover_isOpen (U ∩ V) (A ∪ B) (hU.inter hV) (hA.union hB)
  have hcover : (A ∪ B) ∪ (U ∩ V) = univ := inter_union_cover U V A B hUA hVB
  have hcoverT : ∀ j x, ∃ i, x ∈ T j i := by
    intro j
    fin_cases j
    · exact twoSetCover_cover U A hUA
    · exact twoSetCover_cover V B hVB
    · exact twoSetCover_cover (U ∩ V) (A ∪ B) (by rw [union_comm]; exact hcover)
  obtain ⟨c, z, hc, hdc, hz, hzclass⟩ :=
    exists_small_relative_homology_representative_finite_covers (k + m + 1) (A ∩ B) T hT hcoverT γ
  have hdeg : k + m + 1 = (k + 1) + m := by omega
  obtain ⟨zB, hzB, hzBclass⟩ := exists_integralRelativeCycle_projection_of_eq hdeg
    (A ∩ B) (A ∪ B) (inter_subset_left.trans subset_union_left) c z hz
  obtain ⟨a, w, hw, hwmap, hca⟩ := exists_relative_subspace_cycle_of_small
    ((k + 1) + m) (U ∩ V) (A ∪ B) (((integralSingularChains X).XIsoOfEq hdeg).hom c)
    (integralSingularSmallChains_cast hdeg (twoSetCover (U ∩ V) (A ∪ B)) c (hc 2)) zB hzB.symm
  have hwclass : moduleHomologyClass
      ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w = ω := by
    apply moduleHomologyClass_eq_of_openExcision ((k + 1) + m) (A ∪ B) (U ∩ V)
      (hA.union hB) (hU.inter hV) hcover w zB hwmap ω
    rw [hzBclass, hzclass]
    exact hω
  refine ⟨c, z, a, w, hc 0, hc 1, ?_, hz, hzclass, hw, hca, hwclass⟩
  have hnext : (ComplexShape.down ℕ).next (k + m + 1) = k + m :=
    (ComplexShape.down ℕ).next_eq' rfl
  rwa [hnext] at hdc


end RauzyN4.R148QZCapOrientationRepresentatives
