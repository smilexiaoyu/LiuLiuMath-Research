import RauzyN4.R148QZCapSupport
import DifferentialGeometry.Topology.Homology.MayerVietoris

/-! The signed Mayer–Vietoris cap formula with actual coefficient chains.
All small-chain complexes and connecting maps are instantiated at D;
only the orientation input to cap remains an integral chain. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Topology
open RauzyN4.R148QZCapChains RauzyN4.R148QZCapBoundary
open RauzyN4.R148QZCapSupport RauzyN4.R148QZHomologyDirectedUnion
namespace RauzyN4.R148QZCapMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] (D : ModuleCat.{0} ℤ)

private theorem first_subspace_inclusion (U V : Set X) :
    SSet.chainComplexMap (DifferentialGeometry.Homology.firstSubspaceToSmall (TopCat.of X) U V)
        D ≫
      DifferentialGeometry.Homology.smallChainMap (TopCat.of X) (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V)
        D =
      coefficientChainMap D (singularSubspaceInclusion U) := by
  exact (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj D).map_comp
    (DifferentialGeometry.Homology.firstSubspaceToSmall (TopCat.of X) U V)
    (DifferentialGeometry.Homology.smallSingularSimplices (TopCat.of X)
      (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V)).ι).symm

private theorem second_subspace_inclusion (U V : Set X) :
    SSet.chainComplexMap (DifferentialGeometry.Homology.secondSubspaceToSmall (TopCat.of X) U V)
        D ≫
      DifferentialGeometry.Homology.smallChainMap (TopCat.of X) (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V)
        D =
      coefficientChainMap D (singularSubspaceInclusion V) := by
  exact (((SSet.chainComplexFunctor (ModuleCat ℤ)).obj D).map_comp
    (DifferentialGeometry.Homology.secondSubspaceToSmall (TopCat.of X) U V)
    (DifferentialGeometry.Homology.smallSingularSimplices (TopCat.of X)
      (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V)).ι).symm

theorem coefficientMayerVietorisConnectingMap_ambient_representative
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) (m : ℕ)
    (a : (coefficientChains D U).X (m + 1))
    (b : (coefficientChains D V).X (m + 1))
    (z : LinearMap.ker ((coefficientChains D ↥(U ∩ V)).sc m).g.hom)
    (ha : (coefficientChains D U).d (m + 1) m a =
      (coefficientChainMap D (ContinuousMap.inclusion
        (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val)
    (hb : (coefficientChains D V).d (m + 1) m b =
      -(coefficientChainMap D (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val) :
    ∃ c : LinearMap.ker ((coefficientChains D X).sc (m + 1)).g.hom,
      c.val = (coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a +
        (coefficientChainMap D (singularSubspaceInclusion V)).f (m + 1) b ∧
      DifferentialGeometry.Homology.singularMayerVietorisConnectingMap D
        (TopCat.of X) U V hU hV hUV m
          (moduleHomologyClass ((coefficientChains D X).sc (m + 1)) c) =
        moduleHomologyClass ((coefficientChains D ↥(U ∩ V)).sc m) z := by
  let P := SSet.chainComplexMap (DifferentialGeometry.Homology.firstSubspaceToSmall (TopCat.of X) U V)
    D
  let Q := SSet.chainComplexMap (DifferentialGeometry.Homology.secondSubspaceToSmall (TopCat.of X) U V)
    D
  let J := DifferentialGeometry.Homology.smallChainMap (TopCat.of X) (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V)
    D
  let S := DifferentialGeometry.Homology.subspaceSmallShortComplex (TopCat.of X) U V D
  let w := P.f (m + 1) a + Q.f (m + 1) b
  have hw : S.X₃.d (m + 1) m w = 0 := by
    have hP := congrArg (fun f => f a) (P.comm (m + 1) m)
    have hQ := congrArg (fun f => f b) (Q.comm (m + 1) m)
    change S.X₃.d (m + 1) m (P.f (m + 1) a) =
      P.f m ((coefficientChains D U).d (m + 1) m a) at hP
    change S.X₃.d (m + 1) m (Q.f (m + 1) b) =
      Q.f m ((coefficientChains D V).d (m + 1) m b) at hQ
    change S.X₃.d (m + 1) m (P.f (m + 1) a + Q.f (m + 1) b) = 0
    rw [map_add, hP, hQ, ha, hb]
    have hneg := map_neg (Q.f m).hom
      ((coefficientChainMap D (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val)
    have hsq := (DifferentialGeometry.Homology.subspaceSmallChainSquare (TopCat.of X) U V
      D).w
    have h := congrArg (fun f => f.f m z.val) hsq
    change P.f m ((coefficientChainMap D (ContinuousMap.inclusion
      (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) =
      Q.f m ((coefficientChainMap D (ContinuousMap.inclusion
        (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val) at h
    exact (congrArg (fun y => P.f m ((coefficientChainMap D (ContinuousMap.inclusion
      (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) + y) hneg).trans
      (by
        change P.f m ((coefficientChainMap D (ContinuousMap.inclusion
          (show U ∩ V ⊆ U from Set.inter_subset_left))).f m z.val) +
          -(Q.f m ((coefficientChainMap D (ContinuousMap.inclusion
            (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val)) = 0
        exact (congrArg (fun x => x + -(Q.f m ((coefficientChainMap D (ContinuousMap.inclusion
          (show U ∩ V ⊆ V from Set.inter_subset_right))).f m z.val))) h).trans
            (add_neg_cancel _))
  let wc : LinearMap.ker (S.X₃.sc (m + 1)).g.hom := ⟨w, by
    change S.X₃.d (m + 1) ((ComplexShape.down ℕ).next (m + 1)) w = 0
    rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel (m + 1) m from rfl)]
    exact hw⟩
  let f := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ)
    (ComplexShape.down ℕ) (m + 1)).map J
  let c := moduleCycleMap f wc
  have hc : c.val = (coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a +
      (coefficientChainMap D (singularSubspaceInclusion V)).f (m + 1) b := by
    change J.f (m + 1) (P.f (m + 1) a + Q.f (m + 1) b) = _
    rw [map_add]
    have hp := congrArg (fun g => g.f (m + 1) a) (first_subspace_inclusion D U V)
    have hq := congrArg (fun g => g.f (m + 1) b) (second_subspace_inclusion D U V)
    exact congrArg₂ (· + ·) hp hq
  refine ⟨c, hc, ?_⟩
  have hclass := moduleHomologyClass_map f wc
  have h := DifferentialGeometry.Homology.singularMayerVietorisConnectingMap_representative
    D (TopCat.of X) U V hU hV hUV m wc a b rfl z ha.symm hb.symm
  have he : HomologicalComplex.homologyMap J (m + 1)
      (moduleHomologyClass (S.X₃.sc (m + 1)) wc) =
      moduleHomologyClass ((coefficientChains D X).sc (m + 1)) c := hclass
  exact (congrArg (DifferentialGeometry.Homology.singularMayerVietorisConnectingMap D
    (TopCat.of X) U V hU hV hUV m) he).symm.trans h


/-- Actual degreewise exactness of the coefficient small-chain sequence
extracts the intersection cycle from two ambient-cancelling boundaries. -/
theorem exists_coefficient_intersection_boundary_cycle (U V : Set X) (m : ℕ)
    (a : (coefficientChains D U).X (m + 1))
    (b : (coefficientChains D V).X (m + 1))
    (hzero : (coefficientChains D X).d (m + 1) m
      ((coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a +
        (coefficientChainMap D (singularSubspaceInclusion V)).f (m + 1) b) = 0) :
    ∃ z : LinearMap.ker ((coefficientChains D ↥(U ∩ V)).sc m).g.hom,
      (coefficientChains D U).d (m + 1) m a =
        (coefficientChainMap D (ContinuousMap.inclusion
          (show U ∩ V ⊆ U from inter_subset_left))).f m z.val ∧
      (coefficientChains D V).d (m + 1) m b =
        -(coefficientChainMap D (ContinuousMap.inclusion
          (show U ∩ V ⊆ V from inter_subset_right))).f m z.val := by
  let K := coefficientChains D U
  let L := coefficientChains D V
  let S := DifferentialGeometry.Homology.subspaceSmallShortComplex (TopCat.of X) U V D
  let J := DifferentialGeometry.Homology.smallChainMap (TopCat.of X)
    (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V) D
  let I : K ⊞ L ⟶ coefficientChains D X :=
    biprod.desc (coefficientChainMap D (singularSubspaceInclusion U))
      (coefficientChainMap D (singularSubspaceInclusion V))
  let y : (K ⊞ L).X (m + 1) :=
    (biprod.inl : K ⟶ K ⊞ L).f (m + 1) a + (biprod.inr : L ⟶ K ⊞ L).f (m + 1) b
  have hSJ : S.g ≫ J = I := by
    change biprod.desc _ _ ≫ J = I
    apply biprod.hom_ext'
    · simp only [biprod.inl_desc_assoc]
      exact (first_subspace_inclusion D U V).trans (biprod.inl_desc _ _).symm
    · simp only [biprod.inr_desc_assoc]
      exact (second_subspace_inclusion D U V).trans (biprod.inr_desc _ _).symm
  have hy : I.f (m + 1) y =
      (coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a +
        (coefficientChainMap D (singularSubspaceInclusion V)).f (m + 1) b := by
    dsimp only [y, I]
    simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
      biprod.inl_desc, biprod.inr_desc]
    rfl
  have hdy : S.g.f m ((K ⊞ L).d (m + 1) m y) = 0 := by
    have hJ : Function.Injective (J.f m) :=
      (ModuleCat.mono_iff_injective _).mp
        (DifferentialGeometry.Homology.mono_smallChainMap_f (TopCat.of X)
          (DifferentialGeometry.Homology.twoSetFamily (TopCat.of X) U V) D m)
    apply hJ
    rw [map_zero]
    have hc := congrArg (fun f : K ⊞ L ⟶ coefficientChains D X =>
      f.f m ((K ⊞ L).d (m + 1) m y)) hSJ
    have hd := congrArg (fun f : (K ⊞ L).X (m + 1) ⟶ (coefficientChains D X).X m => f y)
      (I.comm (m + 1) m)
    exact hc.trans (hd.symm.trans ((congrArg
      ((coefficientChains D X).d (m + 1) m) hy).trans hzero))
  have hm := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp
    (DifferentialGeometry.Homology.subspaceSmallShortExact (TopCat.of X) U V D) m
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp hm.exact _ hdy
  have hzcycle : z ∈ LinearMap.ker (S.X₁.sc m).g.hom :=
    (DifferentialGeometry.Homology.subspaceSmallShortExact (TopCat.of X) U V D).d_eq_zero_of_f_eq_d_apply
      (m + 1) m y z hz ((ComplexShape.down ℕ).next m)
  refine ⟨⟨z, hzcycle⟩, ?_, ?_⟩
  · let p : K ⊞ L ⟶ K := biprod.fst
    have hp : p.f (m + 1) y = a := by
      dsimp only [p, y]
      simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
        biprod.inl_fst, biprod.inr_fst, HomologicalComplex.id_f,
        HomologicalComplex.zero_f, ModuleCat.id_apply]
      change a + 0 = a
      exact add_zero a
    have hs : S.f ≫ p = coefficientChainMap D
        (ContinuousMap.inclusion (show U ∩ V ⊆ U from inter_subset_left)) :=
      biprod.lift_fst _ _
    have hsf := congrArg (fun f : S.X₁ ⟶ K => f.f m z) hs
    have hdp := congrArg (fun f : (K ⊞ L).X (m + 1) ⟶ K.X m => f y)
      (p.comm (m + 1) m)
    exact ((hsf.symm.trans (congrArg (p.f m) hz)).trans
      (hdp.symm.trans (congrArg (K.d (m + 1) m) hp))).symm
  · let p : K ⊞ L ⟶ L := biprod.snd
    have hp : p.f (m + 1) y = b := by
      dsimp only [p, y]
      simp only [map_add, ← ModuleCat.comp_apply, ← HomologicalComplex.comp_f,
        biprod.inl_snd, biprod.inr_snd, HomologicalComplex.id_f,
        HomologicalComplex.zero_f, ModuleCat.id_apply]
      change 0 + b = b
      exact zero_add b
    have hs : S.f ≫ p = -(coefficientChainMap D
        (ContinuousMap.inclusion (show U ∩ V ⊆ V from inter_subset_right))) :=
      biprod.lift_snd _ _
    have hsf := congrArg (fun f : S.X₁ ⟶ L => f.f m z) hs
    have hdp := congrArg (fun f : (K ⊞ L).X (m + 1) ⟶ L.X m => f y)
      (p.comm (m + 1) m)
    exact ((hsf.symm.trans (congrArg (p.f m) hz)).trans
      (hdp.symm.trans (congrArg (L.d (m + 1) m) hp))).symm

private theorem coefficient_inclusion_comp_apply (n : ℕ) (A B : Set X) (h : A ⊆ B)
    (z : (coefficientChains D A).X n) :
    (coefficientChainMap D (singularSubspaceInclusion B)).f n
      ((coefficientChainMap D (ContinuousMap.inclusion h)).f n z) =
        (coefficientChainMap D (singularSubspaceInclusion A)).f n z := by
  exact (congrArg (fun f : coefficientChains D A ⟶ coefficientChains D X => f.f n z)
    (((singularChainComplexFunctor (ModuleCat ℤ)).obj D).map_comp
      (TopCat.ofHom (ContinuousMap.inclusion h))
      (TopCat.ofHom (singularSubspaceInclusion B)))).symm

/-- The genuine signed cap/MV chain representative formula.  The MV map
and both cycles have D coefficients; c is an integral orientation chain. -/
theorem exists_coefficientCapProduct_mayerVietoris_cycles
    (k m : ℕ) (φ ψ : coefficientCochain D k X) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hφ : φ.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    (hψ : ψ.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f k).hom = 0)
    (hd : coefficientCoboundary D k (k + 1) (φ + ψ) = 0)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B)) :
    ∃ r : LinearMap.ker ((coefficientChains D X).sc (m + 1)).g.hom,
      ∃ z : LinearMap.ker ((coefficientChains D ↥(U ∩ V)).sc m).g.hom,
        r.val = coefficientCapProduct D k (m + 1) (φ + ψ) c ∧
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap D
          (TopCat.of X) U V hU hV hUV m
            (moduleHomologyClass ((coefficientChains D X).sc (m + 1)) r) =
          moduleHomologyClass ((coefficientChains D ↥(U ∩ V)).sc m) z ∧
        coefficientCapProduct D (k + 1) m (coefficientCoboundary D k (k + 1) φ)
            (((integralSingularChains X).XIsoOfEq
              (show k + m + 1 = (k + 1) + m by omega)).hom c) =
          (-1 : ℤ) ^ (k + 1) •
            (coefficientChainMap D (singularSubspaceInclusion (U ∩ V))).f m z.val := by
  obtain ⟨a, ha⟩ := coefficientCapProduct_mem_range_of_small D k (m + 1) φ U A hφ hcU
  obtain ⟨b, hb⟩ := coefficientCapProduct_mem_range_of_small D k (m + 1) ψ V B hψ hcV
  have hzero : (coefficientChains D X).d (m + 1) m
      ((coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a +
        (coefficientChainMap D (singularSubspaceInclusion V)).f (m + 1) b) = 0 := by
    rw [ha, hb, map_add]
    exact coefficientCap_sum_boundary_eq_zero D k m φ ψ A B hφ hψ hd c hc
  obtain ⟨z, hda, hdb⟩ := exists_coefficient_intersection_boundary_cycle D U V m a b hzero
  obtain ⟨r, hr, hδ⟩ := coefficientMayerVietorisConnectingMap_ambient_representative
    D U V hU hV hUV m a b z hda hdb
  refine ⟨r, z, ?_, hδ, ?_⟩
  · rw [hr, ha, hb, map_add, LinearMap.add_apply]
  · have hz : (coefficientChainMap D (singularSubspaceInclusion (U ∩ V))).f m z.val =
        (coefficientChains D X).d (m + 1) m (coefficientCapProduct D k (m + 1) φ c) := by
      have hcomm := congrArg (fun f : (coefficientChains D U).X (m + 1) ⟶
          (coefficientChains D X).X m => f a)
        ((coefficientChainMap D (singularSubspaceInclusion U)).comm (m + 1) m)
      change (coefficientChains D X).d (m + 1) m
          ((coefficientChainMap D (singularSubspaceInclusion U)).f (m + 1) a) =
        (coefficientChainMap D (singularSubspaceInclusion U)).f m
          ((coefficientChains D U).d (m + 1) m a) at hcomm
      rw [ha, hda, coefficient_inclusion_comp_apply] at hcomm
      exact hcomm.symm
    rw [coefficientCapProduct_coboundary_of_boundary_carrier D k m φ A hφ c
      (integralSingularChainsIn_mono (k + m) inter_subset_left hc), hz]

end RauzyN4.R148QZCapMayerVietoris
