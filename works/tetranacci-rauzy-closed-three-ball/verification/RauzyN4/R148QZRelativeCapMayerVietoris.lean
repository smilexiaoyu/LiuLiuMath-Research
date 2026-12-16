import RauzyN4.R148QZCapMayerVietoris
import RauzyN4.R148QZRelativeMVRepresentatives
import RauzyN4.R148QZCapOrientationRepresentatives
import RauzyN4.R148QZRelativeCapHomology

/-! The signed relative cap/Mayer–Vietoris square for actual Q/Z.
The Q/Z cohomology connecting map, Q/Z homology connecting map and cap
pairing are the specified actual maps. Integral orientation representatives
are selected simultaneously small for the required three open covers. -/
noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology
open RauzyN4.R148QZRelativeCohomology RauzyN4.R148QZRelativeMayerVietorisUnion
open RauzyN4.R148QZRelativeMVRepresentatives RauzyN4.R148QZCapOrientationRepresentatives
open RauzyN4.R148QZCapChains RauzyN4.R148QZCapSupport RauzyN4.R148QZCapMayerVietoris
open RauzyN4.R148QZRelativeCapChains RauzyN4.R148QZRelativeCapHomology
open RauzyN4.R148QZHomologyDirectedUnion
namespace RauzyN4.R148QZRelativeCapMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X]

private theorem qzRelativeCap_class_of_representative (A : Set X) (k m : ℕ)
    (φ : qzRelativeCocycles A k)
    (c : (integralSingularChains X).X (k + m))
    (z : LinearMap.ker ((integralRelativeChains A).sc (k + m)).g.hom)
    (hz : (integralRelativeChainSequence A).g.f (k + m) c = z.val)
    (r : LinearMap.ker ((coefficientChains R148QZReducedH0.coefficients X).sc m).g.hom)
    (hr : r.val = coefficientCapProduct R148QZReducedH0.coefficients k m
      (qzRelativeAmbientCochain A k φ.val) c) :
    qzRelativeCohomologyCapToAbsolute A k m
        (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) A).sc k) φ)
        (moduleHomologyClass ((integralRelativeChains A).sc (k + m)) z) =
      moduleHomologyClass ((coefficientChains R148QZReducedH0.coefficients X).sc m) r := by
  rw [qzRelativeCohomologyCapToAbsolute_class]
  congr 1
  apply Subtype.ext
  rw [qzRelativeCapToAbsoluteCycleMap_apply]
  exact (congrArg (qzRelativeCapProductToAbsolute A k m φ.val) hz).symm.trans
    ((qzRelativeCapProductToAbsolute_π A k m φ.val c).trans hr.symm)

private theorem qzRelativeCap_subspace_representative
    (A W : Set X) (k m : ℕ) (φ : (qzRelativeCochains (TopCat.of X) A).X k)
    (c : (integralSingularChains X).X (k + m))
    (a : (integralSingularChains W).X (k + m))
    (hca : c - (integralSingularChainMap (singularSubspaceInclusion W)).f (k + m) a ∈
      integralSingularChainsIn (k + m) A) :
    (coefficientChainMap R148QZReducedH0.coefficients (singularSubspaceInclusion W)).f m
        (qzRelativeCapProductToAbsolute (subspaceIntersection A W) k m
          ((qzRelativeCochainMap (TopCat.ofHom (singularSubspaceInclusion W))
            (subspaceIntersection_mapsTo A W)).f k φ)
          ((integralRelativeChainSequence (subspaceIntersection A W)).g.f (k + m) a)) =
      coefficientCapProduct R148QZReducedH0.coefficients k m (qzRelativeAmbientCochain A k φ) c := by
  let η := qzRelativeAmbientCochain A k φ
  have hη := qzRelativeAmbientCochain_pullback_zero A k φ
  have hrem := coefficientCapProduct_eq_zero_of_pullback_eq_zero
    R148QZReducedH0.coefficients k m η A hη hca
  rw [map_sub] at hrem
  have hn := LinearMap.congr_fun
    (coefficientCapProduct_natural R148QZReducedH0.coefficients k m
      (singularSubspaceInclusion W) η) a
  rw [qzRelativeCapProductToAbsolute_π, qzRelativeAmbientCochain_natural]
  exact hn.trans (sub_eq_zero.mp hrem).symm

private theorem qzRelativeCap_mayerVietoris_representative
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (α : qzRelativeCocycles (A ∩ B) k)
    (β : qzRelativeCocycles (A ∪ B) (k + 1))
    (p q : coefficientCochain R148QZReducedH0.coefficients k X)
    (hp : p.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f k).hom = 0)
    (hq : q.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f k).hom = 0)
    (hpq : p + q = qzRelativeAmbientCochain (A ∩ B) k α.val)
    (hdp : coefficientCoboundary R148QZReducedH0.coefficients k (k + 1) p =
      qzRelativeAmbientCochain (A ∪ B) (k + 1) β.val)
    (c : (integralSingularChains X).X (k + m + 1))
    (hcU : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover U A))
    (hcV : c ∈ integralSingularSmallChains (k + m + 1) (twoSetCover V B))
    (hdc : (integralSingularChains X).d (k + m + 1) (k + m) c ∈
      integralSingularChainsIn (k + m) (A ∩ B))
    (z : LinearMap.ker ((integralRelativeChains (A ∩ B)).sc (k + m + 1)).g.hom)
    (hz : (integralRelativeChainSequence (A ∩ B)).g.f (k + m + 1) c = z.val)
    (a : (integralSingularChains ↥(U ∩ V)).X ((k + 1) + m))
    (w : LinearMap.ker
      ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)).g.hom)
    (hw : (integralRelativeChainSequence (subspaceIntersection (A ∪ B) (U ∩ V))).g.f
      ((k + 1) + m) a = w.val)
    (hca : ((integralSingularChains X).XIsoOfEq
        (show k + m + 1 = (k + 1) + m by omega)).hom c -
      (integralSingularChainMap (singularSubspaceInclusion (U ∩ V))).f ((k + 1) + m) a ∈
        integralSingularChainsIn ((k + 1) + m) (A ∪ B)) :
    qzRelativeCohomologyCapToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V)) (k + 1) m
        (qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
          (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) (k + 1)
          (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (k + 1)) β))
        (moduleHomologyClass
          ((integralRelativeChains (subspaceIntersection (A ∪ B) (U ∩ V))).sc ((k + 1) + m)) w) =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (qzRelativeCohomologyCapToAbsolute (A ∩ B) k (m + 1)
            (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc k) α)
            (moduleHomologyClass ((integralRelativeChains (A ∩ B)).sc (k + m + 1)) z)) := by
  have hd : coefficientCoboundary R148QZReducedH0.coefficients k (k + 1) (p + q) = 0 := by
    have hα := α.property
    change (qzRelativeCochains (TopCat.of X) (A ∩ B)).d k
      ((ComplexShape.up ℕ).next k) α.val = 0 at hα
    rw [CochainComplex.next] at hα
    rw [hpq, ← qzRelativeAmbientCochain_d, hα, map_zero]
  obtain ⟨r, s, hr, hδ, hs⟩ := exists_coefficientCapProduct_mayerVietoris_cycles
    R148QZReducedH0.coefficients k m p q U V A B hU hV hUV hp hq hd c hcU hcV hdc
  have hrclass := qzRelativeCap_class_of_representative (A ∩ B) k (m + 1) α c z hz r
    (hr.trans (by rw [hpq]))
  erw [hrclass, hδ]
  let f := qzRelativeCochainMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
    (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V))
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} Scalars)
    (ComplexShape.up ℕ) (k + 1)).map f
  let βW := moduleCycleMap P β
  have hβclass : qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) (k + 1)
      (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (k + 1)) β) =
    moduleHomologyClass
      ((qzRelativeCochains (TopCat.of ↥(U ∩ V))
        (subspaceIntersection (A ∪ B) (U ∩ V))).sc (k + 1)) βW :=
    moduleHomologyClass_map P β
  rw [hβclass, qzRelativeCohomologyCapToAbsolute_class]
  erw [← map_zsmul]
  congr 1
  apply Subtype.ext
  apply coefficientChainInclusion_injective R148QZReducedH0.coefficients m (U ∩ V)
  rw [qzRelativeCapToAbsoluteCycleMap_apply]
  change (coefficientChainMap R148QZReducedH0.coefficients
      (singularSubspaceInclusion (U ∩ V))).f m
      (qzRelativeCapProductToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V))
        (k + 1) m (f.f (k + 1) β.val) w.val) =
    (coefficientChainMap R148QZReducedH0.coefficients
      (singularSubspaceInclusion (U ∩ V))).f m ((-1 : ℤ) ^ (k + 1) • s.val)
  rw [← hw]
  erw [map_zsmul]
  exact (qzRelativeCap_subspace_representative (A ∪ B) (U ∩ V)
    (k + 1) m β.val _ a hca).trans (by simpa only [hdp] using hs)

/-- The signed square on genuine relative Q/Z cohomology and absolute Q/Z
homology. The only compatibility hypothesis relates the two specified
integer orientation classes under the actual restriction/inclusion maps. -/
theorem qzRelativeCohomologyCapToAbsolute_mayerVietoris
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (α : qzRelativeCohomology (TopCat.of X) (A ∩ B) k)
    (γ : integralRelativeHomology (k + m + 1) (A ∩ B))
    (ω : integralRelativeHomology ((k + 1) + m) (subspaceIntersection (A ∪ B) (U ∩ V)))
    (hω : integralRelativeHomologyMap ((k + 1) + m) (singularSubspaceInclusion (U ∩ V))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ω =
        eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
          (show k + m + 1 = (k + 1) + m by omega))
          (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
            (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) γ)) :
    qzRelativeCohomologyCapToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V)) (k + 1) m
        (qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
          (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) (k + 1)
          (qzRelativeMayerVietorisConnecting k A B hA hB α)) ω =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (qzRelativeCohomologyCapToAbsolute (A ∩ B) k (m + 1) α γ) := by
  obtain ⟨φ, hφ⟩ := moduleHomologyClass_surjective
    ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc k) α
  obtain ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩ :=
    exists_qzRelativeMayerVietorisConnecting_cap_representative k A B hA hB φ
  obtain ⟨c, z, a, w, hcU, hcV, hdc, hz, hzclass, hw, hca, hwclass⟩ :=
    exists_relative_cap_mayerVietoris_representatives k m U V A B hU hV hA hB hUA hVB γ ω hω
  have hs := qzRelativeCap_mayerVietoris_representative
    k m U V A B hU hV hUV φ β p q hp hq hpq hdp c hcU hcV hdc z hz a w hw hca
  rw [hφ] at hβ
  rw [hφ, hzclass, hwclass, ← hβ] at hs
  exact hs

end RauzyN4.R148QZRelativeCapMayerVietoris
