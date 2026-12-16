import RauzyN4.R148QZRelativeMayerVietorisUnion
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyConnecting
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ModuleHomologyMaps

/-! Actual cochain representatives for the Q/Z relative Mayer–Vietoris
connecting morphism. The correction from the two-set model to the actual
union quotient is proved, not supplied as a representative hypothesis. -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Set
open DifferentialGeometry.Topology
open RauzyN4.R148InjectiveHomologyDual RauzyN4.R148QZRelativeCohomology
open RauzyN4.R148QZRelativeMayerVietoris RauzyN4.R148QZRelativeMayerVietorisUnion
open RauzyN4.R148QZCapChains RauzyN4.R148QZRelativeCapChains
namespace RauzyN4.R148QZRelativeMVRepresentatives
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X]

private abbrev relativeInclusion (A : Set X) :
    qzRelativeCochains (TopCat.of X) A ⟶ qzSingularCochains (TopCat.of X) :=
  (qzPairSequence (TopCat.of X) A).f
private abbrev ambientPullback (n : ℕ) {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    (f : ContinuousMap Y Z) :=
  (qzCochainMap (IntegerHomology.chains.map (TopCat.ofHom f))).f n
private theorem relativeInclusion_comp (A : Set X) :
    relativeInclusion A ≫ (qzPairSequence (TopCat.of X) A).g = 0 :=
  (qzPairSequence (TopCat.of X) A).zero
private theorem ambientCochainMap_id :
    qzCochainMap (IntegerHomology.chains.map (𝟙 (TopCat.of X))) =
      𝟙 (qzSingularCochains (TopCat.of X)) := by
  rw [CategoryTheory.Functor.map_id, qzCochainMap_id]

private theorem relativeInclusion_id {A B : Set X} (hAB : A ⊆ B) :
    qzRelativeCochainMap (𝟙 (TopCat.of X)) hAB ≫ relativeInclusion A =
      relativeInclusion B := by
  rw [qzRelativeCochainMap_inclusion, ambientCochainMap_id]
  exact Category.comp_id (relativeInclusion B)

private theorem qzTwoSetRelativeCochainDifference_fst (n : ℕ) (A B : Set X)
    (ω : (qzTwoSetRelativeCochains A B).X n) :
    (biprod.fst : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
      (qzRelativeCochains (TopCat.of X)) A).f n ((qzTwoSetRelativeCochainDifference A B).f n ω) =
      (pullback.fst (relativeInclusion A)
        (relativeInclusion B)).f n ω := by
  exact congrArg (fun f : (qzTwoSetRelativeCochains A B).X n ⟶
    ((qzRelativeCochains (TopCat.of X)) A).X n => f ω)
    (HomologicalComplex.biprod_lift_fst_f _ _ n)

private theorem qzRelativeCochainInterSum_apply (n : ℕ) (A B : Set X)
    (b : ((qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B).X n) :
    (qzRelativeCochainInterSum A B).f n b =
      (qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ A from Set.inter_subset_left)).f n
        ((biprod.fst : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
          (qzRelativeCochains (TopCat.of X)) A).f n b) +
      (qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ B from Set.inter_subset_right)).f n
        ((biprod.snd : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
          (qzRelativeCochains (TopCat.of X)) B).f n b) := by
  have h := congrArg (fun f : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
    (qzRelativeCochains (TopCat.of X)) (A ∩ B) => f.f n b)
    (biprod.desc_eq
      (f := qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ A from Set.inter_subset_left))
      (g := qzRelativeCochainMap (𝟙 (TopCat.of X))
        (show A ∩ B ⊆ B from Set.inter_subset_right)))
  exact h

private theorem qzTwoSetRelativeCochainDifference_fst_of_eq_coboundary (n : ℕ) (A B : Set X)
    (ω : (qzTwoSetRelativeCochains A B).X (n + 1))
    (b : ((qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B).X n)
    (h : (qzTwoSetRelativeCochainDifference A B).f (n + 1) ω =
      ((qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B).d n (n + 1) b) :
    (pullback.fst (relativeInclusion A)
      (relativeInclusion B)).f (n + 1) ω =
      ((qzRelativeCochains (TopCat.of X)) A).d n (n + 1)
        ((biprod.fst : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
          (qzRelativeCochains (TopCat.of X)) A).f n b) := by
  let p : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶
    (qzRelativeCochains (TopCat.of X)) A := biprod.fst
  have hp := congrArg (p.f (n + 1)) h
  rw [qzTwoSetRelativeCochainDifference_fst] at hp
  exact hp.trans (congrArg (fun f : ((qzRelativeCochains (TopCat.of X)) A ⊞
    (qzRelativeCochains (TopCat.of X)) B).X n ⟶ ((qzRelativeCochains (TopCat.of X)) A).X (n + 1) => f b)
    (p.comm n (n + 1))).symm

private theorem relative_cochain_pullback_zero (n : ℕ) (A : Set X)
    (p : ((qzRelativeCochains (TopCat.of X)) A).X n) :
    ambientPullback n (singularSubspaceInclusion A)
      ((relativeInclusion A).f n p) = 0 :=
  congrArg (fun f : (qzRelativeCochains (TopCat.of X)) A ⟶ qzSingularCochains (TopCat.of A) => f.f n p)
    (relativeInclusion_comp A)

private theorem twoSet_cochain_ambient_eq (n : ℕ) (A B : Set X)
    (p : (qzTwoSetRelativeCochains A B).X n) :
    (relativeInclusion A).f n
      ((pullback.fst (relativeInclusion A)
        (relativeInclusion B)).f n p) =
    (relativeInclusion B).f n
      ((pullback.snd (relativeInclusion A)
        (relativeInclusion B)).f n p) :=
  congrArg (fun f : qzTwoSetRelativeCochains A B ⟶ qzSingularCochains (TopCat.of X) => f.f n p)
    (pullback.condition (f := relativeInclusion A)
      (g := relativeInclusion B))

private theorem twoSet_cochain_comparison_ambient (n : ℕ) (A B : Set X)
    (p : ((qzRelativeCochains (TopCat.of X)) (A ∪ B)).X n) :
    (relativeInclusion A).f n
      ((pullback.fst (relativeInclusion A)
        (relativeInclusion B)).f n
        ((qzRelativeCochainUnionComparison A B).f n p)) =
      (relativeInclusion (A ∪ B)).f n p := by
  have h : qzRelativeCochainUnionComparison A B ≫
      pullback.fst (relativeInclusion A)
        (relativeInclusion B) ≫ relativeInclusion A =
      relativeInclusion (A ∪ B) := by
    unfold qzRelativeCochainUnionComparison
    erw [pullback.lift_fst_assoc]
    exact relativeInclusion_id subset_union_left
  exact congrArg (fun f : (qzRelativeCochains (TopCat.of X)) (A ∪ B) ⟶
    qzSingularCochains (TopCat.of X) => f.f n p) h

private theorem relative_cochain_inter_map_ambient (n : ℕ) (A C : Set X) (hCA : C ⊆ A)
    (p : ((qzRelativeCochains (TopCat.of X)) A).X n) :
    (relativeInclusion C).f n
      ((qzRelativeCochainMap (𝟙 (TopCat.of X)) hCA).f n p) =
      (relativeInclusion A).f n p := by
  have h := relativeInclusion_id hCA
  exact congrArg (fun f : (qzRelativeCochains (TopCat.of X)) A ⟶ qzSingularCochains (TopCat.of X) => f.f n p) h

private theorem cochain_differential_apply {K L : CochainComplex (ModuleCat.{0} Scalars) ℕ}
    (f : K ⟶ L) (n : ℕ) (p : K.X n) :
    L.d n (n + 1) (f.f n p) = f.f (n + 1) (K.d n (n + 1) p) :=
  congrArg (fun g : K.X n ⟶ L.X (n + 1) => g p) (f.comm n (n + 1))

private theorem exists_relative_cochain_decomposition_of_correction (n : ℕ) (A B : Set X)
    (φ : ((qzRelativeCochains (TopCat.of X)) (A ∩ B)).X n)
    (b : ((qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B).X n)
    (ω : (qzTwoSetRelativeCochains A B).X (n + 1))
    (β : ((qzRelativeCochains (TopCat.of X)) (A ∪ B)).X (n + 1))
    (η : (qzTwoSetRelativeCochains A B).X n)
    (hb : (qzRelativeCochainInterSum A B).f n b = φ)
    (hω : (qzTwoSetRelativeCochainDifference A B).f (n + 1) ω =
      ((qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B).d n (n + 1) b)
    (hη : (qzTwoSetRelativeCochains A B).d n (n + 1) η =
      (qzRelativeCochainUnionComparison A B).f (n + 1) β - ω) :
    ∃ p q : (qzSingularCochains (TopCat.of X)).X n,
      ambientPullback n (singularSubspaceInclusion A) p = 0 ∧
      ambientPullback n (singularSubspaceInclusion B) q = 0 ∧
      p + q = (relativeInclusion (A ∩ B)).f n φ ∧
      (qzSingularCochains (TopCat.of X)).d n (n + 1) p =
        (relativeInclusion (A ∪ B)).f (n + 1) β := by
  let pA : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶ (qzRelativeCochains (TopCat.of X)) A :=
    biprod.fst
  let pB : (qzRelativeCochains (TopCat.of X)) A ⊞ (qzRelativeCochains (TopCat.of X)) B ⟶ (qzRelativeCochains (TopCat.of X)) B :=
    biprod.snd
  let fA : qzTwoSetRelativeCochains A B ⟶ (qzRelativeCochains (TopCat.of X)) A :=
    pullback.fst (relativeInclusion A) (relativeInclusion B)
  let fB : qzTwoSetRelativeCochains A B ⟶ (qzRelativeCochains (TopCat.of X)) B :=
    pullback.snd (relativeInclusion A) (relativeInclusion B)
  let ιA : qzRelativeCochains (TopCat.of X) A ⟶ qzSingularCochains (TopCat.of X) :=
    relativeInclusion A
  let ιB : qzRelativeCochains (TopCat.of X) B ⟶ qzSingularCochains (TopCat.of X) :=
    relativeInclusion B
  let p : (qzSingularCochains (TopCat.of X)).X n := ιA.f n (pA.f n b + fA.f n η)
  let q : (qzSingularCochains (TopCat.of X)).X n := ιB.f n (pB.f n b - fB.f n η)
  refine ⟨p, q, relative_cochain_pullback_zero n A _, relative_cochain_pullback_zero n B _, ?_, ?_⟩
  · have hc : ιA.f n (fA.f n η) = ιB.f n (fB.f n η) :=
      twoSet_cochain_ambient_eq n A B η
    have hs := congrArg ((relativeInclusion (A ∩ B)).f n) hb
    rw [qzRelativeCochainInterSum_apply, map_add,
      relative_cochain_inter_map_ambient, relative_cochain_inter_map_ambient] at hs
    dsimp only [p, q]
    rw [map_add, map_sub, hc]
    calc
      _ = ιA.f n (pA.f n b) + ιB.f n (pB.f n b) := by abel
      _ = _ := hs
  · have hc := cochain_differential_apply ιA n (pA.f n b + fA.f n η)
    have hp : fA.f (n + 1) ω =
        ((qzRelativeCochains (TopCat.of X)) A).d n (n + 1) (pA.f n b) :=
      qzTwoSetRelativeCochainDifference_fst_of_eq_coboundary n A B ω b hω
    have he := cochain_differential_apply fA n η
    rw [hη, map_sub] at he
    have he' : ιA.f (n + 1)
        (fA.f (n + 1) ((qzRelativeCochainUnionComparison A B).f (n + 1) β)) =
        (relativeInclusion (A ∪ B)).f (n + 1) β :=
      twoSet_cochain_comparison_ambient (n + 1) A B β
    change (qzSingularCochains (TopCat.of X)).d n (n + 1)
      (ιA.f n (pA.f n b + fA.f n η)) = _
    rw [hc, map_add, ← hp, he]
    rw [map_add, map_sub, he']
    abel

private theorem connecting_comparison_class
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n).g.hom)
    (b : (qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B).X n)
    (hb : (qzRelativeCochainInterSum A B).f n b = φ.val)
    (ω : LinearMap.ker ((qzTwoSetRelativeCochains A B).sc (n + 1)).g.hom)
    (hω : (qzTwoSetRelativeCochainDifference A B).f (n + 1) ω.val =
      (qzRelativeCochains (TopCat.of X) A ⊞
        qzRelativeCochains (TopCat.of X) B).d n (n + 1) b) :
    (HomologicalComplex.homologyMap (qzRelativeCochainUnionComparison A B) (n + 1))
      (qzRelativeMayerVietorisConnecting n A B hA hB
        (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ)) =
      moduleHomologyClass ((qzTwoSetRelativeCochains A B).sc (n + 1)) ω := by
  have hc := congrArg (fun f : qzRelativeCohomology (TopCat.of X) (A ∩ B) n ⟶
      (qzTwoSetRelativeCochains A B).homology (n + 1) =>
        f (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ))
    (qzRelativeMayerVietorisConnecting_comparison n A B hA hB)
  exact hc.trans (moduleHomologyClass_connecting
    (qzTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp) φ b hb ω hω)

private theorem exists_connecting_correction
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n).g.hom)
    (b : (qzRelativeCochains (TopCat.of X) A ⊞ qzRelativeCochains (TopCat.of X) B).X n)
    (hb : (qzRelativeCochainInterSum A B).f n b = φ.val)
    (ω : LinearMap.ker ((qzTwoSetRelativeCochains A B).sc (n + 1)).g.hom)
    (hω : (qzTwoSetRelativeCochainDifference A B).f (n + 1) ω.val =
      (qzRelativeCochains (TopCat.of X) A ⊞
        qzRelativeCochains (TopCat.of X) B).d n (n + 1) b) :
    ∃ β : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)).g.hom,
      ∃ η : (qzTwoSetRelativeCochains A B).X n,
        qzRelativeMayerVietorisConnecting n A B hA hB
          (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ) =
            moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)) β ∧
        (qzTwoSetRelativeCochains A B).d n (n + 1) η =
          (qzRelativeCochainUnionComparison A B).f (n + 1) β.val -
            (show (qzTwoSetRelativeCochains A B).X (n + 1) from ω.val) := by
  obtain ⟨β, hβ⟩ := moduleHomologyClass_surjective
    ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1))
    (qzRelativeMayerVietorisConnecting n A B hA hB
      (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ))
  have hc := connecting_comparison_class n A B hA hB φ b hb ω hω
  rw [← hβ] at hc
  let P := (HomologicalComplex.shortComplexFunctor (ModuleCat.{0} Scalars)
    (ComplexShape.up ℕ) (n + 1)).map (qzRelativeCochainUnionComparison A B)
  change (ShortComplex.homologyMap P).hom _ = _ at hc
  rw [moduleHomologyClass_map, moduleHomologyClass_eq_iff] at hc
  obtain ⟨η, hη⟩ := hc
  refine ⟨β, ((qzTwoSetRelativeCochains A B).xPrevIso
    (i := n) (j := n + 1) rfl).hom η, hβ.symm, ?_⟩
  change (qzTwoSetRelativeCochains A B).dTo (n + 1) η = _ at hη
  rw [(qzTwoSetRelativeCochains A B).dTo_eq (i := n) rfl] at hη
  exact hη

/-- The actual MV image admits a genuine relative cocycle representative
β and ambient cochains p,q with δp=β, p+q=φ, p|A=0 and q|B=0. -/
theorem exists_qzRelativeMayerVietorisConnecting_cochain_representative
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n).g.hom) :
    ∃ β : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)).g.hom,
      ∃ p q : (qzSingularCochains (TopCat.of X)).X n,
        qzRelativeMayerVietorisConnecting n A B hA hB
          (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ) =
            moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)) β ∧
        (qzPairSequence (TopCat.of X) A).g.f n p = 0 ∧
        (qzPairSequence (TopCat.of X) B).g.f n q = 0 ∧
        p + q = (qzPairSequence (TopCat.of X) (A ∩ B)).f.f n φ.val ∧
        (qzSingularCochains (TopCat.of X)).d n (n + 1) p =
          (qzPairSequence (TopCat.of X) (A ∪ B)).f.f (n + 1) β.val := by
  obtain ⟨b, ω, hb, hω⟩ := exists_moduleCycle_connecting_lifts
    (qzTwoSetRelativeCochainSequence_shortExact A B) n (n + 1) (by simp) φ
  obtain ⟨β, η, hβ, hη⟩ := exists_connecting_correction n A B hA hB φ b hb ω hω
  obtain ⟨p, q, hp, hq, hpq, hdp⟩ := exists_relative_cochain_decomposition_of_correction
    n A B φ.val b ω.val β.val η hb hω hη
  exact ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩

/-- The same actual representatives in the vendor integer-chain model
used by the genuine Q/Z cap product. -/
theorem exists_qzRelativeMayerVietorisConnecting_cap_representative
    (n : ℕ) (A B : Set X) (hA : IsOpen A) (hB : IsOpen B)
    (φ : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n).g.hom) :
    ∃ β : LinearMap.ker ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)).g.hom,
      ∃ p q : coefficientCochain R148QZReducedH0.coefficients n X,
        qzRelativeMayerVietorisConnecting n A B hA hB
          (moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∩ B)).sc n) φ) =
            moduleHomologyClass ((qzRelativeCochains (TopCat.of X) (A ∪ B)).sc (n + 1)) β ∧
        p.comp ((integralSingularChainMap (singularSubspaceInclusion A)).f n).hom = 0 ∧
        q.comp ((integralSingularChainMap (singularSubspaceInclusion B)).f n).hom = 0 ∧
        p + q = qzRelativeAmbientCochain (A ∩ B) n φ.val ∧
        coefficientCoboundary R148QZReducedH0.coefficients n (n + 1) p =
          qzRelativeAmbientCochain (A ∪ B) (n + 1) β.val := by
  obtain ⟨β, p, q, hβ, hp, hq, hpq, hdp⟩ :=
    exists_qzRelativeMayerVietorisConnecting_cochain_representative n A B hA hB φ
  refine ⟨β, qzCochainOnVendor X n p, qzCochainOnVendor X n q, hβ, ?_, ?_, ?_, ?_⟩
  · have h := qzCochainOnVendor_natural n (singularSubspaceInclusion A) p
    change qzCochainOnVendor A n ((qzPairSequence (TopCat.of X) A).g.f n p) = _ at h
    rw [hp] at h
    exact h.symm.trans ((qzCochainOnVendorEquiv A n).map_zero)
  · have h := qzCochainOnVendor_natural n (singularSubspaceInclusion B) q
    change qzCochainOnVendor B n ((qzPairSequence (TopCat.of X) B).g.f n q) = _ at h
    rw [hq] at h
    exact h.symm.trans ((qzCochainOnVendorEquiv B n).map_zero)
  · have h := congrArg (qzCochainOnVendorEquiv X n) hpq
    rw [map_add] at h
    exact h
  · exact (qzCochainOnVendor_d n (n + 1) p).symm.trans
      (congrArg (qzCochainOnVendor X (n + 1)) hdp)

end RauzyN4.R148QZRelativeMVRepresentatives
