import RauzyN4.PinnedLoopCompatible

/-!
Literal inclusion of finite ordered simplicial chains.  In face
coordinates it extends coefficients by zero.  The final two lemmas
transport an actual cycle-filling proof to the singular homology map
of the actual geometric inclusion.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.SimplicialComplex

namespace RauzyN4.OrderedChainInclusion

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

section OrderedChains

variable {k ι : Type} [Field k] [LinearOrder ι]
  {L K : PreAbstractSimplicialComplex ι} [Finite L.faces] [Finite K.faces]

abbrev Face (K : PreAbstractSimplicialComplex ι) (n : ℕ) :=
  {s : Finset ι // s ∈ K ∧ s.card = n + 1}

def extendCoefficients (h : L ≤ K) (n : ℕ) :
    (Face L n → k) →ₗ[k] (Face K n → k) where
  toFun c s := if hs : s.1 ∈ L then c ⟨s.1, hs, s.2.2⟩ else 0
  map_add' c d := by
    funext s
    split <;> simp_all
  map_smul' a c := by
    funext s
    split <;> simp_all

theorem extendCoefficients_apply (h : L ≤ K) (n : ℕ)
    (c : Face L n → k) (s : Face L n) :
    extendCoefficients h n c ⟨s.1, h s.2.1, s.2.2⟩ = c s := by
  simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk, dif_pos s.2.1]

theorem extendCoefficients_injective (h : L ≤ K) (n : ℕ) :
    Function.Injective (extendCoefficients (k := k) h n) := by
  intro c d hcd
  funext s
  have hs := congrFun hcd (⟨s.1, h s.2.1, s.2.2⟩ : Face K n)
  simpa only [extendCoefficients_apply] using hs

/-- No simplicial map or chosen coefficient identification is an input:
this is the actual normalized chain map of the actual inclusion. -/
theorem normalized_inclusion_coordinates (h : L ≤ K) (n : ℕ)
    (c : ((orderedSimplicialSet L).normalizedChainComplex (ModuleCat.of k k)).X n) :
    orderedNormalizedChainEquiv (k := k) K n
      ((_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)).f n c) =
    extendCoefficients h n (orderedNormalizedChainEquiv (k := k) L n c) := by
  letI : Finite (Face L n) := Finite.of_injective
    (fun s : Face L n => (⟨s.1, s.2.1⟩ : L.faces)) (by
      intro s t hst
      exact Subtype.ext (congrArg (fun u : L.faces => (u : Finset ι)) hst))
  letI : Fintype (Face L n) := Fintype.ofFinite _
  let eL := orderedNormalizedChainEquiv (k := k) L n
  let eK := orderedNormalizedChainEquiv (k := k) K n
  let m := (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)).f n
  have hm : eK.toLinearMap.comp (m.hom.comp eL.symm.toLinearMap) =
      extendCoefficients h n := by
    apply (Pi.basisFun k (Face L n)).ext
    intro s
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    change eK (m (eL.symm (Pi.single s 1))) = extendCoefficients h n (Pi.single s 1)
    let x := orderedSimplexOfFace L s.1 s.2.1 s.2.2
    let t : Face K n := ⟨s.1, h s.2.1, s.2.2⟩
    have hgen : eL.symm (Pi.single s 1) =
        ((orderedSimplicialSet L).ιNormalizedChainComplex
          (R := ModuleCat.of k k) x.1).hom 1 := by
      apply eL.injective
      rw [eL.apply_symm_apply]
      exact (orderedNormalizedChainEquiv_generator (k := k) L n s).symm
    have hx : (orderedInclusion h).app _ x.1 =
        (orderedSimplexOfFace K t.1 t.2.1 t.2.2).1 := rfl
    have hmap := ConcreteCategory.congr_hom
      (_root_.SSet.ι_normalizedChainComplexMap_f (orderedInclusion h)
        (ModuleCat.of k k) x.1) (1 : k)
    change m (((orderedSimplicialSet L).ιNormalizedChainComplex
        (R := ModuleCat.of k k) x.1).hom 1) = _ at hmap
    rw [hgen, hmap, hx]
    change orderedNormalizedChainEquiv (k := k) K n
      (((orderedSimplicialSet K).ιNormalizedChainComplex
        (R := ModuleCat.of k k) (orderedSimplexOfFace K t.1 t.2.1 t.2.2).1).hom 1) = _
    rw [orderedNormalizedChainEquiv_generator]
    funext u
    by_cases hu : u.1 ∈ L
    · let v : Face L n := ⟨u.1, hu, u.2.2⟩
      have huv : u = t ↔ v = s := by
        constructor
        · intro he
          exact Subtype.ext (congrArg (fun w : Face K n => w.1) he)
        · intro he
          exact Subtype.ext (congrArg (fun w : Face L n => w.1) he)
      simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hu,
        Pi.single_apply]
      change (if u = t then (1 : k) else 0) = (if v = s then 1 else 0)
      by_cases het : u = t
      · have hes : v = s := huv.mp het
        simp only [if_pos het, if_pos hes]
      · have hes : v ≠ s := fun hvs => het (huv.mpr hvs)
        simp only [if_neg het, if_neg hes]
    · have htu : u ≠ t := by
        intro he
        apply hu
        have hval : u.1 = s.1 := congrArg (fun w : Face K n => w.1) he
        rw [hval]
        exact s.2.1
      simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk, dif_neg hu,
        Pi.single_apply, htu, ↓reduceIte]
  have h := LinearMap.congr_fun hm (eL c)
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, eL.symm_apply_apply] using h

theorem normalized_inclusion_injective (h : L ≤ K) (n : ℕ) :
    Function.Injective
      ((_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)).f n) := by
  intro c d hcd
  apply (orderedNormalizedChainEquiv (k := k) L n).injective
  apply extendCoefficients_injective h n
  rw [← normalized_inclusion_coordinates, ← normalized_inclusion_coordinates, hcd]

end OrderedChains

section Homology

variable {k : Type} [Field k]

/-- Pointwise filling of all cycles pays the actual induced map on
homology.  No nullhomology map is assumed. -/
theorem homologyMap_one_eq_zero_of_cycle_fillings
    {C D : ChainComplex (ModuleCat k) ℕ} (φ : C ⟶ D)
    (hfill : ∀ c : C.X 1, (C.d 1 0) c = 0 →
      ∃ d : D.X 2, (D.d 2 1) d = φ.f 1 c) :
    _root_.HomologicalComplex.homologyMap φ 1 = 0 := by
  apply (cancel_epi (C.homologyπ 1)).mp
  apply (cancel_mono (D.homologyι 1)).mp
  rw [comp_zero, zero_comp, Category.assoc,
    _root_.HomologicalComplex.homologyπ_naturality_assoc,
    _root_.HomologicalComplex.homology_π_ι,
    ← Category.assoc, _root_.HomologicalComplex.cyclesMap_i, Category.assoc]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (D.pOpcycles 1) (φ.f 1 ((C.iCycles 1) z)) = 0
  obtain ⟨d, hd⟩ := hfill ((C.iCycles 1) z) (by
    exact ConcreteCategory.congr_hom (C.iCycles_d 1 0) z)
  rw [← hd]
  exact ConcreteCategory.congr_hom (D.d_pOpcycles 2 1) d

end Homology

section Geometric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  {k : Type} [Field k]

/-- The actual comparison of normalized ordered chains with singular
homology of the geometric carrier. -/
def geometricHomologyIso (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (n : ℕ) :
    ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
      (ModuleCat.of k k)).homology n ≅
    (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).obj
      (TopCat.of K.space)) :=
  (isoOfQuasiIsoAt
      ((orderedSimplicialSet K.toPreAbstractSimplicialComplex).toNormalizedChainComplex
        (ModuleCat.of k k)) n).symm ≪≫
    DifferentialGeometry.SSet.realizationHomologyIso (ModuleCat.of k k)
      (orderedSimplicialSet K.toPreAbstractSimplicialComplex) n ≪≫
    (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).mapIso
      (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K)))

theorem geometricHomologyIso_naturality
    {L K : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite K.faces]
    (h : L ≤ K) (n : ℕ) :
    _root_.HomologicalComplex.homologyMap
        (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)) n ≫
      (geometricHomologyIso (k := k) K n).hom =
    (geometricHomologyIso (k := k) L n).hom ≫
      (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).map
        (geometricInclusion h)) := by
  let X := orderedSimplicialSet L.toPreAbstractSimplicialComplex
  let Y := orderedSimplicialSet K.toPreAbstractSimplicialComplex
  let R := ModuleCat.of k k
  let H := (singularHomologyFunctor (ModuleCat k) n).obj R
  let eL := isoOfQuasiIsoAt (X.toNormalizedChainComplex R) n
  let eK := isoOfQuasiIsoAt (Y.toNormalizedChainComplex R) n
  let m := _root_.HomologicalComplex.homologyMap
    (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) R) n
  let u := _root_.SSet.homologyMap (orderedInclusion h) R n
  have hn : eL.hom ≫ m = u ≫ eK.hom := by
    change _root_.HomologicalComplex.homologyMap (X.toNormalizedChainComplex R) n ≫
        _root_.HomologicalComplex.homologyMap
          (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) R) n =
      _root_.HomologicalComplex.homologyMap
        (_root_.SSet.chainComplexMap (orderedInclusion h) R) n ≫
        _root_.HomologicalComplex.homologyMap (Y.toNormalizedChainComplex R) n
    rw [← _root_.HomologicalComplex.homologyMap_comp,
      _root_.SSet.toNormalizedChainComplex_normalizedChainComplexMap,
      _root_.HomologicalComplex.homologyMap_comp]
  have hn' : m ≫ eK.inv = eL.inv ≫ u := by
    have hh := congrArg (fun a => eL.inv ≫ a ≫ eK.inv) hn
    simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
      Category.comp_id] using hh
  have hg : u ≫ (DifferentialGeometry.SSet.realizationHomologyIso R Y n).hom ≫
        H.map (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K)).hom =
      (DifferentialGeometry.SSet.realizationHomologyIso R X n).hom ≫
        H.map (TopCat.isoOfHomeo (geometricRealizationHomeomorphism L)).hom ≫
        H.map (geometricInclusion h) := by
    rw [← Category.assoc,
      DifferentialGeometry.SSet.realizationHomologyIso_naturality,
      Category.assoc, ← H.map_comp, geometricRealizationHomeomorphism_inclusion,
      H.map_comp]
  change m ≫ (eK.inv ≫
      (DifferentialGeometry.SSet.realizationHomologyIso R Y n).hom ≫
      H.map (TopCat.isoOfHomeo (geometricRealizationHomeomorphism K)).hom) =
    (eL.inv ≫ (DifferentialGeometry.SSet.realizationHomologyIso R X n).hom ≫
      H.map (TopCat.isoOfHomeo (geometricRealizationHomeomorphism L)).hom) ≫
      H.map (geometricInclusion h)
  rw [← Category.assoc, hn', Category.assoc, hg]
  simp only [Category.assoc]

theorem geometric_homologyMap_eq_zero_of_normalized_eq_zero
    {L K : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite K.faces]
    (h : L ≤ K) (n : ℕ)
    (hz : _root_.HomologicalComplex.homologyMap
      (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)) n = 0) :
    (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).map
      (geometricInclusion h)) = 0 := by
  apply (cancel_epi (geometricHomologyIso (k := k) L n).hom).mp
  rw [← geometricHomologyIso_naturality, hz, zero_comp, comp_zero]

theorem geometric_homologyMap_injective_of_normalized_injective
    {L K : Geometry.SimplicialComplex ℝ E} [Finite L.faces] [Finite K.faces]
    (h : L ≤ K) (n : ℕ)
    (hi : Function.Injective (_root_.HomologicalComplex.homologyMap
      (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)) n)) :
    Function.Injective
      (((singularHomologyFunctor (ModuleCat k) n).obj (ModuleCat.of k k)).map
        (geometricInclusion h)) := by
  intro x y hxy
  apply (geometricHomologyIso (k := k) L n).toLinearEquiv.symm.injective
  apply hi
  apply (geometricHomologyIso (k := k) K n).toLinearEquiv.injective
  have hx := ConcreteCategory.congr_hom (geometricHomologyIso_naturality (k := k) h n)
    ((geometricHomologyIso (k := k) L n).inv x)
  have hy := ConcreteCategory.congr_hom (geometricHomologyIso_naturality (k := k) h n)
    ((geometricHomologyIso (k := k) L n).inv y)
  have hex : (geometricHomologyIso (k := k) L n).hom
      ((geometricHomologyIso (k := k) L n).inv x) = x :=
    (geometricHomologyIso (k := k) L n).toLinearEquiv.apply_symm_apply x
  have hey : (geometricHomologyIso (k := k) L n).hom
      ((geometricHomologyIso (k := k) L n).inv y) = y :=
    (geometricHomologyIso (k := k) L n).toLinearEquiv.apply_symm_apply y
  change (geometricHomologyIso (k := k) K n).hom
      (_root_.HomologicalComplex.homologyMap
        (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)) n
          ((geometricHomologyIso (k := k) L n).inv x)) = _ at hx
  change (geometricHomologyIso (k := k) K n).hom
      (_root_.HomologicalComplex.homologyMap
        (_root_.SSet.normalizedChainComplexMap (orderedInclusion h) (ModuleCat.of k k)) n
          ((geometricHomologyIso (k := k) L n).inv y)) = _ at hy
  simp only [ConcreteCategory.comp_apply] at hx hy
  rw [hex] at hx
  rw [hey] at hy
  exact hx.trans (hxy.trans hy.symm)

end Geometric

end RauzyN4.OrderedChainInclusion
