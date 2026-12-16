import RauzyN4.SurfaceBoundaryChainSupport

/-!
The entire single boundary of an orientable finite surface maps to zero
in rational first homology.  A coherent orientation supplies the actual
finite two-chain.  Its boundary is a nonzero cycle on the actual
boundary polygon; the polygon has one-dimensional first homology, so
all of its cycles are multiples of that actual bounding cycle.
-/

noncomputable section
open Set Topology Classical CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex

namespace RauzyN4.SurfaceSingleBoundaryHomology

open OrderedChainInclusion SurfaceBoundaryChainSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem boundaryComplex_eq_canonical
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d : DecidableEq F) (n : ℕ) (K : Geometry.SimplicialComplex ℝ F) :
    @boundaryComplex F _ _ d n K =
      @boundaryComplex F _ _ (Classical.decEq F) n K :=
  congrArg (fun d' : DecidableEq F => @boundaryComplex F _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq F))

def boundaryInclusion (K : Geometry.SimplicialComplex ℝ E) :
    C((boundaryComplex 2 K).space, K.space) :=
  ⟨Set.inclusion (boundaryComplex_space_subset 2 K), continuous_inclusion _⟩

private theorem finrank_normalized_cycles_one_of_circle
    [LinearOrder E] (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (hB : IsPLSphere 1 B.space) :
    Module.finrank ℚ (LinearMap.ker
      (((orderedSimplicialSet B.toPreAbstractSimplicialComplex).normalizedChainComplex
        (ModuleCat.of ℚ ℚ)).d 1 0).hom) = 1 := by
  let X := orderedSimplicialSet B.toPreAbstractSimplicialComplex
  let C := X.normalizedChainComplex (ModuleCat.of ℚ ℚ)
  letI : X.HasDimensionLT 2 := orderedSimplicialSet_hasDimensionLT
    B.toPreAbstractSimplicialComplex 2 (fun s hs => hB.isCombinatorialManifold.card_le B hs)
  letI : Subsingleton (C.X 2) := ModuleCat.subsingleton_of_isZero
    (X.isZero_normalizedChainComplex_X_of_hasDimensionLT (ModuleCat.of ℚ ℚ) 2 2)
  letI : FiniteDimensional ℚ (C.X 1) :=
    DifferentialGeometry.SSet.finiteDimensional_normalizedChainComplex_X X (ModuleCat.of ℚ ℚ) 1
  letI : FiniteDimensional ℚ (C.sc' 2 1 0).X₂ := by
    change FiniteDimensional ℚ (C.X 1)
    infer_instance
  have hd : (C.d 2 1).hom = 0 := by
    apply LinearMap.ext
    intro x
    rw [show x = 0 from Subsingleton.elim _ _, map_zero]
    rfl
  have hker := DifferentialGeometry.ShortComplex.finrank_ker_eq_homology_add_range (C.sc' 2 1 0)
  change Module.finrank ℚ (LinearMap.ker (C.d 1 0).hom) =
    Module.finrank ℚ (C.sc' 2 1 0).homology +
      Module.finrank ℚ (LinearMap.range (C.d 2 1).hom) at hker
  rw [hd, LinearMap.range_zero, finrank_bot, add_zero] at hker
  have he := (geometricHomologyIso (k := ℚ) B 1).toLinearEquiv.finrank_eq
  change Module.finrank ℚ (C.homology 1) = DifferentialGeometry.Homology.bettiOne B.space at he
  have hsc := (C.homologyIsoSc' 2 1 0 (by simp) (by simp)).toLinearEquiv.finrank_eq
  exact hker.trans (hsc.symm.trans (he.trans (bettiOne_polygon B hB)))

/-- This is the literal original boundary inclusion.  Neither a
bounding chain nor vanishing of its homology map is an input. -/
theorem boundary_homologyMap_eq_zero
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K)
    (hor : IsOrientable 2 K)
    (hcircle : IsPLSphere 1 (boundaryComplex 2 K).space) :
    (((singularHomologyFunctor (ModuleCat ℚ) 1).obj (ModuleCat.of ℚ ℚ)).map
      (TopCat.ofHom (boundaryInclusion K))) = 0 := by
  obtain ⟨o⟩ := hor
  letI : LinearOrder E := o.vertexOrder
  letI : DecidableEq E := Classical.decEq E
  let B := boundaryComplex 2 K
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  let hBK : B ≤ K := boundaryComplex_faces_subset 2 K
  let C := (orderedSimplicialSet B.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of ℚ ℚ)
  let D := (orderedSimplicialSet K.toPreAbstractSimplicialComplex).normalizedChainComplex
    (ModuleCat.of ℚ ℚ)
  let φ : C ⟶ D := _root_.SSet.normalizedChainComplexMap (orderedInclusion hBK)
    (ModuleCat.of ℚ ℚ)
  let u : TopFace K → ℚ := fun s => (o.sign s.1 : ℚ)
  let du := orderedNormalizedBoundary (k := ℚ) K.toPreAbstractSimplicialComplex 1 u
  let b : Edge B → ℚ := fun e => du ⟨e.1, hBK e.2.1, e.2.2⟩
  let w : D.X 2 := (orderedNormalizedChainEquiv (k := ℚ) K.toPreAbstractSimplicialComplex 2).symm u
  let z : C.X 1 := (orderedNormalizedChainEquiv (k := ℚ) B.toPreAbstractSimplicialComplex 1).symm b
  have hcoef : extendCoefficients hBK 1 b = du := by
    funext e
    by_cases heB : e.1 ∈ B.faces
    · have heB' : e.1 ∈ B.toPreAbstractSimplicialComplex := heB
      simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_pos heB']
    · have hco : (faceCofaces K e.1 3).card ≠ 1 := by
        intro hone
        apply heB
        dsimp only [B]
        simpa only [boundaryComplex_eq_canonical] using
          (hK.mem_boundaryComplex_iff_card_cofaces_eq_one K e.2.1 e.2.2).mpr hone
      have ho := o.coherent e.1 e.2.1 e.2.2 hco
      have hdu : du e = 0 := by
        change orderedNormalizedBoundary (k := ℚ) K.toPreAbstractSimplicialComplex 1
          (fun s => (o.sign s.1 : ℚ)) e = 0
        rw [orderedNormalizedBoundary_intCast_apply o.vertexOrder K 1 o.sign e, ho,
          Int.cast_zero]
      have heB' : e.1 ∉ B.toPreAbstractSimplicialComplex := heB
      simp only [extendCoefficients, LinearMap.coe_mk, AddHom.coe_mk]
      rw [dif_neg heB', hdu]
  have himage : φ.f 1 z = (D.d 2 1) w := by
    apply (orderedNormalizedChainEquiv (k := ℚ) K.toPreAbstractSimplicialComplex 1).injective
    rw [normalized_inclusion_coordinates]
    change extendCoefficients hBK 1
      (orderedNormalizedChainEquiv (k := ℚ) B.toPreAbstractSimplicialComplex 1
        ((orderedNormalizedChainEquiv (k := ℚ) B.toPreAbstractSimplicialComplex 1).symm b)) = du
    rw [LinearEquiv.apply_symm_apply, hcoef]
  have hcycle : (C.d 1 0) z = 0 := by
    apply normalized_inclusion_injective hBK 0
    have h := ConcreteCategory.congr_hom (φ.comm 1 0) z
    change (D.d 1 0) (φ.f 1 z) = φ.f 0 ((C.d 1 0) z) at h
    rw [himage] at h
    have hdd := ConcreteCategory.congr_hom (D.d_comp_d 2 1 0) w
    change (D.d 1 0) ((D.d 2 1) w) = 0 at hdd
    change φ.f 0 ((C.d 1 0) z) = φ.f 0 0
    rw [map_zero]
    exact h.symm.trans hdd
  have hbne : b ≠ 0 := by
    obtain ⟨x, hx⟩ := hcircle.nonempty
    obtain ⟨s, hs, _⟩ := B.mem_space_iff.mp hx
    obtain ⟨e, he, _, hecard⟩ :=
      hcircle.isCombinatorialManifold.isCombinatorialManifoldWithBoundary.exists_face_superset_card_eq hs
    let eB : Edge B := ⟨e, he, hecard⟩
    let eK : Edge K := ⟨e, hBK he, hecard⟩
    have hiff : e ∈ B.faces ↔ (faceCofaces K e 3).card = 1 := by
      dsimp only [B]
      simpa only [boundaryComplex_eq_canonical] using
        hK.mem_boundaryComplex_iff_card_cofaces_eq_one K eK.2.1 eK.2.2
    have hone := hiff.mp he
    obtain ⟨t, hco⟩ := Finset.card_eq_one.mp hone
    have htco : t ∈ faceCofaces K e 3 := by rw [hco]; exact Finset.mem_singleton_self _
    obtain ⟨htK, htcard, het⟩ := (mem_faceCofaces K).mp htco
    let tK : TopFace K := ⟨t, htK, htcard⟩
    have hbval : b eB = (o.sign t : ℚ) *
        (simplexBoundaryCoefficient o.vertexOrder t e : ℚ) :=
      boundary_apply_singleton K u eK tK hco
    have hbnon : b eB ≠ 0 := by
      rw [hbval]
      apply mul_ne_zero
      · rcases o.sign_top t htK htcard with h | h <;> simp [h]
      · rcases simplexBoundaryCoefficient_eq_one_or_neg_one o.vertexOrder het
          (by omega) with h | h <;> simp [h]
    intro hz
    exact hbnon (congrFun hz eB)
  let zc : LinearMap.ker (C.d 1 0).hom := ⟨z, hcycle⟩
  have hzc : zc ≠ 0 := by
    intro hz
    have hzval : z = 0 := congrArg Subtype.val hz
    have h := congrArg (orderedNormalizedChainEquiv (k := ℚ) B.toPreAbstractSimplicialComplex 1) hzval
    exact hbne (by simpa only [z, LinearEquiv.apply_symm_apply, map_zero] using h)
  have hdim : Module.finrank ℚ (LinearMap.ker (C.d 1 0).hom) = 1 :=
    finrank_normalized_cycles_one_of_circle B hcircle
  have hzero : _root_.HomologicalComplex.homologyMap φ 1 = 0 := by
    apply homologyMap_one_eq_zero_of_cycle_fillings φ
    intro c hc
    obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one hdim hzc
      (⟨c, hc⟩ : LinearMap.ker (C.d 1 0).hom)
    have hac : a • z = c := congrArg Subtype.val ha
    refine ⟨a • w, ?_⟩
    rw [map_smul, ← himage, ← map_smul, hac]
  have hgeo : geometricInclusion hBK = TopCat.ofHom (boundaryInclusion K) := rfl
  simpa only [hgeo] using
    geometric_homologyMap_eq_zero_of_normalized_eq_zero (k := ℚ) hBK 1 hzero

end RauzyN4.SurfaceSingleBoundaryHomology
