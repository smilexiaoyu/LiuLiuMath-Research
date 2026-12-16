import RauzyN4.R148CrosscutMayerVietoris
import DifferentialGeometry.Topology.Homology.Relative.Map
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-! Three actual source points and a cyclic IMAGE of the actual H1 map.

The target H1 need not be cyclic.  The four test paths are required only
in the two source cover members.  Naturality of the ordinary connecting
map is proved here from the actual small-chain pushout short complexes;
it is not an input hypothesis or a replacement connecting map.

Staging source, not locally compiled.  This agent owns this file only.
-/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open DifferentialGeometry.Topology DifferentialGeometry.Homology

namespace RauzyN4.R148LocalCyclicH1ComponentBound
open R148HomologicalPathIntersection R148CyclicH1ComponentBound

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

universe u

section ConnectingNaturality

variable {k : Type u} [Ring k] (R : ModuleCat.{u} k)
  {X Y : TopCat.{u}} {s t : Set X} {s' t' : Set Y}
  (f : X ⟶ Y) (hs : MapsTo f s s') (ht : MapsTo f t t')

private abbrev actualChainMap {A B : TopCat.{u}} (g : A ⟶ B) :=
  SSet.chainComplexMap (TopCat.toSSet.map g) R

private theorem actualChainMap_comp {A B C : TopCat.{u}}
    (g : A ⟶ B) (h : B ⟶ C) :
    actualChainMap R (g ≫ h) = actualChainMap R g ≫ actualChainMap R h := by
  change ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map (g ≫ h) =
    ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map g ≫
      ((singularChainComplexFunctor (ModuleCat.{u} k)).obj R).map h
  exact Functor.map_comp _ g h

private theorem intersection_left :
    actualChainMap R (subspaceInclusion X (show s ∩ t ⊆ s from inter_subset_left)) ≫
      actualChainMap R (relativeSubspaceMap f hs) =
    actualChainMap R (relativeSubspaceMap f (hs.inter_inter ht)) ≫
      actualChainMap R (subspaceInclusion Y (show s' ∩ t' ⊆ s' from inter_subset_left)) := by
  rw [← actualChainMap_comp, ← actualChainMap_comp]
  rfl

private theorem intersection_right :
    actualChainMap R (subspaceInclusion X (show s ∩ t ⊆ t from inter_subset_right)) ≫
      actualChainMap R (relativeSubspaceMap f ht) =
    actualChainMap R (relativeSubspaceMap f (hs.inter_inter ht)) ≫
      actualChainMap R (subspaceInclusion Y (show s' ∩ t' ⊆ t' from inter_subset_right)) := by
  rw [← actualChainMap_comp, ← actualChainMap_comp]
  rfl

/-- The map of the actual small chain complexes is defined by the actual
two-subspace pushout, with the specified restrictions of f on both members. -/
private def twoCoverMap :
    (smallSingularSimplices X (twoSetFamily X s t) : SSet).chainComplex R ⟶
      (smallSingularSimplices Y (twoSetFamily Y s' t') : SSet).chainComplex R :=
  (subspaceSmallChainSquare X s t R).desc
    (actualChainMap R (relativeSubspaceMap f hs) ≫
      SSet.chainComplexMap (firstSubspaceToSmall Y s' t') R)
    (actualChainMap R (relativeSubspaceMap f ht) ≫
      SSet.chainComplexMap (secondSubspaceToSmall Y s' t') R)
    (by
      rw [← Category.assoc, intersection_left R f hs ht, Category.assoc,
        (subspaceSmallChainSquare Y s' t' R).w, ← Category.assoc,
        ← intersection_right R f hs ht, Category.assoc])

@[reassoc (attr := simp)]
private theorem first_twoCoverMap :
    SSet.chainComplexMap (firstSubspaceToSmall X s t) R ≫
      twoCoverMap R f hs ht =
    actualChainMap R (relativeSubspaceMap f hs) ≫
      SSet.chainComplexMap (firstSubspaceToSmall Y s' t') R :=
  (subspaceSmallChainSquare X s t R).inl_desc _ _ _

@[reassoc (attr := simp)]
private theorem second_twoCoverMap :
    SSet.chainComplexMap (secondSubspaceToSmall X s t) R ≫
      twoCoverMap R f hs ht =
    actualChainMap R (relativeSubspaceMap f ht) ≫
      SSet.chainComplexMap (secondSubspaceToSmall Y s' t') R :=
  (subspaceSmallChainSquare X s t R).inr_desc _ _ _

private theorem first_inclusion (A : TopCat.{u}) (v w : Set A) :
    SSet.chainComplexMap (firstSubspaceToSmall A v w) R ≫
      smallChainMap A (twoSetFamily A v w) R =
    actualChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(v,A))) := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
    ((SSet.chainComplexFunctor _).obj R).map _ = _
  rw [← Functor.map_comp, firstSubspaceToSmall_ι]

private theorem second_inclusion (A : TopCat.{u}) (v w : Set A) :
    SSet.chainComplexMap (secondSubspaceToSmall A v w) R ≫
      smallChainMap A (twoSetFamily A v w) R =
    actualChainMap R
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(w,A))) := by
  change ((SSet.chainComplexFunctor _).obj R).map _ ≫
    ((SSet.chainComplexFunctor _).obj R).map _ = _
  rw [← Functor.map_comp, secondSubspaceToSmall_ι]

private theorem twoCoverMap_inclusion :
    twoCoverMap R f hs ht ≫ smallChainMap Y (twoSetFamily Y s' t') R =
      smallChainMap X (twoSetFamily X s t) R ≫ actualChainMap R f := by
  apply (subspaceSmallChainSquare X s t R).hom_ext
  · rw [first_twoCoverMap_assoc, first_inclusion, ← Category.assoc,
      first_inclusion, ← actualChainMap_comp, ← actualChainMap_comp]
    rfl
  · rw [second_twoCoverMap_assoc, second_inclusion, ← Category.assoc,
      second_inclusion, ← actualChainMap_comp, ← actualChainMap_comp]
    rfl

/-- This map uses the genuine non-augmented Mayer--Vietoris short complexes.
Its three arrows and both commutation proofs are explicit. -/
private def twoCoverShortComplexMap :
    subspaceSmallShortComplex X s t R ⟶ subspaceSmallShortComplex Y s' t' R where
  τ₁ := actualChainMap R (relativeSubspaceMap f (hs.inter_inter ht))
  τ₂ := biprod.map (actualChainMap R (relativeSubspaceMap f hs))
    (actualChainMap R (relativeSubspaceMap f ht))
  τ₃ := twoCoverMap R f hs ht
  comm₁₂ := by
    apply biprod.hom_ext
    · simp only [Category.assoc, biprod.lift_fst, biprod.map_fst,
        biprod.lift_fst_assoc]
      exact (intersection_left R f hs ht).symm
    · simp only [Category.assoc, biprod.lift_snd, biprod.map_snd,
        biprod.lift_snd_assoc, Preadditive.comp_neg, Preadditive.neg_comp]
      exact congrArg Neg.neg (intersection_right R f hs ht).symm
  comm₂₃ := by
    apply biprod.hom_ext'
    · simp only [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc,
        first_twoCoverMap]
    · simp only [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc,
        second_twoCoverMap]

private theorem smallConnecting_naturality (n : ℕ) :
    (subspaceSmallShortExact X s t R).δ (n + 1) n (by simp) ≫
      HomologicalComplex.homologyMap
        (actualChainMap R (relativeSubspaceMap f (hs.inter_inter ht))) n =
    HomologicalComplex.homologyMap (twoCoverMap R f hs ht) (n + 1) ≫
      (subspaceSmallShortExact Y s' t' R).δ (n + 1) n (by simp) :=
  HomologicalComplex.HomologySequence.δ_naturality (twoCoverShortComplexMap R f hs ht)
    (subspaceSmallShortExact X s t R) (subspaceSmallShortExact Y s' t' R)
    (n + 1) n (by simp)

private theorem twoCoverMap_homology_inclusion (n : ℕ) :
    HomologicalComplex.homologyMap (twoCoverMap R f hs ht) n ≫
      HomologicalComplex.homologyMap (smallChainMap Y (twoSetFamily Y s' t') R) n =
    HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) n ≫
      HomologicalComplex.homologyMap (actualChainMap R f) n := by
  rw [← HomologicalComplex.homologyMap_comp, twoCoverMap_inclusion,
    HomologicalComplex.homologyMap_comp]

private theorem twoCover_open (A : TopCat.{u}) (v w : Set A)
    (hv : IsOpen v) (hw : IsOpen w) : ∀ b, IsOpen (twoSetFamily A v w b) := by
  intro b
  cases b
  · exact hw
  · exact hv

private theorem twoCover_covers (A : TopCat.{u}) (v w : Set A)
    (hc : ∀ x : A, x ∈ v ∨ x ∈ w) : ∀ x : A, ∃ b, x ∈ twoSetFamily A v w b := by
  intro x
  rcases hc x with hx | hx
  · exact ⟨true,hx⟩
  · exact ⟨false,hx⟩

/-- Naturality of the ORIGINAL ordinary connecting map, proved from its
small-chain definition and the actual short-complex map above. -/
@[reassoc]
theorem singularMayerVietorisConnectingMap_naturality
    (hsO : IsOpen s) (htO : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsO' : IsOpen s') (htO' : IsOpen t') (hcover' : ∀ y : Y, y ∈ s' ∨ y ∈ t')
    (n : ℕ) :
    HomologicalComplex.homologyMap (actualChainMap R f) (n + 1) ≫
      singularMayerVietorisConnectingMap R Y s' t' hsO' htO' hcover' n =
    singularMayerVietorisConnectingMap R X s t hsO htO hcover n ≫
      HomologicalComplex.homologyMap
        (actualChainMap R (relativeSubspaceMap f (hs.inter_inter ht))) n := by
  have := quasiIso_smallChainMap X (twoSetFamily X s t) R
    (twoCover_open X s t hsO htO) (twoCover_covers X s t hcover)
  apply (cancel_epi
    (HomologicalComplex.homologyMap (smallChainMap X (twoSetFamily X s t) R) (n + 1))).mp
  simp only [← Category.assoc]
  rw [← twoCoverMap_homology_inclusion R f hs ht (n + 1), Category.assoc,
    small_inclusion_singularMayerVietorisConnectingMap,
    small_inclusion_singularMayerVietorisConnectingMap]
  exact (smallConnecting_naturality R f hs ht n).symm

end ConnectingNaturality

section ThreePoints

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The specified f restricted to the actual cover intersection, with its
literal ambient point as value. -/
def twoCoverIntersectionMap {U₀ V₀ : Set X} {U₁ V₁ : Set Y} (f : C(X,Y))
    (hU : MapsTo f U₀ U₁) (hV : MapsTo f V₀ V₁) :
    C((U₀ ∩ V₀ : Set X),(U₁ ∩ V₁ : Set Y)) :=
  ⟨fun z => ⟨f z.val,hU z.property.1,hV z.property.2⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

@[simp] theorem twoCoverIntersectionMap_val {U₀ V₀ : Set X} {U₁ V₁ : Set Y}
    (f : C(X,Y)) (hU : MapsTo f U₀ U₁) (hV : MapsTo f V₀ V₁)
    (z : (U₀ ∩ V₀ : Set X)) :
    (twoCoverIntersectionMap f hU hV z).val = f z.val := rfl

/-- The source pair's paths lift its actual H0 vertex difference through
the actual source connecting map. No source H1 generator is postulated. -/
private theorem difference_lifts_to_connecting
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (a b : (U ∩ V : Set X))
    (habU : JoinedIn U a.val b.val) (habV : JoinedIn V a.val b.val) :
    ∃ z : integralSingularHomology 1 X,
      singularMayerVietorisConnectingMap integralSingularCoefficients
        (TopCat.of X) U V hU hV hcover 0 z = vertexClass a - vertexClass b := by
  let u : C((U ∩ V : Set X),U) := ContinuousMap.inclusion inter_subset_left
  let v : C((U ∩ V : Set X),V) := ContinuousMap.inclusion inter_subset_right
  have hu : vertexClass (u a) = vertexClass (u b) :=
    integralZeroVertexClass_eq_of_joined habU.joined_subtype
  have hv : vertexClass (v a) = vertexClass (v b) :=
    integralZeroVertexClass_eq_of_joined habV.joined_subtype
  have hd : singularMayerVietorisDifferenceMap integralSingularCoefficients
      (TopCat.of X) U V 0 (vertexClass a - vertexClass b) = 0 := by
    change (integralSingularHomologyMap 0 u (vertexClass a - vertexClass b),
      -integralSingularHomologyMap 0 v (vertexClass a - vertexClass b)) = 0
    simp only [map_sub,vertexClass_map,hu,hv,sub_self,neg_zero]
    rfl
  exact (singularMayerVietoris_exact_difference integralSingularCoefficients
    (TopCat.of X) U V hU hV hcover 0 (vertexClass a - vertexClass b)).mp hd

/-- Four actual source paths and a cyclic IMAGE of H1(f) force two of the
three literal target points to be joined in the actual target intersection.
The target H1 as a whole need not be cyclic; neither cover member as a
whole is assumed connected. -/
theorem intersection_three_points_after_cyclic_image [LocallyPathConnectedSpace Y]
    (U₀ V₀ : Set X) (U₁ V₁ : Set Y)
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hcover₀ : ∀ x : X, x ∈ U₀ ∨ x ∈ V₀)
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hcover₁ : ∀ y : Y, y ∈ U₁ ∨ y ∈ V₁)
    (f : C(X,Y)) (hfU : MapsTo f U₀ U₁) (hfV : MapsTo f V₀ V₁)
    (h : ℤ →ₗ[ℤ] integralSingularHomology 1 Y)
    (himage : ∀ z : integralSingularHomology 1 X,
      ∃ n : ℤ, integralSingularHomologyMap 1 f z = h n)
    (a b c : (U₀ ∩ V₀ : Set X))
    (habU : JoinedIn U₀ a.val b.val) (hacU : JoinedIn U₀ a.val c.val)
    (habV : JoinedIn V₀ a.val b.val) (hacV : JoinedIn V₀ a.val c.val) :
    Joined (twoCoverIntersectionMap f hfU hfV a) (twoCoverIntersectionMap f hfU hfV b) ∨
      Joined (twoCoverIntersectionMap f hfU hfV a) (twoCoverIntersectionMap f hfU hfV c) ∨
        Joined (twoCoverIntersectionMap f hfU hfV b) (twoCoverIntersectionMap f hfU hfV c) := by
  classical
  letI := (hU₁.inter hV₁).isOpenEmbedding_subtypeVal.locallyPathConnectedSpace
  let fI := twoCoverIntersectionMap f hfU hfV
  let δ₀ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of X) U₀ V₀ hU₀ hV₀ hcover₀ 0
  let δ₁ := singularMayerVietorisConnectingMap integralSingularCoefficients
    (TopCat.of Y) U₁ V₁ hU₁ hV₁ hcover₁ 0
  let g := δ₁ (h 1)
  have lift (x y : (U₀ ∩ V₀ : Set X))
      (hxyU : JoinedIn U₀ x.val y.val) (hxyV : JoinedIn V₀ x.val y.val) :
      ∃ n : ℤ, n • g = vertexClass (fI x) - vertexClass (fI y) := by
    obtain ⟨z,hz⟩ := difference_lifts_to_connecting U₀ V₀ hU₀ hV₀ hcover₀ x y hxyU hxyV
    obtain ⟨n,hn⟩ := himage z
    have hnat := congrArg (fun m => m z)
      (singularMayerVietorisConnectingMap_naturality integralSingularCoefficients
        (TopCat.ofHom f) hfU hfV hU₀ hV₀ hcover₀ hU₁ hV₁ hcover₁ 0)
    change δ₁ (integralSingularHomologyMap 1 f z) =
      integralSingularHomologyMap 0 fI (δ₀ z) at hnat
    rw [hn,hz,map_sub,vertexClass_map,vertexClass_map] at hnat
    have hlinear : (δ₁.hom.comp h) n = n • (δ₁.hom.comp h) 1 := by
      simpa only [zsmul_eq_mul,Int.cast_id,mul_one] using
        map_zsmul (δ₁.hom.comp h) n (1 : ℤ)
    exact ⟨n,hlinear.symm.trans hnat⟩
  by_contra hn
  have hab : ¬ Joined (fI a) (fI b) := fun hj => hn (Or.inl hj)
  have hac : ¬ Joined (fI a) (fI c) := fun hj => hn (Or.inr (Or.inl hj))
  have hbc : ¬ Joined (fI b) (fI c) := fun hj => hn (Or.inr (Or.inr hj))
  obtain ⟨m,hm⟩ := lift a b habU habV
  obtain ⟨n,hn⟩ := lift a c hacU hacV
  have hcomm : n • (vertexClass (fI a) - vertexClass (fI b)) =
      m • (vertexClass (fI a) - vertexClass (fI c)) := by
    rw [← hm,← hn]
    exact smul_comm n m g
  have hab' : ¬ Joined (fI b) (fI a) := fun hj => hab hj.symm
  have hval := congrArg (componentCoordinate (fI b)) hcomm
  simp only [map_zsmul,map_sub,componentCoordinate_vertex,if_neg hab',if_neg hbc,
    if_pos (Joined.refl (fI b)),zero_sub,sub_self,zsmul_eq_mul,Int.cast_id,mul_neg,
    mul_one,mul_zero] at hval
  have hn0 : n = 0 := neg_eq_zero.mp hval
  rw [hn0,zero_smul] at hn
  exact hac (joined_of_vertexClass_eq (fI a) (fI c) (sub_eq_zero.mp hn.symm))

/-- Ambient-coordinate version of the same theorem for later small-domain
paths.  This adds no geometric premise or homology assertion. -/
theorem intersection_three_points_after_cyclic_image_joinedIn [LocallyPathConnectedSpace Y]
    (U₀ V₀ : Set X) (U₁ V₁ : Set Y)
    (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀) (hcover₀ : ∀ x : X, x ∈ U₀ ∨ x ∈ V₀)
    (hU₁ : IsOpen U₁) (hV₁ : IsOpen V₁) (hcover₁ : ∀ y : Y, y ∈ U₁ ∨ y ∈ V₁)
    (f : C(X,Y)) (hfU : MapsTo f U₀ U₁) (hfV : MapsTo f V₀ V₁)
    (h : ℤ →ₗ[ℤ] integralSingularHomology 1 Y)
    (himage : ∀ z : integralSingularHomology 1 X,
      ∃ n : ℤ, integralSingularHomologyMap 1 f z = h n)
    (a b c : (U₀ ∩ V₀ : Set X))
    (habU : JoinedIn U₀ a.val b.val) (hacU : JoinedIn U₀ a.val c.val)
    (habV : JoinedIn V₀ a.val b.val) (hacV : JoinedIn V₀ a.val c.val) :
    JoinedIn (U₁ ∩ V₁) (f a.val) (f b.val) ∨
      JoinedIn (U₁ ∩ V₁) (f a.val) (f c.val) ∨
        JoinedIn (U₁ ∩ V₁) (f b.val) (f c.val) := by
  let fI := twoCoverIntersectionMap f hfU hfV
  rcases intersection_three_points_after_cyclic_image U₀ V₀ U₁ V₁
    hU₀ hV₀ hcover₀ hU₁ hV₁ hcover₁ f hfU hfV h himage a b c habU hacU habV hacV with
    hab | hac | hbc
  · exact Or.inl ((joinedIn_iff_joined (fI a).property (fI b).property).mpr hab)
  · exact Or.inr (Or.inl ((joinedIn_iff_joined (fI a).property (fI c).property).mpr hac))
  · exact Or.inr (Or.inr ((joinedIn_iff_joined (fI b).property (fI c).property).mpr hbc))

end ThreePoints
end RauzyN4.R148LocalCyclicH1ComponentBound
