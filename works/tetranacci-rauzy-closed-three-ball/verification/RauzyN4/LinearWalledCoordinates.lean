import RauzyN4.ClosedWalledCobordism
import RauzyN4.ActualSlabBallSupport

/-!
Transport the actual finite coordinate slab through one fixed linear
equivalence.  The two inclusion maps, all sphere fillings and the
eventual marked product refer to the same transported sets.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.LinearWalledCoordinates

open WalledSurfaceCobordism OriginalPLSurfaceCore

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance : DecidableEq E3 := Classical.decEq _
local instance : DecidableEq R3Coordinates := Classical.decEq _

def coordinates : R3Coordinates ≃L[ℝ] E3 :=
  (EuclideanSpace.equiv (Fin 3) ℝ).symm

theorem linear_pl
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {P : Set E} (hP : IsPolyhedron P) :
    IsPLHomeomorphOn e P (e '' P) := by
  have hpw := isPiecewiseAffineOn_of_affine e.toLinearMap.toAffineMap isOpen_univ
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hP
    (hpw.mono_of_isPolyhedron hP (subset_univ P)) e.injective.injOn.bijOn_image

private theorem image_symm_image
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) (S : Set E) : e.symm '' (e '' S) = S := by
  ext x
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    simpa only [e.symm_apply_apply] using hz
  · intro hx
    exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩

private theorem inclusion_injective_of_images
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) {A N : Set E} {A' N' : Set F}
    (hA : A' = e '' A) (hN : N' = e '' N)
    (hAN : A ⊆ N) (hA'N' : A' ⊆ N')
    (hi : ∀ x : A, Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hAN) x)) :
    ∀ x : A', Function.Injective
      (FundamentalGroup.map (ContinuousMap.inclusion hA'N') x) := by
  let eA : A ≃ₜ A' := (e.isEmbedding.homeomorphImage A).trans (Homeomorph.setCongr hA.symm)
  let eN : N ≃ₜ N' := (e.isEmbedding.homeomorphImage N).trans (Homeomorph.setCongr hN.symm)
  intro y
  obtain ⟨x, rfl⟩ := eA.surjective y
  let aMap : C(A, A') := ⟨eA, eA.continuous⟩
  let nMap : C(N, N') := ⟨eN, eN.continuous⟩
  let c : C(A, N) := ContinuousMap.inclusion hAN
  let c' : C(A', N') := ContinuousMap.inclusion hA'N'
  let a := FundamentalGroup.map aMap x
  let g := FundamentalGroup.map c x
  let t := FundamentalGroup.map nMap (c x)
  let f := FundamentalGroup.map c' (aMap x)
  have ha : Function.Bijective a :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eA.symm.toHomotopyEquiv aMap (fun z => eA.symm_apply_apply z) x
  have ht : Function.Bijective t :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eN.symm.toHomotopyEquiv nMap (fun z => eN.symm_apply_apply z) (c x)
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  intro u v huv
  obtain ⟨u', rfl⟩ := ha.2 u
  obtain ⟨v', rfl⟩ := ha.2 v
  apply congrArg a
  apply hi x
  apply ht.1
  exact (DFunLike.congr_fun triangle u').symm.trans
    (huv.trans (DFunLike.congr_fun triangle v'))

private theorem inclusion_bijective_of_images
    {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    (e : E ≃ₜ F) {A N : Set E} {A' N' : Set F}
    (hA : A' = e '' A) (hN : N' = e '' N)
    (hAN : A ⊆ N) (hA'N' : A' ⊆ N')
    (hi : ∀ x : A, Function.Bijective
      (FundamentalGroup.map (ContinuousMap.inclusion hAN) x)) :
    ∀ x : A', Function.Bijective
      (FundamentalGroup.map (ContinuousMap.inclusion hA'N') x) := by
  let eA : A ≃ₜ A' := (e.isEmbedding.homeomorphImage A).trans (Homeomorph.setCongr hA.symm)
  let eN : N ≃ₜ N' := (e.isEmbedding.homeomorphImage N).trans (Homeomorph.setCongr hN.symm)
  intro y
  refine ⟨inclusion_injective_of_images e hA hN hAN hA'N' (fun x => (hi x).1) y, ?_⟩
  obtain ⟨x, rfl⟩ := eA.surjective y
  let aMap : C(A, A') := ⟨eA, eA.continuous⟩
  let nMap : C(N, N') := ⟨eN, eN.continuous⟩
  let c : C(A, N) := ContinuousMap.inclusion hAN
  let c' : C(A', N') := ContinuousMap.inclusion hA'N'
  let a := FundamentalGroup.map aMap x
  let g := FundamentalGroup.map c x
  let t := FundamentalGroup.map nMap (c x)
  let f := FundamentalGroup.map c' (aMap x)
  have ht : Function.Bijective t :=
    bijective_fundamentalGroup_map_of_homotopyEquiv_leftInverse
      eN.symm.toHomotopyEquiv nMap (fun z => eN.symm_apply_apply z) (c x)
  have triangle : f.comp a = t.comp g := by
    apply MonoidHom.ext
    intro u
    induction u using Path.Homotopic.Quotient.ind with
    | mk z => rfl
  intro v
  obtain ⟨v', hv'⟩ := ht.2 v
  obtain ⟨u, hu⟩ := (hi x).2 v'
  exact ⟨a u, (DFunLike.congr_fun triangle u).trans ((congrArg t hu).trans hv')⟩

theorem fillings_linear_image
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (e : E ≃L[ℝ] F) {K : Set E}
    (hfill : ∀ S : Set E, IsPLSphere 2 S → S ⊆ interior K →
      ∃ B : Set E, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior K) :
    ∀ S : Set F, IsPLSphere 2 S → S ⊆ interior (e '' K) →
      ∃ B : Set F, IsPLBall 3 B ∧ frontier B = S ∧ B ⊆ interior (e '' K) := by
  intro S hS hSK
  have hS0 : IsPLSphere 2 (e.symm '' S) :=
    hS.of_isPLHomeomorphOn (linear_pl e.symm hS.isPolyhedron)
  have hS0K : e.symm '' S ⊆ interior K := by
    rintro x ⟨y, hy, rfl⟩
    have hy' : y ∈ e '' interior K := by
      have hInt : e '' interior K = interior (e '' K) :=
        e.toHomeomorph.image_interior K
      rw [hInt]
      exact hSK hy
    obtain ⟨z, hz, rfl⟩ := hy'
    simpa only [e.symm_apply_apply] using hz
  obtain ⟨B, hB, hfront, hBK⟩ := hfill _ hS0 hS0K
  refine ⟨e '' B, hB.of_isPLHomeomorphOn (linear_pl e hB.isPolyhedron), ?_, ?_⟩
  · have hFront : e '' frontier B = frontier (e '' B) :=
      e.toHomeomorph.image_frontier B
    rw [← hFront, hfront]
    exact image_symm_image e.toHomeomorph.symm S
  · exact (image_mono hBK).trans (e.toHomeomorph.image_interior K).subset

structure Realization (K A B : Geometry.SimplicialComplex ℝ R3Coordinates) where
  data : WalledSurfaceCobordism.Data
  carrier_image : data.carrier.space = coordinates '' K.space
  early_image : data.early.space = coordinates '' A.space
  late_image : data.late.space = coordinates '' B.space

/-- Produce actual finite Euclidean complexes and the complete initial
walled record from the same original coordinate carrier and faces. -/
theorem exists_realization
    (K A B : Geometry.SimplicialComplex ℝ R3Coordinates)
    [Finite K.faces] [Finite A.faces] [Finite B.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (hA : IsCombinatorialManifold 2 A) (hB : IsCombinatorialManifold 2 B)
    (hKc : IsConnected K.space) (hAc : IsConnected A.space) (hBc : IsConnected B.space)
    (hdis : Disjoint A.space B.space)
    (hcover : A.space ∪ B.space = (boundaryComplex 3 K).space)
    (hAK : A.space ⊆ K.space) (hBK : B.space ⊆ K.space)
    (hAi : ∀ x : A.space,
      Function.Bijective (FundamentalGroup.map (ContinuousMap.inclusion hAK) x))
    (hBi : ∀ x : B.space,
      Function.Injective (FundamentalGroup.map (ContinuousMap.inclusion hBK) x))
    (hfill : ∀ S : Set R3Coordinates, IsPLSphere 2 S → S ⊆ interior K.space →
      ∃ Q : Set R3Coordinates, IsPLBall 3 Q ∧ frontier Q = S ∧ Q ⊆ interior K.space)
    (hns : ¬ IsPLSphere 2 B.space) : Nonempty (Realization K A B) := by
  let e := coordinates
  have hKe := linear_pl e (isPolyhedron_space K)
  have hAe := linear_pl e (isPolyhedron_space A)
  have hBe := linear_pl e (isPolyhedron_space B)
  obtain ⟨K', hK'fin, hK'sp⟩ :=
    (hKe.isPiecewiseAffineOn.isPolyhedron_image (isPolyhedron_space K)).exists_simplicialComplex
  obtain ⟨A', hA'fin, hA'sp⟩ :=
    (hAe.isPiecewiseAffineOn.isPolyhedron_image (isPolyhedron_space A)).exists_simplicialComplex
  obtain ⟨B', hB'fin, hB'sp⟩ :=
    (hBe.isPiecewiseAffineOn.isPolyhedron_image (isPolyhedron_space B)).exists_simplicialComplex
  letI : Finite K'.faces := hK'fin.to_subtype
  letI : Finite A'.faces := hA'fin.to_subtype
  letI : Finite B'.faces := hB'fin.to_subtype
  have heK : IsPLHomeomorphOn e K.space K'.space := by rwa [hK'sp]
  have heA : IsPLHomeomorphOn e A.space A'.space := by rwa [hA'sp]
  have heB : IsPLHomeomorphOn e B.space B'.space := by rwa [hB'sp]
  have hK' : IsCombinatorialManifoldWithBoundary 3 K' := hK.of_isPLHomeomorphOn heK
  have hA' : IsCombinatorialManifold 2 A' := hA.of_isPLHomeomorphOn heA
  have hB' : IsCombinatorialManifold 2 B' := hB.of_isPLHomeomorphOn heB
  have hA'K' : A'.space ⊆ K'.space := by rw [hA'sp, hK'sp]; exact image_mono hAK
  have hB'K' : B'.space ⊆ K'.space := by rw [hB'sp, hK'sp]; exact image_mono hBK
  have hcover' : A'.space ∪ B'.space = (boundaryComplex 3 K').space := by
    rw [boundaryComplex_space_of_isPLHomeomorphOn K K' hK heK, hA'sp, hB'sp,
      ← image_union, hcover]
  have hdis' : Disjoint A'.space B'.space := by
    rw [hA'sp, hB'sp]
    exact (Set.disjoint_image_iff e.injective).mpr hdis
  have hK'c : IsConnected K'.space := by rw [hK'sp]; exact hKc.image e e.continuous.continuousOn
  have hA'c : IsConnected A'.space := by rw [hA'sp]; exact hAc.image e e.continuous.continuousOn
  have hB'c : IsConnected B'.space := by rw [hB'sp]; exact hBc.image e e.continuous.continuousOn
  have hA'i := inclusion_bijective_of_images e.toHomeomorph hA'sp hK'sp hAK hA'K' hAi
  have hB'i := inclusion_injective_of_images e.toHomeomorph hB'sp hK'sp hBK hB'K' hBi
  have hfill' : ∀ S : Set E3, IsPLSphere 2 S → S ⊆ interior K'.space →
      ∃ Q : Set E3, IsPLBall 3 Q ∧ frontier Q = S ∧ Q ⊆ interior K'.space := by
    rw [hK'sp]
    exact fillings_linear_image e hfill
  have hns' : ¬ IsPLSphere 2 B'.space := fun h => hns (h.of_isPLHomeomorphOn heB.symm)
  exact ⟨{
    data := ClosedWalledCobordism.of_closed_faces K' A' B' hK' hA' hB'
      hK'c hA'c hB'c hdis' hcover' hA'K' hB'K' hA'i hB'i hfill' hns'
    carrier_image := hK'sp
    early_image := hA'sp
    late_image := hB'sp }⟩

namespace Realization

variable {K A B : Geometry.SimplicialComplex ℝ R3Coordinates}
  [Finite K.faces] [Finite A.faces] [Finite B.faces]

/-- Pull the actual solved Euclidean product back through the same
fixed linear coordinates.  The lower identity and upper face remain
the original coordinate sets. -/
theorem coordinate_product (R : Realization K A B) (h : R.data.HasMarkedProduct) :
    ∃ F : R3Coordinates × ℝ → R3Coordinates,
      IsPLHomeomorphOn F (A.space ×ˢ Icc (0 : ℝ) 1) K.space ∧
      (∀ x ∈ A.space, F (x, 0) = x) ∧
      F '' (A.space ×ˢ {(1 : ℝ)}) = B.space := by
  obtain ⟨F, hF, hF0, hF1, _⟩ := h
  let e := coordinates
  let p : (R3Coordinates × ℝ) ≃L[ℝ] (E3 × ℝ) :=
    e.prodCongr (ContinuousLinearEquiv.refl ℝ ℝ)
  have hpimage (J : Set ℝ) : p '' (A.space ×ˢ J) = R.data.early.space ×ˢ J := by
    rw [R.early_image]
    ext z
    constructor
    · rintro ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, ht⟩
    · rintro ⟨⟨x, hx, hxy⟩, ht⟩
      exact ⟨(x, z.2), ⟨hx, ht⟩, Prod.ext hxy rfl⟩
  have hp : IsPLHomeomorphOn p (A.space ×ˢ Icc (0 : ℝ) 1)
      (R.data.early.space ×ˢ Icc (0 : ℝ) 1) := by
    have hp := linear_pl p ((isPolyhedron_space A).prod
      (show IsPolyhedron (Icc (0 : ℝ) 1) from isHPolytope_Icc.isPolyhedron))
    rwa [hpimage] at hp
  letI : Finite R.data.carrier.faces := R.data.finite_carrier.to_subtype
  have heK : IsPLHomeomorphOn e.symm R.data.carrier.space K.space := by
    have he := linear_pl e.symm (isPolyhedron_space R.data.carrier)
    have hImage : e.symm '' R.data.carrier.space = K.space := by
      rw [R.carrier_image]
      exact image_symm_image e.toHomeomorph K.space
    rw [hImage] at he
    exact he
  let G : R3Coordinates × ℝ → R3Coordinates := e.symm ∘ F ∘ p
  refine ⟨G, (hp.trans hF).trans heK, ?_, ?_⟩
  · intro x hx
    change e.symm (F (e x, 0)) = x
    rw [hF0 (e x) (R.early_image.symm.subset ⟨x, hx, rfl⟩), e.symm_apply_apply]
  · change (e.symm ∘ F ∘ p) '' (A.space ×ˢ {(1 : ℝ)}) = B.space
    rw [image_comp, image_comp, hpimage, hF1, R.late_image]
    exact image_symm_image e.toHomeomorph B.space

end Realization
end RauzyN4.LinearWalledCoordinates
