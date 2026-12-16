import RauzyN4.R148QZDisjointH0Kernel
import RauzyN4.R148QZMVSideKernel

/-! Actual side-coordinate gluing for the Mayer--Vietoris image.

All coordinate changes below are specified TopCat isomorphisms with explicit
squares for the actual continuous maps. The target-side H1-vanishing input
needed for the MV connecting map to be monic remains explicit. There is no
whole-intersection reduced-H0-zero assumption and no target connectedness
assumption.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set
open DifferentialGeometry.Homology

namespace RauzyN4.R148QZMVSideGluing

open R148QZReducedH0 R148QZOpenMayerVietoris R148QZMVSideKernel
open R148QZDisjointH0Kernel

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Absolute-H0 naturality of the same actual MV connecting map. -/
@[reassoc]
theorem qzH0ConnectingMap_naturality
    {X Y : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    (f : X ⟶ Y) (hs : MapsTo f s s') (ht : MapsTo f t t')
    (hsO : IsOpen s) (htO : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsO' : IsOpen s') (htO' : IsOpen t') (hcover' : ∀ y : Y, y ∈ s' ∨ y ∈ t') :
    homologyMap f 1 ≫ qzH0ConnectingMap Y s' t' hsO' htO' hcover' =
      qzH0ConnectingMap X s t hsO htO hcover ≫
        homologyMap (relativeSubspaceMap f (hs.inter_inter ht)) 0 := by
  simpa only [qzH0ConnectingMap, Category.assoc, reducedZeroMap_ι] using
    congrArg
      (fun a : actualPositiveH1 X ⟶ reducedZero (TopCat.of (s' ∩ t' : Set Y)) =>
        a ≫ kernel.ι (pointAugmentation (TopCat.of (s' ∩ t' : Set Y))))
      (qzOpenMayerVietorisConnectingMap_naturality f hs ht hsO htO hcover hsO' htO' hcover')

section Coordinates

variable {ι : Type} [Fintype ι]

/-- Transport the proven labeled-kernel argument through specified geometric
isomorphisms and specified actual continuous-map squares. -/
theorem h0_composite_zero_of_side_coordinates
    {I J O : TopCat.{0}} {A B Ω : ι → TopCat.{0}}
    (eA : TopCat.of (Σ i, A i) ≅ I) (eB : TopCat.of (Σ i, B i) ≅ J)
    (eΩ : TopCat.of (Σ i, Ω i) ≅ O)
    (b : I ⟶ J) (q : I ⟶ O) (a : ∀ i, A i ⟶ B i) (r : ∀ i, A i ⟶ Ω i)
    (hb : eA.hom ≫ b = sigmaMap a ≫ eB.hom)
    (hq : eA.hom ≫ q = sigmaMap r ≫ eΩ.hom)
    (ha : ∀ i, reducedZeroMap (a i) = 0)
    {G : ModuleCat.{0} ℤ} (g : G ⟶ homology I 0)
    (hg : g ≫ homologyMap q 0 = 0) : g ≫ homologyMap b 0 = 0 := by
  have hb' : b = eA.inv ≫ sigmaMap a ≫ eB.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun c => eA.inv ≫ c) hb
  have hq' : q = eA.inv ≫ sigmaMap r ≫ eΩ.hom := by
    simpa only [Category.assoc, Iso.inv_hom_id_assoc] using
      congrArg (fun c => eA.inv ≫ c) hq
  have heΩ : homologyMap eΩ.hom 0 ≫ homologyMap eΩ.inv 0 =
      𝟙 (homology (TopCat.of (Σ i, Ω i)) 0) := by
    rw [← homologyMap_comp, Iso.hom_inv_id, homologyMap_id]
  have hg' : (g ≫ homologyMap eA.inv 0) ≫ homologyMap (sigmaMap r) 0 = 0 := by
    calc
      (g ≫ homologyMap eA.inv 0) ≫ homologyMap (sigmaMap r) 0 =
          (g ≫ homologyMap q 0) ≫ homologyMap eΩ.inv 0 := by
        rw [hq']
        simp only [homologyMap_comp, Category.assoc, heΩ, Category.comp_id]
      _ = 0 := by rw [hg, zero_comp]
  have hz := comp_homologyMap_eq_zero_of_target_zero a r ha
    (g ≫ homologyMap eA.inv 0) hg'
  calc
    g ≫ homologyMap b 0 =
        ((g ≫ homologyMap eA.inv 0) ≫ homologyMap (sigmaMap a) 0) ≫
          homologyMap eB.hom 0 := by
      rw [hb']
      simp only [homologyMap_comp, Category.assoc]
    _ = 0 := by rw [hz, zero_comp]

/-- Genuine H1 bonding vanishing for an actual map of open two-covers.
The two labeled side maps are the only degree-zero vanishing premises.
The target-side H1 hypotheses are exactly those of the original MV theorem. -/
theorem qzH1Map_eq_zero_of_side_coordinates
    {X Y : TopCat.{0}} {s t : Set X} {s' t' : Set Y}
    (f : X ⟶ Y) (hs : MapsTo f s s') (ht : MapsTo f t t')
    (hsO : IsOpen s) (htO : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hsO' : IsOpen s') (htO' : IsOpen t') (hcover' : ∀ y : Y, y ∈ s' ∨ y ∈ t')
    {A B Ω : ι → TopCat.{0}}
    (eA : TopCat.of (Σ i, A i) ≅ TopCat.of (s ∩ t : Set X))
    (eB : TopCat.of (Σ i, B i) ≅ TopCat.of (s' ∩ t' : Set Y))
    (eΩ : TopCat.of (Σ i, Ω i) ≅ TopCat.of s)
    (a : ∀ i, A i ⟶ B i) (r : ∀ i, A i ⟶ Ω i)
    (hb : eA.hom ≫ relativeSubspaceMap f (hs.inter_inter ht) = sigmaMap a ≫ eB.hom)
    (hq : eA.hom ≫ IntegerHomology.setInclusion
        (show s ∩ t ⊆ s from inter_subset_left) = sigmaMap r ≫ eΩ.hom)
    (ha : ∀ i, reducedZeroMap (a i) = 0)
    (hsH1 : IsZero (homology (TopCat.of s') 1))
    (htH1 : IsZero (homology (TopCat.of t') 1)) : homologyMap f 1 = 0 := by
  letI : Mono (qzOpenMayerVietorisConnectingMap Y s' t' hsO' htO' hcover') :=
    qzOpenMayerVietorisConnectingMap_mono Y s' t' hsO' htO' hcover' hsH1 htH1
  letI : Mono (qzH0ConnectingMap Y s' t' hsO' htO' hcover') := by
    dsimp only [qzH0ConnectingMap]
    infer_instance
  apply (cancel_mono (qzH0ConnectingMap Y s' t' hsO' htO' hcover')).1
  rw [zero_comp, qzH0ConnectingMap_naturality f hs ht hsO htO hcover hsO' htO' hcover']
  exact h0_composite_zero_of_side_coordinates eA eB eΩ
    (relativeSubspaceMap f (hs.inter_inter ht))
    (IntegerHomology.setInclusion (show s ∩ t ⊆ s from inter_subset_left))
    a r hb hq ha (qzH0ConnectingMap X s t hsO htO hcover)
    (qzH0ConnectingMap_first_zero X s t hsO htO hcover)

end Coordinates
end RauzyN4.R148QZMVSideGluing
