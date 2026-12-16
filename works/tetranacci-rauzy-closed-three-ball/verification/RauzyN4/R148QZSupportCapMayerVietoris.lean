import RauzyN4.R148QZActualRelativeCapMayerVietoris
import RauzyN4.R148QZCohomologyWithSupportMayerVietoris

/-! The signed cap/connecting square with literal closed supports. -/
noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology
open RauzyN4.R148QZRelativeCohomology RauzyN4.R148QZRelativeMayerVietorisUnion
open RauzyN4.R148QZRelativeCapHomology RauzyN4.R148QZActualRelativeCapMayerVietoris
open RauzyN4.R148QZCohomologyWithSupportMayerVietoris
namespace RauzyN4.R148QZSupportCapMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X]

private theorem cap_mayerVietoris_set_transport
    (k m : ℕ) (U V A B C D : Set X) (hC : C = A ∩ B) (hD : D = A ∪ B)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (α : qzRelativeCohomology (TopCat.of X) C k)
    (γ : IntegerHomology.relativeHomology (TopCat.of X) C (k + m + 1))
    (ω : IntegerHomology.relativeHomology (TopCat.of ↥(U ∩ V))
      (subspaceIntersection D (U ∩ V)) ((k + 1) + m))
    (hω : IntegerHomology.relativeHomologyMap
      (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
      (subspaceIntersection_mapsTo D (U ∩ V)) ((k + 1) + m) ω =
        eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X) D i)
          (show k + m + 1 = (k + 1) + m by omega))
          (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
            (show C ⊆ D from by rw [hC, hD]; exact inter_subset_left.trans subset_union_left)
            (k + m + 1) γ)) :
    qzActualRelativeCohomologyCapToAbsolute (subspaceIntersection D (U ∩ V)) (k + 1) m
        (qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
          (subspaceIntersection_mapsTo D (U ∩ V)) (k + 1)
          (eqToHom (congrArg (fun S => qzRelativeCohomology (TopCat.of X) S (k + 1)) hD.symm)
            (qzRelativeMayerVietorisConnecting k A B hA hB
              (eqToHom (congrArg (fun S => qzRelativeCohomology (TopCat.of X) S k) hC) α)))) ω =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (qzActualRelativeCohomologyCapToAbsolute C k (m + 1) α γ) := by
  subst C
  subst D
  exact qzActualRelativeCohomologyCapToAbsolute_mayerVietoris
    k m U V A B hU hV hA hB hUV hUA hVB α γ ω hω

/-- The closed-support connecting map is the actual map supplied by the
support MV sequence, and both cap outputs are actual Q/Z homology. -/
theorem qzCohomologyWithSupportCapToAbsolute_mayerVietoris
    (k m : ℕ) (U V K L : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hK : IsClosed K) (hL : IsClosed L)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V) (hKU : K ⊆ U) (hLV : L ⊆ V)
    (α : qzRelativeCohomology (TopCat.of X) (K ∪ L)ᶜ k)
    (γ : IntegerHomology.relativeHomology (TopCat.of X) (K ∪ L)ᶜ (k + m + 1))
    (ω : IntegerHomology.relativeHomology (TopCat.of ↥(U ∩ V))
      (subspaceIntersection (K ∩ L)ᶜ (U ∩ V)) ((k + 1) + m))
    (hω : IntegerHomology.relativeHomologyMap
      (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
      (subspaceIntersection_mapsTo (K ∩ L)ᶜ (U ∩ V)) ((k + 1) + m) ω =
        eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X) (K ∩ L)ᶜ i)
          (show k + m + 1 = (k + 1) + m by omega))
          (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
            (show (K ∪ L)ᶜ ⊆ (K ∩ L)ᶜ from compl_subset_compl.mpr
              (inter_subset_left.trans subset_union_left)) (k + m + 1) γ)) :
    qzActualRelativeCohomologyCapToAbsolute (subspaceIntersection (K ∩ L)ᶜ (U ∩ V)) (k + 1) m
        (qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
          (subspaceIntersection_mapsTo (K ∩ L)ᶜ (U ∩ V)) (k + 1)
          (closedSupportConnecting k K L hK hL α)) ω =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (qzActualRelativeCohomologyCapToAbsolute (K ∪ L)ᶜ k (m + 1) α γ) := by
  have hUA : U ∪ Kᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ K
    · exact Or.inl (hKU hx)
    · exact Or.inr hx
  have hVB : V ∪ Lᶜ = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ L
    · exact Or.inl (hLV hx)
    · exact Or.inr hx
  exact cap_mayerVietoris_set_transport k m U V Kᶜ Lᶜ (K ∪ L)ᶜ (K ∩ L)ᶜ
    (compl_union K L) (compl_inter K L) hU hV hK.isOpen_compl hL.isOpen_compl
    hUV hUA hVB α γ ω hω

end RauzyN4.R148QZSupportCapMayerVietoris
