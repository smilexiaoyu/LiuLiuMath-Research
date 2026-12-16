import RauzyN4.R148QZRelativeCapMayerVietoris

/-! The signed MV square with all three original actual theory objects:
IntegerHomology orientation input, Q/Z relative cohomology and Q/Z singular
homology. The integer model change respects both pair maps and degree casts. -/
noncomputable section
open CategoryTheory Set
open DifferentialGeometry.Topology
open RauzyN4.R148QZRelativeCohomology RauzyN4.R148QZRelativeMayerVietorisUnion
open RauzyN4.R148QZRelativeCapHomology RauzyN4.R148QZRelativeCapMayerVietoris
namespace RauzyN4.R148QZActualRelativeCapMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem vendorIntegerRelativeHomologyIso_inv_map (n : ℕ) (f : ContinuousMap X Y)
    {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (c : IntegerHomology.relativeHomology (TopCat.of X) A n) :
    integralRelativeHomologyMap n f hf ((vendorIntegerRelativeHomologyIso A n).inv c) =
      (vendorIntegerRelativeHomologyIso B n).inv
        (IntegerHomology.relativeHomologyMap (TopCat.ofHom f) hf n c) :=
  congrArg (fun g : IntegerHomology.relativeHomology (TopCat.of X) A n ⟶
      integralRelativeHomology n B => g c)
    (vendorIntegerRelativeHomologyIso_inv_natural n f hf)

theorem vendorIntegerRelativeHomologyIso_inv_cast {n t : ℕ} (h : n = t) (A : Set X)
    (c : IntegerHomology.relativeHomology (TopCat.of X) A n) :
    (vendorIntegerRelativeHomologyIso A t).inv
        (eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X) A i) h) c) =
      eqToHom (congrArg (fun i => integralRelativeHomology i A) h)
        ((vendorIntegerRelativeHomologyIso A n).inv c) := by
  subst t
  rfl

/-- The actual signed cap/connecting square, with the original integer
orientation objects rather than their auxiliary vendor presentation. -/
theorem qzActualRelativeCohomologyCapToAbsolute_mayerVietoris
    (k m : ℕ) (U V A B : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hA : IsOpen A) (hB : IsOpen B)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hUA : U ∪ A = univ) (hVB : V ∪ B = univ)
    (α : qzRelativeCohomology (TopCat.of X) (A ∩ B) k)
    (γ : IntegerHomology.relativeHomology (TopCat.of X) (A ∩ B) (k + m + 1))
    (ω : IntegerHomology.relativeHomology (TopCat.of ↥(U ∩ V))
      (subspaceIntersection (A ∪ B) (U ∩ V)) ((k + 1) + m))
    (hω : IntegerHomology.relativeHomologyMap
      (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
      (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ((k + 1) + m) ω =
        eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X) (A ∪ B) i)
          (show k + m + 1 = (k + 1) + m by omega))
          (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
            (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left)
            (k + m + 1) γ)) :
    qzActualRelativeCohomologyCapToAbsolute (subspaceIntersection (A ∪ B) (U ∩ V)) (k + 1) m
        (qzRelativeCohomologyMap (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
          (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) (k + 1)
          (qzRelativeMayerVietorisConnecting k A B hA hB α)) ω =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (qzActualRelativeCohomologyCapToAbsolute (A ∩ B) k (m + 1) α γ) := by
  have hv : integralRelativeHomologyMap ((k + 1) + m)
      (singularSubspaceInclusion (U ∩ V)) (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V))
      ((vendorIntegerRelativeHomologyIso (subspaceIntersection (A ∪ B) (U ∩ V))
        ((k + 1) + m)).inv ω) =
      eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
        (show k + m + 1 = (k + 1) + m by omega))
        (integralRelativeHomologyMap (k + m + 1) (ContinuousMap.id X)
          (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left)
          ((vendorIntegerRelativeHomologyIso (A ∩ B) (k + m + 1)).inv γ)) := by
    calc
      _ = (vendorIntegerRelativeHomologyIso (A ∪ B) ((k + 1) + m)).inv
          (IntegerHomology.relativeHomologyMap
            (TopCat.ofHom (singularSubspaceInclusion (U ∩ V)))
            (subspaceIntersection_mapsTo (A ∪ B) (U ∩ V)) ((k + 1) + m) ω) :=
        vendorIntegerRelativeHomologyIso_inv_map _ _ _ _
      _ = (vendorIntegerRelativeHomologyIso (A ∪ B) ((k + 1) + m)).inv
          (eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X) (A ∪ B) i)
            (show k + m + 1 = (k + 1) + m by omega))
            (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
              (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left)
              (k + m + 1) γ)) := congrArg _ hω
      _ = eqToHom (congrArg (fun i => integralRelativeHomology i (A ∪ B))
          (show k + m + 1 = (k + 1) + m by omega))
          ((vendorIntegerRelativeHomologyIso (A ∪ B) (k + m + 1)).inv
            (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
              (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left)
              (k + m + 1) γ)) := vendorIntegerRelativeHomologyIso_inv_cast (by omega) _ _
      _ = _ := congrArg _ (vendorIntegerRelativeHomologyIso_inv_map (k + m + 1)
        (ContinuousMap.id X)
        (show A ∩ B ⊆ A ∪ B from inter_subset_left.trans subset_union_left) γ).symm
  exact qzRelativeCohomologyCapToAbsolute_mayerVietoris k m U V A B hU hV hA hB hUV hUA hVB α
    ((vendorIntegerRelativeHomologyIso (A ∩ B) (k + m + 1)).inv γ)
    ((vendorIntegerRelativeHomologyIso (subspaceIntersection (A ∪ B) (U ∩ V))
      ((k + 1) + m)).inv ω) hv

end RauzyN4.R148QZActualRelativeCapMayerVietoris
