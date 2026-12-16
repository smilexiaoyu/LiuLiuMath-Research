import RauzyN4.R148QZSupportCapMayerVietoris
import RauzyN4.R148QZCompactSupportMayerVietoris
import RauzyN4.R148QZCompactSupportCap

/-! The signed cap/Mayer–Vietoris square on the actual Q/Z compact-support
colimits. Both connecting maps and both caps are the already constructed
maps. Integral classes occur only as the cap's orientation input. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCompactSupportCapMayerVietoris
open R148QZRelativeCohomology R148QZRelativeCapHomology
open R148QZCompactSupport R148QZCompactSupportOpen R148QZCompactSupportOpenNaturality
open R148QZCompactSupportDirected R148QZCompactSupportRelativeSupport
open R148QZCohomologyWithSupportMayerVietoris R148QZCompactSupportMayerVietoris
open R148QZCompactSupportCap R148QZSupportCapMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [T2Space X]

/-- Re-express the actual compact-support cap on an ambient support
representative. The restriction is the literal pair-map pullback. -/
theorem compactSupportCap_toCompactOn
    (k m : ℕ) (W : Set X)
    (c : CompatibleIntegerFamily (TopCat.of W) (k + m))
    (K : Compacts X) (hKW : (K : Set X) ⊆ W)
    (α : qzRelativeCohomology (TopCat.of X) (K : Set X)ᶜ k) :
    compactSupportCap (TopCat.of W) k m c (toCompactOn k W K hKW α) =
      qzActualRelativeCohomologyCapToAbsolute (supportIn W K hKW : Set W)ᶜ k m
        (qzRelativeCohomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
          (show MapsTo (IntegerHomology.inclusion (TopCat.of X) W)
            (supportIn W K hKW : Set W)ᶜ (K : Set X)ᶜ from fun _ hx => hx) k α)
        (c.classAt (supportIn W K hKW)) :=
  compactSupportCap_ofSupport (TopCat.of W) k m c (supportIn W K hKW) _

/-- Naturality of an actual integer family at a separately named ambient
support, retaining the explicit degree cast needed by the signed square. -/
theorem compatibleIntegerFamily_on
    (k m : ℕ) (W : Set X)
    (cX : CompatibleIntegerFamily (TopCat.of X) (k + m + 1))
    (cW : CompatibleIntegerFamily (TopCat.of W) ((k + 1) + m))
    (hc : ∀ L : Compacts W,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
          (supportInclusion_mapsTo (TopCat.of X) W L) ((k + 1) + m) (cW.classAt L) =
        eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X)
          (supportInAmbient (TopCat.of X) W L : Set X)ᶜ n)
          (show k + m + 1 = (k + 1) + m by omega))
          (cX.classAt (supportInAmbient (TopCat.of X) W L)))
    (K : Compacts X) (hKW : (K : Set X) ⊆ W) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
        (show MapsTo (IntegerHomology.inclusion (TopCat.of X) W)
          (supportIn W K hKW : Set W)ᶜ (K : Set X)ᶜ from fun _ hx => hx)
        ((k + 1) + m) (cW.classAt (supportIn W K hKW)) =
      eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X) (K : Set X)ᶜ n)
        (show k + m + 1 = (k + 1) + m by omega)) (cX.classAt K) := by
  let L := supportIn W K hKW
  have aux (J : Compacts X) (hJ : supportInAmbient (TopCat.of X) W L = J)
      (hmap : MapsTo (IntegerHomology.inclusion (TopCat.of X) W)
        (L : Set W)ᶜ (J : Set X)ᶜ) :
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
          hmap ((k + 1) + m) (cW.classAt L) =
        eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X) (J : Set X)ᶜ n)
          (show k + m + 1 = (k + 1) + m by omega)) (cX.classAt J) := by
    subst J
    exact hc L
  exact aux K (supportInSubspace_ambient (TopCat.of X) W K hKW) _

/-- The family restriction to an intersection is the compatibility
required by the closed-support cap/connecting theorem. -/
theorem compatibleIntegerFamily_inter
    (k m : ℕ) (W : Set X)
    (cX : CompatibleIntegerFamily (TopCat.of X) (k + m + 1))
    (cW : CompatibleIntegerFamily (TopCat.of W) ((k + 1) + m))
    (hc : ∀ L : Compacts W,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
          (supportInclusion_mapsTo (TopCat.of X) W L) ((k + 1) + m) (cW.classAt L) =
        eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X)
          (supportInAmbient (TopCat.of X) W L : Set X)ᶜ n)
          (show k + m + 1 = (k + 1) + m by omega))
          (cX.classAt (supportInAmbient (TopCat.of X) W L)))
    (A B : Compacts X) (hABW : ((A ⊓ B : Compacts X) : Set X) ⊆ W) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) W)
        (show MapsTo (IntegerHomology.inclusion (TopCat.of X) W)
          (supportIn W (A ⊓ B) hABW : Set W)ᶜ ((A ⊓ B : Compacts X) : Set X)ᶜ
          from fun _ hx => hx)
        ((k + 1) + m) (cW.classAt (supportIn W (A ⊓ B) hABW)) =
      eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X)
        ((A ⊓ B : Compacts X) : Set X)ᶜ n)
        (show k + m + 1 = (k + 1) + m by omega))
        (IntegerHomology.relativeHomologyMap (𝟙 (TopCat.of X))
          (show ((A ⊔ B : Compacts X) : Set X)ᶜ ⊆ ((A ⊓ B : Compacts X) : Set X)ᶜ from
            compl_subset_compl.mpr (inf_le_left.trans le_sup_left)) (k + m + 1)
          (cX.classAt (A ⊔ B))) := by
  rw [cX.restriction (A ⊓ B) (A ⊔ B) (inf_le_left.trans le_sup_left)]
  exact compatibleIntegerFamily_on k m W cX cW hc (A ⊓ B) hABW

private theorem exists_pair_representative (k : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (α : CompactCohomology (TopCat.of ↥(U ∪ V)) k) :
    ∃ (A B : Compacts X) (hA : (A : Set X) ⊆ U) (hB : (B : Set X) ⊆ V)
      (β : qzRelativeCohomology (TopCat.of X) ((A ⊔ B : Compacts X) : Set X)ᶜ k),
      toCompactOn k (U ∪ V) (A ⊔ B) (union_subset_union hA hB) β = α := by
  obtain ⟨K, hK, β, hβ⟩ := toCompactOn_exists_representative k (U ∪ V) (hU.union hV) α
  obtain ⟨A, B, hA, hB, hKAB⟩ := exists_compact_support_pair U V hU hV K hK
  exact ⟨A, B, hA, hB, relativeSupportMap k K (A ⊔ B) hKAB β,
    (toCompactOn_mono k (U ∪ V) K (A ⊔ B) hKAB hK (union_subset_union hA hB) β).trans hβ⟩

/-- The signed square on the original Q/Z compact-support cohomology and
Q/Z singular homology. Family coherence is just the displayed naturality
of integer orientation input; cap compatibility is proved here. -/
theorem compactSupportCap_mayerVietoris
    (k m : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hUV : ∀ x : X, x ∈ U ∨ x ∈ V)
    (cX : CompatibleIntegerFamily (TopCat.of X) (k + m + 1))
    (cW : CompatibleIntegerFamily (TopCat.of ↥(U ∩ V)) ((k + 1) + m))
    (hc : ∀ L : Compacts ↥(U ∩ V),
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) (U ∩ V))
          (supportInclusion_mapsTo (TopCat.of X) (U ∩ V) L) ((k + 1) + m) (cW.classAt L) =
        eqToHom (congrArg (fun n => IntegerHomology.relativeHomology (TopCat.of X)
          (supportInAmbient (TopCat.of X) (U ∩ V) L : Set X)ᶜ n)
          (show k + m + 1 = (k + 1) + m by omega))
          (cX.classAt (supportInAmbient (TopCat.of X) (U ∩ V) L)))
    (α : CompactCohomology (TopCat.of ↥(U ∪ V)) k) :
    compactSupportCap (TopCat.of ↥(U ∩ V)) (k + 1) m cW
        (compactSupportConnecting k U V hU hV α) =
      (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hUV m
          (compactSupportCap (TopCat.of X) k (m + 1) cX
            (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k α)) := by
  obtain ⟨A, B, hA, hB, β, rfl⟩ := exists_pair_representative k U V hU hV α
  rw [compactSupportConnecting_representative k U V hU hV A B hA hB,
    toCompactOn_extension k (U ∪ V) (hU.union hV) (A ⊔ B) (union_subset_union hA hB),
    compactSupportCap_ofSupport]
  apply (compactSupportCap_toCompactOn (k + 1) m (U ∩ V) cW (A ⊓ B)
    (fun _ hx => ⟨hA hx.1, hB hx.2⟩) _).trans
  exact qzCohomologyWithSupportCapToAbsolute_mayerVietoris k m U V
    (A : Set X) (B : Set X) hU hV A.isCompact.isClosed B.isCompact.isClosed hUV hA hB
    β (cX.classAt (A ⊔ B))
    (cW.classAt (supportIn (U ∩ V) (A ⊓ B) (fun _ hx => ⟨hA hx.1, hB hx.2⟩)))
    (compatibleIntegerFamily_inter k m (U ∩ V) cX cW hc A B
      (fun _ hx => ⟨hA hx.1, hB hx.2⟩))

end RauzyN4.R148QZCompactSupportCapMayerVietoris
