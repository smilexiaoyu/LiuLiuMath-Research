import RauzyN4.R148QZCompactSupportCapMayerVietoris
import RauzyN4.R148QZSphereCapNaturality
import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import Mathlib.Algebra.FiveLemma

/-! The actual Q/Z MV diagrams needed for binary cap gluing. The top row
is the actual compact-support colimit sequence and the bottom row is the
actual Q/Z singular sequence. Additive maps avoid imposing an End(Q/Z)
module structure on singular Q/Z homology. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
namespace RauzyN4.R148QZCapGluing
open R148QZCompactSupport R148QZCompactSupportOpen R148QZCompactSupportOpenNaturality
open R148QZCompactSupportRelativeSupport R148QZCompactSupportMayerVietoris
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [T2Space X]

abbrev Hc (n : ℕ) (Y : Type) [TopologicalSpace Y] := CompactCohomology (TopCat.of Y) n
abbrev H (n : ℕ) (Y : Type) [TopologicalSpace Y] := R148QZReducedH0.homology (TopCat.of Y) n

def compactDifference (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Hc n ↥(U ∩ V) →+ Hc n U × Hc n V :=
  (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left n).toAddMonoidHom.prod
    (-(extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right n).toAddMonoidHom)

def compactSum (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Hc n U × Hc n V →+ Hc n ↥(U ∪ V) :=
  (extensionBetween (TopCat.of X) hU (hU.union hV) subset_union_left n).toAddMonoidHom.coprod
    (extensionBetween (TopCat.of X) hV (hU.union hV) subset_union_right n).toAddMonoidHom

theorem compact_exact_sum (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (compactDifference n U V hU hV) (compactSum n U V hU hV) := by
  rintro ⟨a, b⟩
  change (_ = 0) ↔ ∃ c, (_, -_) = (a, b)
  simpa only [compactSum, AddMonoidHom.coprod_apply, LinearMap.toAddMonoidHom_coe,
    Prod.mk.injEq] using compactSupport_exact_middle n U V hU hV a b

theorem compact_exact_connecting (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (compactSum n U V hU hV) (compactSupportConnecting n U V hU hV) := by
  intro x
  change (_ = 0) ↔ ∃ p, compactSum n U V hU hV p = x
  simpa only [compactSum, AddMonoidHom.coprod_apply, LinearMap.toAddMonoidHom_coe,
    Prod.exists] using compactSupport_exact_union n U V hU hV x

theorem compact_exact_difference (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V) :
    Function.Exact (compactSupportConnecting n U V hU hV)
      (compactDifference (n + 1) U V hU hV) := by
  intro x
  change ((_, -_) = (0, 0)) ↔ ∃ y, compactSupportConnecting n U V hU hV y = x
  simpa only [LinearMap.toAddMonoidHom_coe, Prod.mk.injEq, neg_eq_zero] using
    compactSupport_exact_inter n U V hU hV x

/-- Only surjectivity is needed to remove the union-subspace term from
the middle of the diagram, and it follows directly from support representatives. -/
theorem union_extension_surjective (n : ℕ) (U V : Set X)
    (hU : IsOpen U) (hV : IsOpen V) (hcover : ∀ x : X, x ∈ U ∨ x ∈ V) :
    Function.Surjective (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) n) := by
  intro a
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of X) n a
  exact ⟨toCompactOn n (U ∪ V) K (fun x _ => hcover x) a,
    toCompactOn_extension n (U ∪ V) (hU.union hV) K (fun x _ => hcover x) a⟩

private theorem difference_square
    (k m : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (DU : Hc k U →+ H m U) (DV : Hc k V →+ H m V)
    (DW : Hc k ↥(U ∩ V) →+ H m ↥(U ∩ V))
    (hWU : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_left) m
      (DW a) = DU (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left k a))
    (hWV : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_right) m
      (DW a) = DV (extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right k a)) :
    (DifferentialGeometry.Homology.singularMayerVietorisDifferenceMap R148QZReducedH0.coefficients
      (TopCat.of X) U V m).toAddMonoidHom.comp DW =
        (DU.prodMap DV).comp (compactDifference k U V hU hV) := by
  ext a
  · exact hWU a
  · change -R148QZReducedH0.homologyMap
      (IntegerHomology.setInclusion (inter_subset_right : U ∩ V ⊆ V)) m (DW a) = DV (-_)
    rw [hWV, map_neg]
    rfl

private theorem sum_square
    (k m : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (DX : Hc k X →+ H m X) (DU : Hc k U →+ H m U) (DV : Hc k V →+ H m V)
    (hUX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) U) m
      (DU a) = DX (extensionByZero (TopCat.of X) U hU k a))
    (hVX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) V) m
      (DV a) = DX (extensionByZero (TopCat.of X) V hV k a)) :
    (DifferentialGeometry.Homology.singularMayerVietorisSumMap R148QZReducedH0.coefficients
      (TopCat.of X) U V m).toAddMonoidHom.comp (DU.prodMap DV) =
        (DX.comp (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k).toAddMonoidHom).comp
          (compactSum k U V hU hV) := by
  apply AddMonoidHom.ext
  rintro ⟨a, b⟩
  change R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) U) m (DU a) +
    R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) V) m (DV b) = _
  rw [hUX, hVX]
  change DX _ + DX _ = DX (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k (_ + _))
  rw [map_add, map_add]
  congr 1
  · exact congrArg DX (LinearMap.congr_fun (extensionByZero_nested (TopCat.of X)
      hU (hU.union hV) subset_union_left k) a).symm
  · exact congrArg DX (LinearMap.congr_fun (extensionByZero_nested (TopCat.of X)
      hV (hU.union hV) subset_union_right k) b).symm

/-- Five-lemma step for the actual Q/Z MV rows. The cap-specific square
hypotheses are discharged by the actual cap theorems in the next layer. -/
theorem bijective_succ_of_two_open_diagram
    (k r : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (DX : Hc k X →+ H (r + 1) X)
    (DU : Hc k U →+ H (r + 1) U) (DV : Hc k V →+ H (r + 1) V)
    (DW : Hc k ↥(U ∩ V) →+ H (r + 1) ↥(U ∩ V))
    (EU : Hc (k + 1) U →+ H r U) (EV : Hc (k + 1) V →+ H r V)
    (EW : Hc (k + 1) ↥(U ∩ V) →+ H r ↥(U ∩ V))
    (hWU : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_left) (r + 1)
      (DW a) = DU (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left k a))
    (hWV : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_right) (r + 1)
      (DW a) = DV (extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right k a))
    (hEWU : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_left) r
      (EW a) = EU (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left (k + 1) a))
    (hEWV : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_right) r
      (EW a) = EV (extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right (k + 1) a))
    (hUX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) U) (r + 1)
      (DU a) = DX (extensionByZero (TopCat.of X) U hU k a))
    (hVX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) V) (r + 1)
      (DV a) = DX (extensionByZero (TopCat.of X) V hV k a))
    (hconn : ∀ a : Hc k ↥(U ∪ V),
      EW (compactSupportConnecting k U V hU hV a) = (-1 : ℤ) ^ (k + 1) •
        DifferentialGeometry.Homology.singularMayerVietorisConnectingMap R148QZReducedH0.coefficients
          (TopCat.of X) U V hU hV hcover r
          (DX (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k a)))
    (hDW : Function.Surjective DW) (hDU : Function.Bijective DU) (hDV : Function.Bijective DV)
    (hEW : Function.Bijective EW) (hEU : Function.Injective EU) (hEV : Function.Injective EV) :
    Function.Bijective DX := by
  let f₁ := compactDifference k U V hU hV
  let f₂ := compactSum k U V hU hV
  let f₃ := (compactSupportConnecting k U V hU hV).toAddMonoidHom
  let f₄ := compactDifference (k + 1) U V hU hV
  let g₁ := (DifferentialGeometry.Homology.singularMayerVietorisDifferenceMap
    R148QZReducedH0.coefficients (TopCat.of X) U V (r + 1)).toAddMonoidHom
  let g₂ := (DifferentialGeometry.Homology.singularMayerVietorisSumMap
    R148QZReducedH0.coefficients (TopCat.of X) U V (r + 1)).toAddMonoidHom
  let g₃ := (DifferentialGeometry.Homology.singularMayerVietorisConnectingMap
    R148QZReducedH0.coefficients (TopCat.of X) U V hU hV hcover r).hom.toAddMonoidHom
  let g₄ := (DifferentialGeometry.Homology.singularMayerVietorisDifferenceMap
    R148QZReducedH0.coefficients (TopCat.of X) U V r).toAddMonoidHom
  let P := (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k).toAddMonoidHom
  let sign := (-1 : ℤ) ^ (k + 1)
  have hsign : sign * sign = 1 := by simp [sign, ← mul_pow]
  have hsign_smul {M : Type} [AddCommGroup M] (x : M) : sign • (sign • x) = x := by
    rw [← mul_zsmul, hsign, one_zsmul]
  have hc₁ : g₁.comp DW = (DU.prodMap DV).comp f₁ :=
    difference_square k (r + 1) U V hU hV DU DV DW hWU hWV
  have hc₂ : g₂.comp (DU.prodMap DV) = (DX.comp P).comp f₂ :=
    sum_square k (r + 1) U V hU hV DX DU DV hUX hVX
  have hc₃ : g₃.comp (DX.comp P) = (sign • EW).comp f₃ := by
    ext a
    change g₃ (DX (P a)) = sign • EW (f₃ a)
    have he : EW (f₃ a) = sign • g₃ (DX (P a)) := hconn a
    exact (hsign_smul (g₃ (DX (P a)))).symm.trans
      (congrArg (fun z : H r ↥(U ∩ V) => sign • z) he.symm)
  have hc₄ : g₄.comp (sign • EW) = (sign • (EU.prodMap EV)).comp f₄ := by
    ext a
    · change R148QZReducedH0.homologyMap
        (IntegerHomology.setInclusion (inter_subset_left : U ∩ V ⊆ U)) r (sign • EW a) =
          sign • EU _
      exact ((R148QZReducedH0.homologyMap
        (IntegerHomology.setInclusion (inter_subset_left : U ∩ V ⊆ U)) r).hom.toAddMonoidHom.map_zsmul
          sign (EW a)).trans (congrArg (fun z => sign • z) (hEWU a))
    · change -R148QZReducedH0.homologyMap
        (IntegerHomology.setInclusion (inter_subset_right : U ∩ V ⊆ V)) r (sign • EW a) =
          sign • EV (-_)
      have hm := (R148QZReducedH0.homologyMap
        (IntegerHomology.setInclusion (inter_subset_right : U ∩ V ⊆ V)) r).hom.toAddMonoidHom.map_zsmul
          sign (EW a)
      refine (congrArg Neg.neg hm).trans ((congrArg (fun z => -(sign • z)) (hEWV a)).trans ?_)
      exact (zsmul_neg _ sign).symm.trans (congrArg (fun z => sign • z) (map_neg EV _).symm)
  have hsEW : Function.Bijective (sign • EW) := by
    constructor
    · intro a b hab
      apply hEW.injective
      exact (hsign_smul (EW a)).symm.trans
        ((congrArg (fun y => sign • y) hab).trans (hsign_smul (EW b)))
    · intro z
      obtain ⟨a, ha⟩ := hEW.surjective (sign • z)
      refine ⟨a, ?_⟩
      change sign • EW a = z
      rw [ha, hsign_smul]
  have hsEUV : Function.Injective (sign • (EU.prodMap EV)) := by
    intro a b hab
    apply hEU.prodMap hEV
    exact (hsign_smul ((EU.prodMap EV) a)).symm.trans
      ((congrArg (fun y => sign • y) hab).trans (hsign_smul ((EU.prodMap EV) b)))
  have hmid := AddMonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f₁ f₂ f₃ f₄ g₁ g₂ g₃ g₄ DW (DU.prodMap DV) (DX.comp P) (sign • EW)
    (sign • (EU.prodMap EV)) hc₁ hc₂ hc₃ hc₄
    (compact_exact_sum k U V hU hV) (compact_exact_connecting k U V hU hV)
    (compact_exact_difference k U V hU hV)
    (DifferentialGeometry.Homology.singularMayerVietoris_exact_sum R148QZReducedH0.coefficients
      (TopCat.of X) U V hU hV hcover (r + 1))
    (DifferentialGeometry.Homology.singularMayerVietoris_exact_connecting R148QZReducedH0.coefficients
      (TopCat.of X) U V hU hV hcover r)
    (DifferentialGeometry.Homology.singularMayerVietoris_exact_difference R148QZReducedH0.coefficients
      (TopCat.of X) U V hU hV hcover r)
    hDW (hDU.prodMap hDV) hsEW hsEUV
  have hP := union_extension_surjective k U V hU hV hcover
  exact ⟨fun a b hab => by
    obtain ⟨a', rfl⟩ := hP a
    obtain ⟨b', rfl⟩ := hP b
    exact congrArg P (hmid.injective hab), fun x => by
      obtain ⟨a, ha⟩ := hmid.surjective x
      exact ⟨P a, ha⟩⟩

/-- The terminal right-exact diagram handles homological degree zero. -/
theorem bijective_zero_of_two_open_diagram
    (k : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (DX : Hc k X →+ H 0 X) (DU : Hc k U →+ H 0 U) (DV : Hc k V →+ H 0 V)
    (DW : Hc k ↥(U ∩ V) →+ H 0 ↥(U ∩ V))
    (hWU : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_left) 0
      (DW a) = DU (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left k a))
    (hWV : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_right) 0
      (DW a) = DV (extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right k a))
    (hUX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) U) 0
      (DU a) = DX (extensionByZero (TopCat.of X) U hU k a))
    (hVX : ∀ a, R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) V) 0
      (DV a) = DX (extensionByZero (TopCat.of X) V hV k a))
    (hDW : Function.Surjective DW) (hDU : Function.Bijective DU) (hDV : Function.Bijective DV)
    [Subsingleton (Hc (k + 1) ↥(U ∩ V))] : Function.Bijective DX := by
  let f₁ := compactDifference k U V hU hV
  let f₂ := compactSum k U V hU hV
  let g₁ := (DifferentialGeometry.Homology.singularMayerVietorisDifferenceMap
    R148QZReducedH0.coefficients (TopCat.of X) U V 0).toAddMonoidHom
  let g₂ := (DifferentialGeometry.Homology.singularMayerVietorisSumMap
    R148QZReducedH0.coefficients (TopCat.of X) U V 0).toAddMonoidHom
  let P := (extensionByZero (TopCat.of X) (U ∪ V) (hU.union hV) k).toAddMonoidHom
  have hf₂ : Function.Surjective f₂ := by
    intro x
    obtain ⟨a, b, hab⟩ := (compactSupport_exact_union k U V hU hV x).mp (Subsingleton.elim _ _)
    exact ⟨(a, b), hab⟩
  have hmid := AddMonoidHom.bijective_of_surjective_of_bijective_of_right_exact
    f₁ f₂ g₁ g₂ DW (DU.prodMap DV) (DX.comp P)
    (difference_square k 0 U V hU hV DU DV DW hWU hWV)
    (sum_square k 0 U V hU hV DX DU DV hUX hVX)
    (compact_exact_sum k U V hU hV)
    (DifferentialGeometry.Homology.singularMayerVietoris_exact_sum R148QZReducedH0.coefficients
      (TopCat.of X) U V hU hV hcover 0) hDW (hDU.prodMap hDV) hf₂
    (DifferentialGeometry.Homology.singularMayerVietorisSumMap_zero_surjective R148QZReducedH0.coefficients
      (TopCat.of X) U V hcover)
  have hP := union_extension_surjective k U V hU hV hcover
  exact ⟨fun a b hab => by
    obtain ⟨a', rfl⟩ := hP a
    obtain ⟨b', rfl⟩ := hP b
    exact congrArg P (hmid.injective hab), fun x => by
      obtain ⟨a, ha⟩ := hmid.surjective x
      exact ⟨P a, ha⟩⟩

end RauzyN4.R148QZCapGluing
