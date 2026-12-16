import RauzyN4.R148QZCapGluing
import RauzyN4.R148QZCapOpenCover

/-! Binary-open-cover closure for the actual compact-support Q/Z cap.
All orientation restrictions are constructed by actual open excision;
all cap squares, including the signed connecting square, are proved by
the preceding modules. No cap-compatibility premise remains. -/
noncomputable section
open Set TopologicalSpace CategoryTheory
namespace RauzyN4.R148QZCapCover
open R148QZCompactSupport R148QZCompactSupportOpen R148QZCompactSupportOpenNaturality
open R148QZCompactSupportCap R148QZSphereCapNaturality R148QZCapOrientationTransport
open R148QZCapOpenCover R148QZCompactSupportMayerVietoris
open R148QZCompactSupportCapMayerVietoris R148QZCapGluing
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {X : Type} [TopologicalSpace X] [T2Space X]

private theorem degreeCast_nested_map {n t : ℕ} (h : n = t)
    (U V : Set X) (hUV : U ⊆ V)
    (cU : CompatibleIntegerFamily (TopCat.of U) n)
    (cV : CompatibleIntegerFamily (TopCat.of V) n)
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
          (nested_mapsTo (TopCat.of X) hUV K (targetSupport (TopCat.of X) hUV K)
            (targetSupport_same (TopCat.of X) hUV K)) n (cU.classAt K) =
        cV.classAt (targetSupport (TopCat.of X) hUV K)) (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.setInclusion hUV)
        (nested_mapsTo (TopCat.of X) hUV K (targetSupport (TopCat.of X) hUV K)
          (targetSupport_same (TopCat.of X) hUV K)) t ((degreeCast h cU).classAt K) =
      (degreeCast h cV).classAt (targetSupport (TopCat.of X) hUV K) := by
  subst t
  exact hc K

private theorem degreeCast_ambient_map {n t : ℕ} (h : n = t)
    (U : Set X) (cU : CompatibleIntegerFamily (TopCat.of U) n)
    (cX : CompatibleIntegerFamily (TopCat.of X) n)
    (hc : ∀ K : Compacts U,
      IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) U)
          (supportInclusion_mapsTo (TopCat.of X) U K) n (cU.classAt K) =
        cX.classAt (supportInAmbient (TopCat.of X) U K)) (K : Compacts U) :
    IntegerHomology.relativeHomologyMap (IntegerHomology.inclusion (TopCat.of X) U)
        (supportInclusion_mapsTo (TopCat.of X) U K) t ((degreeCast h cU).classAt K) =
      eqToHom (congrArg (fun i => IntegerHomology.relativeHomology (TopCat.of X)
        (supportInAmbient (TopCat.of X) U K : Set X)ᶜ i) h)
        (cX.classAt (supportInAmbient (TopCat.of X) U K)) := by
  subst t
  exact hc K

/-- The actual cap is bijective on a two-open cover if it is bijective
in complementary degrees on the two opens and their intersection. The
additional upper-degree vanishing is used only at homological degree zero. -/
theorem compactSupportCap_bijective_of_two_open_cover
    (n : ℕ) (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    (hcover : ∀ x : X, x ∈ U ∨ x ∈ V)
    (hlocal : ∀ S : Set X, (S = U ∨ S = V ∨ S = U ∩ V) → CapProperty (TopCat.of X) n S)
    (hvanish : ∀ q : ℕ, n < q → Subsingleton (CompactCohomology (TopCat.of ↥(U ∩ V)) q))
    (k m : ℕ) (hkm : k + m = n)
    (cX : CompatibleIntegerFamily (TopCat.of X) (k + m))
    (hp : ∀ p : X, Function.Bijective (fun z : ℤ => z • cX.classAt {p})) :
    Function.Bijective (compactSupportCap (TopCat.of X) k m cX) := by
  let cU := restrictedOpenFamily (TopCat.of X) (k + m) U hU cX
  let cV := restrictedOpenFamily (TopCat.of X) (k + m) V hV cX
  let cW := restrictedOpenFamily (TopCat.of X) (k + m) (U ∩ V) (hU.inter hV) cX
  have hpU := restrictedOpenFamily_localGenerator (TopCat.of X) (k + m) U hU cX hp
  have hpV := restrictedOpenFamily_localGenerator (TopCat.of X) (k + m) V hV cX hp
  have hpW := restrictedOpenFamily_localGenerator (TopCat.of X) (k + m) (U ∩ V) (hU.inter hV) cX hp
  have hbijU := hlocal U (Or.inl rfl) k m hkm cU hpU
  have hbijV := hlocal V (Or.inr (Or.inl rfl)) k m hkm cV hpV
  have hbijW := hlocal (U ∩ V) (Or.inr (Or.inr rfl)) k m hkm cW hpW
  have hcWU := restrictedOpenFamily_natural (TopCat.of X) (k + m)
    (U ∩ V) U (hU.inter hV) hU inter_subset_left cX
  have hcWV := restrictedOpenFamily_natural (TopCat.of X) (k + m)
    (U ∩ V) V (hU.inter hV) hV inter_subset_right cX
  have hcUX := restrictedOpenFamily_map (TopCat.of X) (k + m) U hU cX
  have hcVX := restrictedOpenFamily_map (TopCat.of X) (k + m) V hV cX
  have hcWX := restrictedOpenFamily_map (TopCat.of X) (k + m) (U ∩ V) (hU.inter hV) cX
  have hWU (a : Hc k ↥(U ∩ V)) :
      R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_left) m
        (compactSupportCap (TopCat.of ↥(U ∩ V)) k m cW a) =
      compactSupportCap (TopCat.of U) k m cU
        (extensionBetween (TopCat.of X) (hU.inter hV) hU inter_subset_left k a) :=
    compactSupportCap_extensionBetween_apply (TopCat.of X) (hU.inter hV) hU inter_subset_left
      k m cW cU hcWU a
  have hWV (a : Hc k ↥(U ∩ V)) :
      R148QZReducedH0.homologyMap (IntegerHomology.setInclusion inter_subset_right) m
        (compactSupportCap (TopCat.of ↥(U ∩ V)) k m cW a) =
      compactSupportCap (TopCat.of V) k m cV
        (extensionBetween (TopCat.of X) (hU.inter hV) hV inter_subset_right k a) :=
    compactSupportCap_extensionBetween_apply (TopCat.of X) (hU.inter hV) hV inter_subset_right
      k m cW cV hcWV a
  have hUX (a : Hc k U) :
      R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) U) m
        (compactSupportCap (TopCat.of U) k m cU a) =
      compactSupportCap (TopCat.of X) k m cX (extensionByZero (TopCat.of X) U hU k a) :=
    LinearMap.congr_fun (compactSupportCap_extensionByZero (TopCat.of X) U hU k m cU cX hcUX) a
  have hVX (a : Hc k V) :
      R148QZReducedH0.homologyMap (IntegerHomology.inclusion (TopCat.of X) V) m
        (compactSupportCap (TopCat.of V) k m cV a) =
      compactSupportCap (TopCat.of X) k m cX (extensionByZero (TopCat.of X) V hV k a) :=
    LinearMap.congr_fun (compactSupportCap_extensionByZero (TopCat.of X) V hV k m cV cX hcVX) a
  cases m with
  | zero =>
    letI := hvanish (k + 1) (by omega)
    exact bijective_zero_of_two_open_diagram k U V hU hV hcover
      (compactSupportCap (TopCat.of X) k 0 cX).toAddMonoidHom
      (compactSupportCap (TopCat.of U) k 0 cU).toAddMonoidHom
      (compactSupportCap (TopCat.of V) k 0 cV).toAddMonoidHom
      (compactSupportCap (TopCat.of ↥(U ∩ V)) k 0 cW).toAddMonoidHom
      hWU hWV hUX hVX hbijW.surjective hbijU hbijV
  | succ r =>
    have hdegree : k + r + 1 = (k + 1) + r := by omega
    let cUnext := degreeCast hdegree cU
    let cVnext := degreeCast hdegree cV
    let cWnext := degreeCast hdegree cW
    have hbijEU := hlocal U (Or.inl rfl) (k + 1) r (by omega) cUnext
      (fun p => degreeCast_localGenerator hdegree cU p (hpU p))
    have hbijEV := hlocal V (Or.inr (Or.inl rfl)) (k + 1) r (by omega) cVnext
      (fun p => degreeCast_localGenerator hdegree cV p (hpV p))
    have hbijEW := hlocal (U ∩ V) (Or.inr (Or.inr rfl)) (k + 1) r (by omega) cWnext
      (fun p => degreeCast_localGenerator hdegree cW p (hpW p))
    apply bijective_succ_of_two_open_diagram k r U V hU hV hcover
      (compactSupportCap (TopCat.of X) k (r + 1) cX).toAddMonoidHom
      (compactSupportCap (TopCat.of U) k (r + 1) cU).toAddMonoidHom
      (compactSupportCap (TopCat.of V) k (r + 1) cV).toAddMonoidHom
      (compactSupportCap (TopCat.of ↥(U ∩ V)) k (r + 1) cW).toAddMonoidHom
      (compactSupportCap (TopCat.of U) (k + 1) r cUnext).toAddMonoidHom
      (compactSupportCap (TopCat.of V) (k + 1) r cVnext).toAddMonoidHom
      (compactSupportCap (TopCat.of ↥(U ∩ V)) (k + 1) r cWnext).toAddMonoidHom
      hWU hWV
    · exact compactSupportCap_extensionBetween_apply (TopCat.of X) (hU.inter hV) hU inter_subset_left
        (k + 1) r cWnext cUnext (degreeCast_nested_map hdegree (U ∩ V) U inter_subset_left cW cU hcWU)
    · exact compactSupportCap_extensionBetween_apply (TopCat.of X) (hU.inter hV) hV inter_subset_right
        (k + 1) r cWnext cVnext (degreeCast_nested_map hdegree (U ∩ V) V inter_subset_right cW cV hcWV)
    · exact hUX
    · exact hVX
    · exact compactSupportCap_mayerVietoris k r U V hU hV hcover cX cWnext
        (degreeCast_ambient_map hdegree (U ∩ V) cW cX hcWX)
    · exact hbijW.surjective
    · exact hbijU
    · exact hbijV
    · exact hbijEW
    · exact hbijEU.injective
    · exact hbijEV.injective

end RauzyN4.R148QZCapCover
