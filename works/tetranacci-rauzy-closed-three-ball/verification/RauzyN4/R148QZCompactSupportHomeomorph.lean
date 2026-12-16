import RauzyN4.R148QZEuclideanCompactSupport
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Homeomorphism transport on the existing actual Q/Z compact-support
colimit. The representative map is pullback by the inverse homeomorphism
on the literal complementary pairs, with support carried by the forward
homeomorphism. This construction supplies actual inverse maps and retains
the actual cap naturality square.
-/

noncomputable section
open Set Topology TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology

namespace RauzyN4.R148QZCompactSupportHomeomorph

open R148QZRelativeCohomology R148QZRelativeCapHomology R148QZExcision
open R148QZCompactSupport R148QZCompactSupportOpen R148QZCompactSupportCap
open R148QZLocalCapAllDegrees R148QZEuclideanCompactSupport

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

section Homeomorphism

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def imageSupport (e : X ≃ₜ Y) (K : Compacts X) : Compacts Y := K.map e e.continuous

theorem imageSupport_mono (e : X ≃ₜ Y) {K L : Compacts X} (hKL : K ≤ L) :
    imageSupport e K ≤ imageSupport e L := image_mono hKL

theorem imageSupport_inverse (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) : imageSupport e.symm L = K := by
  subst L
  exact (Compacts.equiv e).symm_apply_apply K

def inversePair_mapsTo (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) :
    MapsTo (TopCat.ofHom (e.symm : C(Y, X))) (L : Set Y)ᶜ (K : Set X)ᶜ := by
  intro y hy hx
  apply hy
  rw [← hKL]
  exact ⟨e.symm y, hx, e.apply_symm_apply y⟩

/-- Actual inverse-homeomorphism pullback on two matching supports. -/
def supportPushforward (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) (n : ℕ) :
    supportModule (TopCat.of X) n K ⟶ supportModule (TopCat.of Y) n L :=
  qzRelativeCohomologyMap (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K L hKL) n

theorem supportPushforward_inverse (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) (n : ℕ) :
    supportPushforward e K L hKL n ≫
      supportPushforward e.symm L K (imageSupport_inverse e K L hKL) n =
        𝟙 (supportModule (TopCat.of X) n K) := by
  unfold supportPushforward
  simp only [Homeomorph.symm_symm]
  rw [← qzRelativeCohomologyMap_comp
    (TopCat.ofHom (e : C(X, Y)))
      (inversePair_mapsTo e.symm L K (imageSupport_inverse e K L hKL))
    (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K L hKL) n]
  have hid : TopCat.ofHom (e : C(X, Y)) ≫ TopCat.ofHom (e.symm : C(Y, X)) =
      𝟙 (TopCat.of X) := by
    ext x
    exact e.symm_apply_apply x
  exact (qzRelativePullback_congr _ (fun _ hx => hx) hid n).trans
    (qzRelativeCohomologyMap_id (TopCat.of X) (K : Set X)ᶜ n)

theorem supportPushforward_naturality (e : X ≃ₜ Y)
    (K K' : Compacts X) (L L' : Compacts Y) (hKK : K ≤ K') (hLL : L ≤ L')
    (hKL : imageSupport e K = L) (hKL' : imageSupport e K' = L') (n : ℕ) :
    supportPushforward e K L hKL n ≫ ModuleCat.ofHom (supportMap (TopCat.of Y) n L L' hLL) =
      ModuleCat.ofHom (supportMap (TopCat.of X) n K K' hKK) ≫ supportPushforward e K' L' hKL' n := by
  change qzRelativeCohomologyMap (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K L hKL) n ≫
      qzRelativeCohomologyMap (𝟙 (TopCat.of Y)) (complement_mapsTo (TopCat.of Y) L L' hLL) n =
    qzRelativeCohomologyMap (𝟙 (TopCat.of X)) (complement_mapsTo (TopCat.of X) K K' hKK) n ≫
      qzRelativeCohomologyMap (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K' L' hKL') n
  rw [← qzRelativeCohomologyMap_comp
    (𝟙 (TopCat.of Y)) (complement_mapsTo (TopCat.of Y) L L' hLL)
    (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K L hKL) n,
    ← qzRelativeCohomologyMap_comp
      (TopCat.ofHom (e.symm : C(Y, X))) (inversePair_mapsTo e K' L' hKL')
      (𝟙 (TopCat.of X)) (complement_mapsTo (TopCat.of X) K K' hKK) n]
  exact qzRelativePullback_congr _ _ (by simp only [Category.id_comp, Category.comp_id]) n

theorem supportPushforward_compatible (e : X ≃ₜ Y)
    (K K' : Compacts X) (L L' : Compacts Y) (hKK : K ≤ K') (hLL : L ≤ L')
    (hKL : imageSupport e K = L) (hKL' : imageSupport e K' = L') (n : ℕ)
    (a : supportFamily (TopCat.of X) n K) :
    supportPushforward e K' L' hKL' n (supportMap (TopCat.of X) n K K' hKK a) =
      supportMap (TopCat.of Y) n L L' hLL (supportPushforward e K L hKL n a) :=
  (congrArg (fun f : supportModule (TopCat.of X) n K ⟶ supportModule (TopCat.of Y) n L' => f a)
    (supportPushforward_naturality e K K' L L' hKK hLL hKL hKL' n)).symm

/-- The actual map on the original compact-support direct limits. -/
def pushforward (e : X ≃ₜ Y) (n : ℕ) :
    CompactCohomology (TopCat.of X) n →ₗ[Scalars] CompactCohomology (TopCat.of Y) n :=
  R148QZCompactSupport.lift (TopCat.of X) n
    (ModuleCat.of Scalars (CompactCohomology (TopCat.of Y) n))
    (fun K => (ofSupport (TopCat.of Y) n (imageSupport e K)).comp
      (supportPushforward e K (imageSupport e K) rfl n).hom)
    (by
      intro K L hKL a
      change ofSupport (TopCat.of Y) n (imageSupport e L)
        (supportPushforward e L (imageSupport e L) rfl n
          (supportMap (TopCat.of X) n K L hKL a)) = _
      rw [supportPushforward_compatible e K L (imageSupport e K) (imageSupport e L)
        hKL (imageSupport_mono e hKL) rfl rfl n a]
      exact ofSupport_map (TopCat.of Y) n (imageSupport e K) (imageSupport e L)
        (imageSupport_mono e hKL) (supportPushforward e K (imageSupport e K) rfl n a))

@[simp] theorem pushforward_ofSupport (e : X ≃ₜ Y) (n : ℕ) (K : Compacts X)
    (a : supportFamily (TopCat.of X) n K) :
    pushforward e n (ofSupport (TopCat.of X) n K a) =
      ofSupport (TopCat.of Y) n (imageSupport e K) (supportPushforward e K (imageSupport e K) rfl n a) :=
  R148QZCompactSupport.lift_ofSupport _ _ _ _ _ _ _

theorem pushforward_ofSupport_same (e : X ≃ₜ Y) (n : ℕ) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) (a : supportFamily (TopCat.of X) n K) :
    pushforward e n (ofSupport (TopCat.of X) n K a) =
      ofSupport (TopCat.of Y) n L (supportPushforward e K L hKL n a) := by
  subst L
  exact pushforward_ofSupport e n K a

@[simp] theorem pushforward_inverse_apply (e : X ≃ₜ Y) (n : ℕ)
    (z : CompactCohomology (TopCat.of X) n) : pushforward e.symm n (pushforward e n z) = z := by
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of X) n z
  rw [pushforward_ofSupport,
    pushforward_ofSupport_same e.symm n (imageSupport e K) K (imageSupport_inverse e K _ rfl)]
  exact congrArg (ofSupport (TopCat.of X) n K)
    (congrArg (fun f : supportModule (TopCat.of X) n K ⟶ supportModule (TopCat.of X) n K => f a)
      (supportPushforward_inverse e K (imageSupport e K) rfl n))

theorem pushforward_bijective (e : X ≃ₜ Y) (n : ℕ) : Function.Bijective (pushforward e n) :=
  ⟨Function.LeftInverse.injective (pushforward_inverse_apply e n),
    Function.RightInverse.surjective (pushforward_inverse_apply e.symm n)⟩

def compactSupportEquiv (e : X ≃ₜ Y) (n : ℕ) :
    CompactCohomology (TopCat.of X) n ≃ₗ[Scalars] CompactCohomology (TopCat.of Y) n :=
  LinearEquiv.ofBijective (pushforward e n) (pushforward_bijective e n)

private theorem integerRelativeMap_congr {A B : TopCat.{0}} {S : Set A} {T : Set B}
    {f g : A ⟶ B} (hf : MapsTo f S T) (hg : MapsTo g S T) (hfg : f = g) (n : ℕ) :
    IntegerHomology.relativeHomologyMap f hf n = IntegerHomology.relativeHomologyMap g hg n := by
  cases hfg
  rfl

/-- The corresponding actual integer relative maps on matching supports. -/
def integerSupportIso (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) (n : ℕ) :
    IntegerHomology.relativeHomology (TopCat.of X) (K : Set X)ᶜ n ≅
      IntegerHomology.relativeHomology (TopCat.of Y) (L : Set Y)ᶜ n where
  hom := IntegerHomology.relativeHomologyMap (TopCat.ofHom (e : C(X, Y)))
    (inversePair_mapsTo e.symm L K (imageSupport_inverse e K L hKL)) n
  inv := IntegerHomology.relativeHomologyMap (TopCat.ofHom (e.symm : C(Y, X)))
    (inversePair_mapsTo e K L hKL) n
  hom_inv_id := by
    rw [← IntegerHomology.relativeHomologyMap_comp]
    have hid : TopCat.ofHom (e : C(X, Y)) ≫ TopCat.ofHom (e.symm : C(Y, X)) =
        𝟙 (TopCat.of X) := by ext x; exact e.symm_apply_apply x
    exact (integerRelativeMap_congr _ (fun _ hx => hx) hid n).trans
      (IntegerHomology.relativeHomologyMap_id (TopCat.of X) (K : Set X)ᶜ n)
  inv_hom_id := by
    rw [← IntegerHomology.relativeHomologyMap_comp]
    have hid : TopCat.ofHom (e.symm : C(Y, X)) ≫ TopCat.ofHom (e : C(X, Y)) =
        𝟙 (TopCat.of Y) := by ext y; exact e.apply_symm_apply y
    exact (integerRelativeMap_congr _ (fun _ hx => hx) hid n).trans
      (IntegerHomology.relativeHomologyMap_id (TopCat.of Y) (L : Set Y)ᶜ n)

/-- Actual cap naturality at the same transported compact support. -/
theorem cap_supportPushforward (e : X ≃ₜ Y) (K : Compacts X) (L : Compacts Y)
    (hKL : imageSupport e K = L) (k m : ℕ)
    (a : supportFamily (TopCat.of X) k K)
    (c : IntegerHomology.relativeHomology (TopCat.of X) (K : Set X)ᶜ (k + m)) :
    R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(X, Y))) m
        (qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m a c) =
      qzActualRelativeCohomologyCapToAbsolute (L : Set Y)ᶜ k m
        (supportPushforward e K L hKL k a) ((integerSupportIso e K L hKL (k + m)).hom c) := by
  have hcancel := congrArg
    (fun f : supportModule (TopCat.of X) k K ⟶ supportModule (TopCat.of X) k K => f a)
    (supportPushforward_inverse e K L hKL k)
  change supportPushforward e.symm L K (imageSupport_inverse e K L hKL) k
    (supportPushforward e K L hKL k a) = a at hcancel
  have h := qzActualRelativeCohomologyCapToAbsolute_natural k m (e : C(X, Y))
    (inversePair_mapsTo e.symm L K (imageSupport_inverse e K L hKL))
    (supportPushforward e K L hKL k a) c
  change R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(X, Y))) m
      (qzActualRelativeCohomologyCapToAbsolute (K : Set X)ᶜ k m
        (supportPushforward e.symm L K (imageSupport_inverse e K L hKL) k
          (supportPushforward e K L hKL k a)) c) = _ at h
  rw [hcancel] at h
  exact h

def homologyIso (e : X ≃ₜ Y) (n : ℕ) :
    R148QZReducedH0.homology (TopCat.of X) n ≅ R148QZReducedH0.homology (TopCat.of Y) n :=
  HomologicalComplex.homologyMapIso (R148QZReducedH0.chains.mapIso
    (TopCat.isoOfHomeo (X := TopCat.of X) (Y := TopCat.of Y) e)) n

@[simp] theorem homologyIso_hom (e : X ≃ₜ Y) (n : ℕ) :
    (homologyIso e n).hom = R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(X, Y))) n := rfl

end Homeomorphism

section EuclideanModel

variable {E Y : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [TopologicalSpace Y]

/-- A given actual compatible integer family on a space homeomorphic to E
gives the genuine compact-support cap bijection. Only its actual local
generator is required; no cap or duality assertion is a hypothesis. -/
theorem compactSupportCap_bijective_of_homeomorph
    (e : E ≃ₜ Y) (n : ℕ) (hd : Module.finrank ℝ E = n + 2)
    (p : E) (k m : ℕ) (hkm : k + m = n + 2)
    (cY : CompatibleIntegerFamily (TopCat.of Y) (k + m))
    (hp : Function.Bijective (fun z : ℤ => z • cY.classAt {e p})) :
    Function.Bijective (compactSupportCap (TopCat.of Y) k m cY) := by
  let K : Compacts E := {p}
  let L : Compacts Y := imageSupport e K
  let I := integerSupportIso e K L rfl (k + m)
  let c0 := I.inv (cY.classAt L)
  have hL : L = {e p} := Compacts.map_singleton e.continuous p
  have hgenL : Function.Bijective (fun z : ℤ => z • cY.classAt L) := by
    rw [hL]
    exact hp
  have hgen0 : Function.Bijective (fun z : ℤ => z • c0) := by
    change Function.Bijective (fun z : ℤ => z • I.inv (cY.classAt L))
    simpa only [Function.comp_def, map_zsmul, Iso.toLinearEquiv_apply,
      Iso.symm_hom] using I.symm.toLinearEquiv.bijective.comp hgenL
  have hc0 : I.hom c0 = cY.classAt L := by
    exact congrArg
      (fun f : IntegerHomology.relativeHomology (TopCat.of Y) (L : Set Y)ᶜ (k + m) ⟶
        IntegerHomology.relativeHomology (TopCat.of Y) (L : Set Y)ᶜ (k + m) => f (cY.classAt L))
      I.inv_hom_id
  have hlocal : Function.Bijective
      (fun a : supportFamily (TopCat.of E) k K =>
        qzActualRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m a c0) := by
    change Function.Bijective
      (fun a : qzRelativeCohomology (TopCat.of E) ({p}ᶜ : Set E) k =>
        qzActualRelativeCohomologyCapToAbsolute ({p}ᶜ : Set E) k m a c0)
    exact qzNormedLocalCap_bijective_of_generator E n hd p k m hkm c0 hgen0
  have hformula (a : supportFamily (TopCat.of E) k K) :
      compactSupportCap (TopCat.of Y) k m cY
          (pushforward e k (ofSupport (TopCat.of E) k K a)) =
        R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(E, Y))) m
          (qzActualRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m a c0) := by
    rw [pushforward_ofSupport, compactSupportCap_ofSupport]
    have h := cap_supportPushforward e K L rfl k m a c0
    change R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(E, Y))) m
        (qzActualRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m a c0) =
      qzActualRelativeCohomologyCapToAbsolute (L : Set Y)ᶜ k m
        (supportPushforward e K L rfl k a) (I.hom c0) at h
    rw [hc0] at h
    exact h.symm
  have hsource : Function.Bijective
      (fun a : supportFamily (TopCat.of E) k K =>
        pushforward e k (ofSupport (TopCat.of E) k K a)) :=
    (pushforward_bijective e k).comp (ofSupport_singleton_bijective E k p)
  have hcomp : Function.Bijective
      (fun a : supportFamily (TopCat.of E) k K =>
        compactSupportCap (TopCat.of Y) k m cY
          (pushforward e k (ofSupport (TopCat.of E) k K a))) := by
    have heq : (fun a : supportFamily (TopCat.of E) k K =>
        compactSupportCap (TopCat.of Y) k m cY
          (pushforward e k (ofSupport (TopCat.of E) k K a))) =
      (fun a => R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(E, Y))) m
        (qzActualRelativeCohomologyCapToAbsolute (K : Set E)ᶜ k m a c0)) := funext hformula
    rw [heq]
    exact (homologyIso e m).toLinearEquiv.bijective.comp hlocal
  exact (Function.Bijective.of_comp_iff (compactSupportCap (TopCat.of Y) k m cY) hsource).mp hcomp

end EuclideanModel

section OpenBalls

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual standard homeomorphism to any positive-radius open ball. -/
def ballHomeomorph (p : E) (r : ℝ) (hr : 0 < r) : E ≃ₜ Metric.ball p r :=
  (Homeomorph.unitBall (E := E)).trans
    (OpenPartialHomeomorph.unitBallBall p r hr).toHomeomorphSourceTarget

/-- Actual open-ball cap duality in every complementary degree, for the
specified compatible integer family. Local generation is geometric data. -/
theorem compactSupportCap_ball_bijective
    (n : ℕ) (hd : Module.finrank ℝ E = n + 2) (p : E) (r : ℝ) (hr : 0 < r)
    (k m : ℕ) (hkm : k + m = n + 2)
    (c : CompatibleIntegerFamily (TopCat.of (Metric.ball p r)) (k + m))
    (hc : ∀ q : Metric.ball p r, Function.Bijective (fun z : ℤ => z • c.classAt {q})) :
    Function.Bijective (compactSupportCap (TopCat.of (Metric.ball p r)) k m c) :=
  compactSupportCap_bijective_of_homeomorph (ballHomeomorph E p r hr) n hd 0 k m hkm c
    (hc (ballHomeomorph E p r hr 0))

end OpenBalls

end RauzyN4.R148QZCompactSupportHomeomorph
