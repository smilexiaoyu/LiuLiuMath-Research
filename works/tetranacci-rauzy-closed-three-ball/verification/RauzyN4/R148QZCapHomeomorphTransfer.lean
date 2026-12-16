import RauzyN4.R148QZCapOrientationTransport

/-! Homeomorphism transfer for arbitrary actual compact-support cap maps.
Unlike the Euclidean seed, this transfers a proved cap statement on any
Hausdorff space.  Its hypotheses concern genuine integer local generators. -/
noncomputable section
open Set TopologicalSpace CategoryTheory CategoryTheory.Limits
open DifferentialGeometry.Topology
namespace RauzyN4.R148QZCapHomeomorphTransfer
open R148QZRelativeCapHomology R148QZCompactSupportCap R148QZCompactSupport
open R148QZCompactSupportOpen R148QZCompactSupportHomeomorph
open R148QZCapOrientationTransport
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem compactSupportCap_homeomorph_apply (e : X ≃ₜ Y) (k m : ℕ)
    (cX : CompatibleIntegerFamily (TopCat.of X) (k + m))
    (cY : CompatibleIntegerFamily (TopCat.of Y) (k + m))
    (hc : ∀ K : Compacts X,
      (integerSupportIso e K (imageSupport e K) rfl (k + m)).hom (cX.classAt K) =
        cY.classAt (imageSupport e K))
    (a : CompactCohomology (TopCat.of X) k) :
    compactSupportCap (TopCat.of Y) k m cY (pushforward e k a) =
      R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(X, Y))) m
        (compactSupportCap (TopCat.of X) k m cX a) := by
  obtain ⟨K, a, rfl⟩ := exists_support_representative (TopCat.of X) k a
  rw [pushforward_ofSupport, compactSupportCap_ofSupport, compactSupportCap_ofSupport]
  have h := cap_supportPushforward e K (imageSupport e K) rfl k m a (cX.classAt K)
  rw [hc K] at h
  exact h.symm

variable [T2Space Y]

/-- A cap theorem on X transfers to Y for every actual integer orientation
family.  The required family on X is constructed by genuine open excision. -/
theorem compactSupportCap_bijective_transfer (e : X ≃ₜ Y) (k m : ℕ)
    (hX : ∀ c : CompatibleIntegerFamily (TopCat.of X) (k + m),
      (∀ p : X, Function.Bijective (fun z : ℤ => z • c.classAt {p})) →
        Function.Bijective (compactSupportCap (TopCat.of X) k m c))
    (cY : CompatibleIntegerFamily (TopCat.of Y) (k + m))
    (hpY : ∀ p : Y, Function.Bijective (fun z : ℤ => z • cY.classAt {p})) :
    Function.Bijective (compactSupportCap (TopCat.of Y) k m cY) := by
  let cX := restrictFamily (k + m) (e : C(X, Y)) e.isOpenEmbedding cY
  have hpX (p : X) : Function.Bijective (fun z : ℤ => z • cX.classAt {p}) :=
    restrictFamily_localGenerator (k + m) (e : C(X, Y)) e.isOpenEmbedding cY p (hpY (e p))
  have hc (K : Compacts X) :
      (integerSupportIso e K (imageSupport e K) rfl (k + m)).hom (cX.classAt K) =
        cY.classAt (imageSupport e K) :=
    restrictFamily_map (k + m) (e : C(X, Y)) e.isOpenEmbedding cY K
  have heq : (fun a : CompactCohomology (TopCat.of X) k =>
      compactSupportCap (TopCat.of Y) k m cY (pushforward e k a)) =
      (fun a => R148QZReducedH0.homologyMap (TopCat.ofHom (e : C(X, Y))) m
        (compactSupportCap (TopCat.of X) k m cX a)) :=
    funext (compactSupportCap_homeomorph_apply e k m cX cY hc)
  have hb : Function.Bijective (fun a : CompactCohomology (TopCat.of X) k =>
      compactSupportCap (TopCat.of Y) k m cY (pushforward e k a)) := by
    rw [heq]
    exact (homologyIso e m).toLinearEquiv.bijective.comp (hX cX hpX)
  exact (Function.Bijective.of_comp_iff (compactSupportCap (TopCat.of Y) k m cY)
    (pushforward_bijective e k)).mp hb

end RauzyN4.R148QZCapHomeomorphTransfer
