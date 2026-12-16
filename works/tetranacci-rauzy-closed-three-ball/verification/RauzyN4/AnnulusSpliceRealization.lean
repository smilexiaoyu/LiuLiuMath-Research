import RauzyN4.AnnulusBandSplicePL
import RauzyN4.AnnulusBandSpliceLocal

/-!
Identify the explicit continuous middle-band splice with the actual PL
map on the standard annulus.  All parametrizations used below are actual
homeomorphisms of the given carriers, so fibers and double values can be
transported without changing the target or adding covering assumptions.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusSpliceRealization

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {S E F : Type*}
  [NormedAddCommGroup S] [NormedSpace ℝ S] [FiniteDimensional ℝ S]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The topological homeomorphism on the very same two PL carriers. -/
def plHomeomorph {f : S → E} {P : Set S} {Q : Set E}
    (h : IsPLHomeomorphOn f P Q) : P ≃ₜ Q where
  toFun x := ⟨f x, h.bijOn.mapsTo x.2⟩
  invFun y := ⟨Function.invFunOn f P y, h.symm.bijOn.mapsTo y.2⟩
  left_inv x := Subtype.ext (h.bijOn.invOn_invFunOn.1 x.2)
  right_inv y := Subtype.ext (h.bijOn.invOn_invFunOn.2 y.2)
  continuous_toFun := h.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _
  continuous_invFun := h.symm.isPiecewiseAffineOn.continuousOn.domRestrict.subtype_mk _

/-- Exchange the two factors and their subtype restrictions exactly. -/
def sourceHomeomorph (B : Set S) : (I × B) ≃ₜ (B ×ˢ Icc (0 : ℝ) 1) where
  toFun q := ⟨((q.2 : S), (q.1 : ℝ)), q.2.2, q.1.2⟩
  invFun p := (⟨p.1.2, p.2.2⟩, ⟨p.1.1, p.2.1⟩)
  left_inv q := rfl
  right_inv p := rfl
  continuous_toFun :=
    ((continuous_subtype_val.comp continuous_snd).prodMk
      (continuous_subtype_val.comp continuous_fst)).subtype_mk _
  continuous_invFun :=
    ((continuous_snd.comp continuous_subtype_val).subtype_mk _).prodMk
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)

theorem doublePointSet_precomp_homeomorph
    {T : Type*} [TopologicalSpace T] {P : Set E}
    (e : T ≃ₜ P) (f : E → F) :
    doublePointSet (fun q => f (e q)) univ = doublePointSet f P := by
  ext y
  constructor
  · rintro ⟨p, _, q, _, hpq, hpy, hqy⟩
    refine ⟨e p, (e p).2, e q, (e q).2, ?_, hpy, hqy⟩
    exact fun heq => hpq (e.injective (Subtype.ext heq))
  · rintro ⟨p, hp, q, hq, hpq, hpy, hqy⟩
    refine ⟨e.symm ⟨p, hp⟩, mem_univ _, e.symm ⟨q, hq⟩, mem_univ _, ?_, ?_, ?_⟩
    · intro heq
      have heq' := congrArg (fun z : T => ((e z : P) : E)) heq
      exact hpq (by simpa only [e.apply_symm_apply] using heq')
    · simpa only [e.apply_symm_apply] using hpy
    · simpa only [e.apply_symm_apply] using hqy

theorem fiber_encard_precomp_homeomorph
    {T : Type*} [TopologicalSpace T] {P : Set E}
    (e : T ≃ₜ P) (f : E → F) (y : F) :
    (univ ∩ (fun q => f (e q)) ⁻¹' {y}).encard = (P ∩ f ⁻¹' {y}).encard := by
  let v : T → E := fun q => e q
  have hv : Function.Injective v := Subtype.val_injective.comp e.injective
  have himage : v '' (univ ∩ (fun q => f (e q)) ⁻¹' {y}) = P ∩ f ⁻¹' {y} := by
    ext x
    constructor
    · rintro ⟨q, ⟨_, hq⟩, rfl⟩
      exact ⟨(e q).2, hq⟩
    · rintro ⟨hx, hfx⟩
      refine ⟨e.symm ⟨x, hx⟩, ⟨mem_univ _, ?_⟩, ?_⟩
      · change f (e (e.symm ⟨x, hx⟩)) = y
        rw [e.apply_symm_apply]
        exact hfx
      · simp only [v, e.apply_symm_apply]
  rw [← hv.encard_image, himage]

/-- The old PL map expressed on the continuous cylinder, using the
specified actual source chart. -/
def parametrizedMap {B : Set S} {A : Set E} {g : S × ℝ → E} {f : E → F}
    (hf : IsPiecewiseAffineOn f A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A) : C(I × B, F) :=
  ⟨fun q => f (g ((q.2 : S), (q.1 : ℝ))),
    hf.continuousOn.domRestrict.comp ((sourceHomeomorph B).trans (plHomeomorph hg)).continuous⟩

/-- Equality of the continuous and PL constructions, not merely a
homotopy or an abstract equivalence of their domains. -/
theorem spliceMap_eq_plSplice
    {B : Set S} {A : Set E} {g : S × ℝ → E} {f : E → F}
    (hf : IsPiecewiseAffineOn f A)
    (hg : IsPLHomeomorphOn g (B ×ˢ Icc (0 : ℝ) 1) A)
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B) (a b : I)
    (hpair : ∀ z ∈ B, f (g (ψ z, (a : ℝ))) = f (g (z, (b : ℝ))))
    (q : I × B) :
    AnnulusBandSplice.spliceMap (parametrizedMap hf hg) a b
      (plHomeomorph hψ).symm (fun z => hpair z z.2) q =
    AnnulusBandSplicePL.splice B (f ∘ g) a b ψ ((q.2 : S), (q.1 : ℝ)) := by
  rw [AnnulusBandSplice.spliceMap_apply]
  by_cases ht : (q.1 : ℝ) ≤ 1 / 2
  · have hmem : ((q.2 : S), (q.1 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) (1 / 2) :=
      ⟨q.2.2, q.1.2.1, ht⟩
    unfold AnnulusBandSplicePL.splice
    rw [piecewise_eq_of_mem _ _ _ hmem]
    simp only [AnnulusBandSplice.spliceLift, dif_pos ht]
    change f (g (ψ q.2, (a : ℝ) * (2 * (q.1 : ℝ)))) =
      f (g (ψ q.2, (2 * (a : ℝ)) * (q.1 : ℝ)))
    rw [show (a : ℝ) * (2 * (q.1 : ℝ)) = (2 * (a : ℝ)) * (q.1 : ℝ) by ring]
  · have hnot : ((q.2 : S), (q.1 : ℝ)) ∉ B ×ˢ Icc (0 : ℝ) (1 / 2) :=
      fun h => ht h.2.2
    unfold AnnulusBandSplicePL.splice
    rw [piecewise_eq_of_notMem _ _ _ hnot]
    simp only [AnnulusBandSplice.spliceLift, dif_neg ht]
    change f (g ((q.2 : S), (b : ℝ) + (1 - (b : ℝ)) * (2 * (q.1 : ℝ) - 1))) =
      f (g ((q.2 : S), (2 * (1 - (b : ℝ))) * (q.1 : ℝ) + (2 * (b : ℝ) - 1)))
    rw [show (b : ℝ) + (1 - (b : ℝ)) * (2 * (q.1 : ℝ) - 1) =
      (2 * (1 - (b : ℝ))) * (q.1 : ℝ) + (2 * (b : ℝ) - 1) by ring]

theorem splice_image_zero {B : Set S} (f : S × ℝ → F) (a b : ℝ)
    {ψ : S → S} (hψ : BijOn ψ B B) :
    AnnulusBandSplicePL.splice B f a b ψ '' (B ×ˢ {(0 : ℝ)}) =
      f '' (B ×ˢ {(0 : ℝ)}) := by
  ext y
  constructor
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    refine ⟨(ψ z, 0), ⟨hψ.mapsTo hz, rfl⟩, ?_⟩
    exact (AnnulusBandSplicePL.splice_zero f a b ψ hz).symm
  · rintro ⟨⟨z, t⟩, ⟨hz, rfl⟩, rfl⟩
    obtain ⟨w, hw, hzw⟩ := hψ.surjOn hz
    refine ⟨(w, 0), ⟨hw, rfl⟩, ?_⟩
    rw [AnnulusBandSplicePL.splice_zero f a b ψ hw, hzw]

end RauzyN4.AnnulusSpliceRealization
