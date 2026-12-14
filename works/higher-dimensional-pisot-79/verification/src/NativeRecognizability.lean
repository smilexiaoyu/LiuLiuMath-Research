/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Native recognizability for a proper positive substitution of nonintegral
expansion. The physical dilation, surjectivity and absence of a common period
are proved here rather than included as hypotheses.

The final injectivity argument reuses the physical VRec theorem of the
LiuLiuMath CRC project. Its assumptions are discharged for the actual hull.
-/
import NonintegralExpansion
import LiuLiuMath.CRC.VRec
import LiuLiuMath.CRC.VMorph
import LiuLiuMath.CRC.AtlasDilation
import LiuLiuMath.CRC.VFlow
import LiuLiuMath.CRC.VTile

noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.Pisot79.Recognizability

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Function

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  [Nonempty A] {S : RealSubstitution A} {v : Flow ℝ S.hull}

omit [Nonempty A] in
theorem physicalAtlas (hv : S.Physical v) (hρ : 1 < S.ρ) (prim : Primitive S.σ) :
    S.Atlas v where
  center := VTile.center hv
  realizes := VTile.realizes v prim hρ
  next := VTile.next hv
  unique := VTile.unique hv
  lattice := VTile.lattice hv
  localMatch := VTile.localMatch hv
  ext := VTile.ext hv
  minimal := VTile.minimal hv prim
  metric := VTile.metric hv

omit [Finite A] in
/-- A real tile of positive length rules out the trivial flow. -/
theorem flow_nontrivial (H : S.Atlas v) : ∃ t x, v t x ≠ x := by
  let a : A := Classical.arbitrary A
  obtain ⟨x, hx⟩ := H.realizes a
  refine ⟨S.ℓ a / 2, x, ?_⟩
  intro he
  have hm := hx.moved (S.ℓ a / 2)
  rw [he] at hm
  have hlen := S.pos a
  have h := H.unique hx hm (t := 0)
    ⟨le_rfl, by linarith⟩ ⟨by linarith, by linarith⟩
  linarith [h.1]

/-- The substitution word morphism constructs the actual dilation. -/
theorem exists_physical_dilation (hv : S.Physical v) : Nonempty (S.Dilation v) := by
  have leg (w : List A) (hw : Legal S.σ w) : Legal S.σ (w.flatMap S.σ) := by
    have h₁ : blockWord S.σ 1 = S.σ := by funext i; simp [blockWord]
    simpa only [h₁] using hw.expand 1
  obtain ⟨f, hc, he, hf⟩ :=
    physical_morphism hv hv S.σ S.ρ S.positive S.lengths leg
  exact ⟨⟨f, hc, he, hf⟩⟩

/-- Minimality and compactness make a continuous self-similarity onto. -/
theorem dilation_surjective (P : S.Dilation v) (H : S.Atlas v) :
    Surjective P.f := by
  obtain ⟨x, hx⟩ := H.realizes (Classical.arbitrary A)
  have hsub : range (fun t => v t (P.f x)) ⊆ range P.f := by
    rintro y ⟨t, rfl⟩
    refine ⟨v (t / S.ρ) x, ?_⟩
    rw [P.scale, mul_div_cancel₀ _ S.positive.ne']
  have hdense : Dense (range P.f) := (H.minimal (P.f x)).mono hsub
  have hclosed : IsClosed (range P.f) := (isCompact_range P.cont).isClosed
  intro y
  have hy := hdense y
  rw [hclosed.closure_eq] at hy
  exact hy

theorem no_global_period (P : S.Dilation v) (H : S.Atlas v)
    (hρ : ∀ z : ℤ, S.ρ ≠ (z : ℝ)) :
    ∀ p : ℝ, 0 < p → ¬ (∀ x, v p x = x) :=
  Periods.no_positive_global_period v (flow_nontrivial H) hρ
    (dilation_surjective P H) P.scale

/-- Nonintegral expansion discharges the aperiodicity assumption of the
physical recognizability theorem. -/
theorem dilation_bijective (P : S.Dilation v) (H : S.Atlas v)
    (hρ : 1 < S.ρ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a)
    (nonintegral : ∀ z : ℤ, S.ρ ≠ (z : ℝ)) : Bijective P.f := by
  let := S.hullMetric
  let T := P.charts H
  have surj := dilation_surjective P H
  have aper := no_global_period P H nonintegral
  have inj := T.vrec_injective hρ proper positive (fun n => surj.iterate n)
    (fun n x => iterate_succ_apply' P.f n x) H.covers H.ext
    (by
      intro p hp h
      apply aper p hp
      intro x
      symm
      apply H.ext
      intro t a ha
      simpa only [add_sub_cancel_right] using (h x t a ha).moved p)
  exact ⟨inj, surj⟩

/-- All levels act by genuine homeomorphisms of the original physical hull. -/
theorem recognizable_physical_hull (hv : S.Physical v) (hρ : 1 < S.ρ)
    (prim : Primitive S.σ) (proper : ProperEnds S.σ)
    (positive : ∀ a b, b ∈ S.σ a)
    (nonintegral : ∀ z : ℤ, S.ρ ≠ (z : ℝ)) :
    ∃ P : S.Dilation v, ∀ n : ℕ, ∃ e : S.hull ≃ₜ S.hull,
      P.f^[n] = e ∧ ∀ t x, e (v t x) = v (S.ρ ^ n * t) (e x) := by
  let P : S.Dilation v := (exists_physical_dilation hv).some
  let H := physicalAtlas hv hρ prim
  refine ⟨P, fun n => ?_⟩
  exact P.recognize H (dilation_bijective P H hρ proper positive nonintegral) n

#print axioms no_global_period
#print axioms dilation_bijective
#print axioms recognizable_physical_hull

end LiuLiuMath.Pisot79.Recognizability
