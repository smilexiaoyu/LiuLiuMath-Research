/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

A compact finite union of parent cylinders is homeomorphic to the native
symbolic transversal.  This is the clopen recognizability statement used
both for the Čech calculation and for symbolic unique ergodicity.
-/
import PhysicalTower
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
set_option autoImplicit false

open LiuLiuMath.CRC LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open LiuLiuMath.CRC.RealSubstitution.VFlow
open Set Function Topology

namespace Pisot79.CechBridge.PhysicalTower

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

abbrev ParentCylinder (a : A) := {x : Subshift S.σ // x.val 0 = a}

instance cylinder_compact (a : A) : CompactSpace (ParentCylinder (S := S) a) := by
  apply (isCompact_iff_compactSpace
    (s := {x : Subshift S.σ | x.val 0 = a})).mp
  exact (isClosed_eq (coord 0) continuous_const).isCompact

/-- Each summand is a clopen parent-letter cylinder at one child position. -/
abbrev Tower (n : ℕ) := Σ a : A, Σ i : Fin (blockWord S.σ n a).length,
  ParentCylinder (S := S) a

instance tower_compact (n : ℕ) : CompactSpace (Tower (S := S) n) := by
  dsimp [Tower]
  infer_instance

variable (hv : S.Physical v) (P : S.Dilation v)

def towerMap (n : ℕ) (z : Tower (S := S) n) : Subshift S.σ :=
  (symbolic S.σ).shift^[z.2.1.val] (symbolicInflation hv P n z.2.2.val)

theorem iterate_eq_translate (x : Subshift S.σ) (i : ℕ) :
    (symbolic S.σ).shift^[i] x = translate x i := by
  apply Subtype.ext
  funext j
  exact iterate_val x i j

theorem towerMap_continuous (n : ℕ) : Continuous (towerMap hv P n) := by
  apply continuous_sigma_iff.mpr
  intro a
  apply continuous_sigma_iff.mpr
  intro i
  have h : Continuous (fun x : ParentCylinder (S := S) a =>
      translate (symbolicInflation hv P n x.val) (i.val : ℤ)) :=
    (continuous_translate (i.val : ℤ)).comp
    ((symbolicInflation_continuous hv P n).comp continuous_subtype_val)
  simpa only [towerMap, iterate_eq_translate] using h

include hv in
theorem interior_origin_unique {x y : Subshift S.σ} {s t : ℝ}
    (hs : 0 ≤ s) (hs' : s < S.ℓ (x.val 0))
    (ht : 0 ≤ t) (ht' : t < S.ℓ (y.val 0))
    (he : v s (S.origin x) = v t (S.origin y)) : s = t ∧ x = y := by
  have hx := (VTile.at_zero v x).moved s
  have hy := (VTile.at_zero v y).moved t
  rw [← he] at hy
  simp only [zero_sub] at hx hy
  have hu := VTile.unique hv hx hy (t := 0)
    ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
  have hst : s = t := by linarith [hu.1]
  refine ⟨hst, ?_⟩
  subst t
  apply VTile.origin_injective S
  have hh := congrArg (v (-s)) he
  simpa only [← v.map_add, neg_add_cancel, v.map_zero_apply] using hh

theorem towerMap_injective (hP : Function.Injective P.f) (n : ℕ) :
    Function.Injective (towerMap hv P n) := by
  rintro ⟨a, i, x⟩ ⟨b, j, y⟩ he
  let wi := blockWord S.σ n a
  let wj := blockWord S.σ n b
  let si := cutLength S.ℓ wi i.val / S.ρ ^ n
  let sj := cutLength S.ℓ wj j.val / S.ρ ^ n
  have hrho : 0 < S.ρ ^ n := pow_pos S.positive n
  have hxi : i.val < (blockWord S.σ n (x.val.val 0)).length := by
    simpa only [x.property] using i.isLt
  have hyj : j.val < (blockWord S.σ n (y.val.val 0)).length := by
    simpa only [y.property] using j.isLt
  have hsi : 0 ≤ si := div_nonneg (prefix_nonneg S.ℓ S.pos wi i.val) hrho.le
  have hsj : 0 ≤ sj := div_nonneg (prefix_nonneg S.ℓ S.pos wj j.val) hrho.le
  have hsi' : si < S.ℓ (x.val.val 0) := by
    apply (div_lt_iff₀ hrho).mpr
    have h := prefix_lt_total S.ℓ S.pos wi i.isLt
    simpa only [wi, physical_block, x.property, mul_comm] using h
  have hsj' : sj < S.ℓ (y.val.val 0) := by
    apply (div_lt_iff₀ hrho).mpr
    have h := prefix_lt_total S.ℓ S.pos wj j.isLt
    simpa only [wj, physical_block, y.property, mul_comm] using h
  have horigin := congrArg S.origin he
  change S.origin ((symbolic S.σ).shift^[i.val] (symbolicInflation hv P n x.val)) =
    S.origin ((symbolic S.σ).shift^[j.val] (symbolicInflation hv P n y.val)) at horigin
  rw [child_origin hv P n x.val i.val hxi.le,
    child_origin hv P n y.val j.val hyj.le, x.property, y.property] at horigin
  have hphase : v si (S.origin x.val) = v sj (S.origin y.val) := by
    apply hP.iterate n
    rw [P.iter_scale, P.iter_scale]
    simpa only [si, sj, mul_div_cancel₀ _ hrho.ne', wi, wj] using horigin
  obtain ⟨hst, hxy⟩ := interior_origin_unique hv hsi hsi' hsj hsj' hphase
  have hab : a = b := x.property.symm.trans
    ((congrArg (fun z : Subshift S.σ => z.val 0) hxy).trans y.property)
  subst b
  have hxy' : x = y := Subtype.ext hxy
  subst y
  have hpref : cutLength S.ℓ wi i.val = cutLength S.ℓ wi j.val := by
    exact (div_left_inj₀ hrho.ne').mp hst
  have hij : i = j := Fin.ext (prefix_injective S.ℓ S.pos wi i.isLt.le j.isLt.le hpref)
  subst j
  rfl

theorem towerMap_surjective (hP : Function.Surjective P.f) (n : ℕ) :
    Function.Surjective (towerMap hv P n) := by
  intro z
  obtain ⟨p, hp⟩ := hP.iterate n (S.origin z)
  obtain ⟨u, a, hu, hu0, hu1⟩ := VTile.center hv p
  obtain ⟨x, hx, hxa⟩ := hu
  have hscale : S.origin (symbolicInflation hv P n x) =
      v (S.ρ ^ n * u) (S.origin z) := by
    rw [symbolicInflation_origin, ← hx, P.iter_scale, hp]
  let w := blockWord S.σ n a
  let t := -(S.ρ ^ n * u)
  have hrho : 0 < S.ρ ^ n := pow_pos S.positive n
  have ht : 0 ≤ t := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hrho.le hu0)
  have ht' : t < total S.ℓ w := by
    rw [physical_block S a n]
    dsimp only [t]
    nlinarith [mul_pos hrho hu1]
  obtain ⟨i, hi, hi'⟩ := locate S.ℓ S.pos w ht ht'
  have hread := P.iter_read n (VTile.at_zero v x)
  simp only [mul_zero, hxa] at hread
  have hchild : S.At v (P.f^[n] (S.origin x))
      (cutLength S.ℓ w i.val) (w[i.val]) := by
    have h := hread (w.take i.val) (w.drop (i.val + 1)) (w[i.val])
      (split_at w i.val i.isLt)
    simpa only [zero_add, cutLength] using h
  have horigin : S.origin z = v t (P.f^[n] (S.origin x)) := by
    rw [← symbolicInflation_origin hv P n x, hscale, ← v.map_add]
    simp [t]
  have hm := hchild.moved t
  rw [← horigin] at hm
  have huq := VTile.unique hv hm (VTile.at_zero v z) (t := 0)
    ⟨by linarith, by linarith⟩ ⟨le_rfl, by simpa using S.pos (z.val 0)⟩
  have hcut : cutLength S.ℓ w i.val = t := by linarith [huq.1]
  refine ⟨⟨a, i, ⟨x, hxa⟩⟩, ?_⟩
  apply VTile.origin_injective S
  change S.origin ((symbolic S.σ).shift^[i.val] (symbolicInflation hv P n x)) =
    S.origin z
  rw [child_origin hv P n x i.val (by simpa only [hxa] using i.isLt.le), hxa]
  rw [show cutLength S.ℓ (blockWord S.σ n a) i.val = t from hcut]
  exact horigin.symm

/-- A genuine finite clopen tower, with no recognizability hypothesis on
symbolic sequences.  Recognizability follows from the physical bijection. -/
def towerHomeomorph (hP : Function.Bijective P.f) (n : ℕ) :
    Tower (S := S) n ≃ₜ Subshift S.σ :=
  Continuous.homeoOfEquivCompactToT2
    (show Continuous (Equiv.ofBijective (towerMap hv P n)
      ⟨towerMap_injective hv P hP.1 n, towerMap_surjective hv P hP.2 n⟩) from
      towerMap_continuous hv P n)

/-- Unique centered symbolic desubstitution for every actual substitution
power.  This statement does not depend on any choice of local collars. -/
theorem centered_desubstitution (hP : Function.Bijective P.f)
    (n : ℕ) (z : Subshift S.σ) :
    ∃ x : Subshift S.σ, ∃ i : ℕ,
      i < (blockWord S.σ n (x.val 0)).length ∧
      (symbolic S.σ).shift^[i] (symbolicInflation hv P n x) = z ∧
      ∀ (y : Subshift S.σ) (j : ℕ),
        j < (blockWord S.σ n (y.val 0)).length →
        (symbolic S.σ).shift^[j] (symbolicInflation hv P n y) = z →
        y = x ∧ j = i := by
  obtain ⟨⟨a, i, x⟩, hx⟩ := towerMap_surjective hv P hP.2 n z
  refine ⟨x.val, i.val, ?_, hx, ?_⟩
  · simpa only [x.property] using i.isLt
  · intro y j hj hy
    let q : Tower (S := S) n := ⟨y.val 0, ⟨j, hj⟩, ⟨y, rfl⟩⟩
    have he : q = ⟨a, i, x⟩ :=
      towerMap_injective hv P hP.1 n (hy.trans hx.symm)
    exact ⟨congrArg (fun p : Tower (S := S) n => p.2.2.val) he,
      congrArg (fun p : Tower (S := S) n => p.2.1.val) he⟩

#print axioms towerHomeomorph
#print axioms centered_desubstitution

end Pisot79.CechBridge.PhysicalTower
