/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Exact finite-window control for the original positive Euclidean lengths.
This is the local-matching bridge, including all normalized seam heights.
-/
import Rectangularization

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open Pisot79.Rule.Letter
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open LiuLiuMath.CRC.RealSubstitution
open Set Filter Topology

theorem phi_gt_one : 1 < phi := by
  have hs := sqrt_five_square
  have hn := Real.sqrt_nonneg (5 : ℝ)
  have h : 1 < Real.sqrt (5 : ℝ) := by nlinarith
  dsimp [phi]
  linarith

theorem cover_length_bounds (a : CoverLetter) : 1 ≤ cover.ℓ a ∧ cover.ℓ a ≤ phi := by
  rcases a with ⟨i,g⟩
  cases i
  · exact ⟨phi_gt_one.le,le_rfl⟩
  · exact ⟨le_rfl,phi_gt_one.le⟩

def physicalHeight (p : CoverSequence × unitInterval) : ℝ :=
  p.2.val * cover.ℓ (p.1.val 0)

theorem physicalHeight_bounds (p : CoverSequence × unitInterval) :
    0 ≤ physicalHeight p ∧ physicalHeight p ≤ phi := by
  refine ⟨mul_nonneg p.2.property.1 (cover.pos _).le,?_⟩
  exact (mul_le_of_le_one_left (cover.pos _).le p.2.property.2).trans
    (cover_length_bounds _).2

theorem continuous_physicalHeight : Continuous physicalHeight :=
  (continuous_subtype_val.comp continuous_snd).mul
    (cover.physicalRoof.cont.comp continuous_fst)

def physicalArc (p : CoverSequence × unitInterval) : X :=
  arc (symbolic cover.σ).shift cover.physicalRoof p.1 p.2

theorem continuous_physicalArc : Continuous physicalArc := continuous_arc _ _

theorem occurrence_arc_iff (p : CoverSequence × unitInterval) (u : ℝ) (a : CoverLetter) :
    OccX (physicalArc p) u a ↔ ∃ n : ℤ,
      u + physicalHeight p = VTile.cumulative cover p.1 n ∧ p.1.val n = a := by
  have h : physicalArc p = flowX (physicalHeight p) (cover.origin p.1) :=
    (flowX_physical p.1 p.2).symm
  rw [h, OccX.flow_iff]
  exact VTile.at_origin_iff flowX_physical p.1 _ _

theorem cumulative_abs_bound (x : CoverSequence) (n : ℤ) :
    |(n:ℝ)| ≤ |VTile.cumulative cover x n| := by
  have hm : Monotone (fun k : ℤ => VTile.cumulative cover x k - (k:ℝ)) := by
    apply monotone_int_of_le_succ
    intro k
    rw [VTile.cumulative_succ,Int.cast_add,Int.cast_one]
    linarith [(cover_length_bounds (x.val k)).1]
  rcases le_total 0 n with hn | hn
  · have he := hm hn
    simp only [VTile.cumulative_zero,Int.cast_zero,sub_zero] at he
    have hn' : (0:ℝ) ≤ n := by exact_mod_cast hn
    rw [abs_of_nonneg hn',abs_of_nonneg (by linarith : 0 ≤ VTile.cumulative cover x n)]
    linarith
  · have he := hm hn
    simp only [VTile.cumulative_zero,Int.cast_zero,sub_zero] at he
    have hn' : (n:ℝ) ≤ 0 := by exact_mod_cast hn
    rw [abs_of_nonpos hn',abs_of_nonpos (by linarith : VTile.cumulative cover x n ≤ 0)]
    linarith

def WindowAgree (N : ℕ) (x y : CoverSequence) : Prop :=
  ∀ n : ℤ, -(N:ℤ) ≤ n → n ≤ N → x.val n = y.val n

theorem cumulative_eq_window (N : ℕ) (x y : CoverSequence) (h : WindowAgree N x y)
    (n : ℤ) (hn : -(N:ℤ) ≤ n ∧ n ≤ N) :
    VTile.cumulative cover x n = VTile.cumulative cover y n := by
  revert hn
  induction n using Int.induction_on with
  | zero => intro _; rw [VTile.cumulative_zero,VTile.cumulative_zero]
  | succ n ih =>
    intro hn
    rw [VTile.cumulative_succ,VTile.cumulative_succ,ih ⟨by omega,by omega⟩,
      h n (by omega) (by omega)]
  | pred n ih =>
    intro hn
    rw [VTile.cumulative_pred,VTile.cumulative_pred,ih ⟨by omega,by omega⟩,
      h (-(n:ℤ)-1) (by omega) (by omega)]

theorem index_in_window (N : ℕ) (p : CoverSequence × unitInterval) (y : CoverSequence)
    (R u : ℝ) (hN : R + phi < N) (hu : |u| ≤ R) (n : ℤ)
    (he : VTile.cumulative cover y n = u + physicalHeight p) :
    -(N:ℤ) ≤ n ∧ n ≤ N := by
  have hn := cumulative_abs_bound y n
  rw [he] at hn
  have hp := physicalHeight_bounds p
  have htriangle : |u + physicalHeight p| ≤ |u| + |physicalHeight p| := by
    simpa only [Real.norm_eq_abs] using norm_add_le u (physicalHeight p)
  have ht : |(n:ℝ)| < N :=
    lt_of_le_of_lt (hn.trans (htriangle.trans (by rw [abs_of_nonneg hp.1]; linarith))) hN
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ht
  have hi₁ : -(N:ℤ) < n := by exact_mod_cast h₁
  have hi₂ : n < (N:ℤ) := by exact_mod_cast h₂
  exact ⟨hi₁.le,hi₂.le⟩

theorem occurrence_agrees (N : ℕ) (p q : CoverSequence × unitInterval)
    (h : WindowAgree N p.1 q.1) (R u : ℝ) (hN : R + phi < N) (hu : |u| ≤ R)
    (a : CoverLetter) :
    OccX (physicalArc p) u a ↔
      OccX (physicalArc q) (u + (physicalHeight p - physicalHeight q)) a := by
  rw [occurrence_arc_iff,occurrence_arc_iff]
  constructor
  · rintro ⟨n,hn,ha⟩
    have hb := index_in_window N p p.1 R u hN hu n hn.symm
    refine ⟨n,?_,?_⟩
    · rw [← cumulative_eq_window N p.1 q.1 h n hb]
      linarith
    · rw [← h n hb.1 hb.2]
      exact ha
  · rintro ⟨n,hn,ha⟩
    have he : VTile.cumulative cover q.1 n = u + physicalHeight p := by linarith
    have hb := index_in_window N p q.1 R u hN hu n he
    refine ⟨n,?_,?_⟩
    · rw [cumulative_eq_window N p.1 q.1 h n hb]
      exact he.symm
    · rw [h n hb.1 hb.2]
      exact ha

theorem windowAgree_isOpen (N : ℕ) (x : CoverSequence) :
    IsOpen {y : CoverSequence | WindowAgree N x y} := by
  have he : {y : CoverSequence | WindowAgree N x y} =
      ⋂ n : Set.Icc (-(N:ℤ)) N, {y : CoverSequence | y.val n.val = x.val n.val} := by
    ext y
    simp only [mem_iInter,mem_setOf_eq,WindowAgree]
    constructor
    · intro h n
      exact (h n.val n.property.1 n.property.2).symm
    · intro h n hl hr
      exact (h ⟨n,hl,hr⟩).symm
  rw [he]
  apply isOpen_iInter_of_finite
  intro n
  exact (isOpen_discrete ({x.val n.val} : Set CoverLetter)).preimage (coord n.val)

theorem interval_occurrences_finite (x : X) (R : ℝ) :
    {t : CoverLetter × ℝ | OccX x t.2 t.1 ∧ |t.2| ≤ R}.Finite := by
  obtain ⟨z,s,rfl⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  obtain ⟨N,hN⟩ := exists_nat_gt (R + phi)
  let p : CoverSequence × unitInterval := (z,s)
  let f (n : ℤ) : CoverLetter × ℝ :=
    (z.val n,VTile.cumulative cover z n - physicalHeight p)
  apply ((Set.finite_Icc (-(N:ℤ)) N).image f).subset
  rintro ⟨a,u⟩ ⟨hu,hR⟩
  obtain ⟨n,hn,ha⟩ := (occurrence_arc_iff p u a).mp hu
  have hb := index_in_window N p z R u hN hR n hn.symm
  refine ⟨n,hb,?_⟩
  apply Prod.ext ha
  change VTile.cumulative cover z n - physicalHeight p = u
  linarith

theorem rectanglePatch_finite_window (p : X × X) (R : ℝ) :
    {t ∈ rectanglePatch p | ‖t.2‖ ≤ R}.Finite := by
  let F := {t : CoverLetter × ℝ | OccX p.1 t.2 t.1 ∧ |t.2| ≤ R}
  let H := {t : CoverLetter × ℝ | OccX p.2 t.2 t.1 ∧ |t.2| ≤ R}
  let f (t : (CoverLetter × ℝ) × (CoverLetter × ℝ)) : RectangleTile :=
    ((t.1.1.1,t.2.1.1,relative t.1.1.2 t.2.1.2),(t.1.2,t.2.2))
  apply (((interval_occurrences_finite p.1 R).prod
    (interval_occurrences_finite p.2 R)).image f).subset
  rintro ⟨⟨i,j,r⟩,⟨u,v⟩⟩ ⟨⟨g,h,hg,hh,he⟩,hn⟩
  refine ⟨(((i,g),u),((j,h),v)),⟨⟨hg,?_⟩,⟨hh,?_⟩⟩,?_⟩
  · exact (norm_fst_le (u,v)).trans hn
  · exact (norm_snd_le (u,v)).trans hn
  · change ((i,j,relative g h),(u,v)) = ((i,j,r),(u,v))
    rw [he]

#print axioms occurrence_agrees
#print axioms windowAgree_isOpen

end Pisot79.Native
