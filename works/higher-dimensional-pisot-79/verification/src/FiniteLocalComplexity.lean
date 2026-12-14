/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Finite local complexity, rather than just local finiteness.  At each
radius there are only finitely many actual marked patches after moving
one of their tile anchors to the origin.  All lengths and translations
are the original Euclidean ones.
-/
import NativeTopology

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open LiuLiuMath.CRC
open LiuLiuMath.CRC.Suspension
open Set

def windowPatch (R : ℝ) (T : RectanglePatch) : RectanglePatch :=
  {d | d ∈ T ∧ ‖d.2‖ ≤ R}

def originPair (p : CoverSequence × CoverSequence) : X × X :=
  (cover.origin p.1,cover.origin p.2)

theorem origin_windows_equal (N : ℕ) (R : ℝ) (hN : R + phi < N)
    (p q : CoverSequence × CoverSequence)
    (hx : WindowAgree N p.1 q.1) (hy : WindowAgree N p.2 q.2) :
    windowPatch R (rectanglePatch (originPair p)) =
      windowPatch R (rectanglePatch (originPair q)) := by
  have ha := agree_from_windows N ((p.1,0),(p.2,0)) ((q.1,0),(q.2,0)) hx hy R hN
  have hz : heightDifference ((p.1,0),(p.2,0)) ((q.1,0),(q.2,0)) = 0 := by
    ext <;> simp [heightDifference,physicalHeight]
  rw [hz] at ha
  have he : Agree (rectanglePatch (originPair p)) (rectanglePatch (originPair q)) R := by
    simpa [nativeMap,arcProduct,physicalArc,
      shiftPatch,originPair,RealSubstitution.origin] using ha
  ext d
  exact and_congr_left fun hd => he d.1 d.2 hd

theorem finite_origin_windows (R : ℝ) :
    (Set.range fun p : CoverSequence × CoverSequence =>
      windowPatch R (rectanglePatch (originPair p))).Finite := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt (R+phi)
  let K := (Set.Icc (-(N:ℤ)) N → CoverLetter) ×
    (Set.Icc (-(N:ℤ)) N → CoverLetter)
  let key (p : CoverSequence × CoverSequence) : K :=
    ((fun i => p.1.val i.val),(fun i => p.2.val i.val))
  let x₀ : CoverSequence :=
    (arc_surjective (symbolic cover.σ).shift cover.physicalRoof (Classical.arbitrary X)).choose
  let repr (k : K) : CoverSequence × CoverSequence :=
    if h : ∃ p, key p = k then h.choose else (x₀,x₀)
  let pattern (p : CoverSequence × CoverSequence) :=
    windowPatch R (rectanglePatch (originPair p))
  apply (Set.finite_range (fun k : K => pattern (repr k))).subset
  rintro P ⟨p,rfl⟩
  refine ⟨key p,?_⟩
  have hk : key (repr (key p)) = key p := by
    simp only [repr,dif_pos (show ∃ q, key q = key p from ⟨p,rfl⟩)]
    exact (show ∃ q, key q = key p from ⟨p,rfl⟩).choose_spec
  apply origin_windows_equal N R hN
  · intro i hl hr
    exact congrFun (congrArg Prod.fst hk) ⟨i,hl,hr⟩
  · intro i hl hr
    exact congrFun (congrArg Prod.snd hk) ⟨i,hl,hr⟩

/-- All complete windows centered at an actual tile anchor. -/
def anchoredWindows (R : ℝ) : Set RectanglePatch :=
  {P | ∃ T : Omega, ∃ a ∈ T.val,
    P = windowPatch R (shiftPatch a.2 T.val)}

theorem anchored_window_is_origin_window (R : ℝ) (P : RectanglePatch)
    (hP : P ∈ anchoredWindows R) :
    P ∈ Set.range fun p : CoverSequence × CoverSequence =>
      windowPatch R (rectanglePatch (originPair p)) := by
  obtain ⟨T,⟨⟨i,j,r⟩,⟨u,v⟩⟩,ha,rfl⟩ := hP
  obtain ⟨p,rfl⟩ := nativeMap_surjective T
  obtain ⟨g,h,hg,hh,hr⟩ := ha
  obtain ⟨x,hx,_⟩ := hg
  obtain ⟨y,hy,_⟩ := hh
  refine ⟨(x,y),?_⟩
  change windowPatch R (rectanglePatch (cover.origin x,cover.origin y)) =
    windowPatch R (shiftPatch (u,v) (rectanglePatch p))
  rw [shift_rectanglePatch,hx,hy]

theorem anchoredWindows_finite (R : ℝ) : (anchoredWindows R).Finite :=
  (finite_origin_windows R).subset (anchored_window_is_origin_window R)

theorem anchoredWindow_finite (R : ℝ) (P : RectanglePatch)
    (hP : P ∈ anchoredWindows R) : P.Finite := by
  obtain ⟨T,a,ha,rfl⟩ := hP
  exact finite_native_window (a.2 +ᵥ T) R

/-- Arbitrary subpatches whose anchors lie within R of a chosen tile
anchor, normalized by one common physical translation. -/
def anchoredPatches (R : ℝ) : Set RectanglePatch :=
  {P | ∃ T : Omega, ∃ a ∈ T.val,
    P ⊆ shiftPatch a.2 T.val ∧ ∀ d ∈ P, ‖d.2‖ ≤ R}

/-- The original legal rectangle hull has finite local complexity.
This says finitely many normalized patterns, not merely finitely many
tiles in a bounded window of one individual tiling. -/
theorem finite_local_complexity (R : ℝ) : (anchoredPatches R).Finite := by
  have hu : (⋃₀ anchoredWindows R).Finite :=
    (anchoredWindows_finite R).sUnion (anchoredWindow_finite R)
  apply hu.powerset.subset
  rintro P ⟨T,a,ha,hsub,hR⟩ d hd
  exact Set.mem_sUnion.mpr ⟨windowPatch R (shiftPatch a.2 T.val),
    ⟨T,a,ha,rfl⟩,⟨hsub hd,hR d hd⟩⟩

#print axioms finite_local_complexity

end Pisot79.Native
