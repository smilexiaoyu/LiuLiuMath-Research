/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

Finite sets of actual interval occurrences fit into legal words, with
their original real coordinates.  Independent legal words can then be
embedded at a common substitution level.
-/
import PhysicalMaps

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

def sequenceWindow (x : CoverSequence) (k : ℤ) (N : ℕ) : List CoverLetter :=
  List.ofFn fun i : Fin N => x.val (k + i.val)

@[simp] theorem sequenceWindow_length (x : CoverSequence) (k : ℤ) (N : ℕ) :
    (sequenceWindow x k N).length = N := List.length_ofFn

theorem sequenceWindow_spells (x : CoverSequence) (k : ℤ) (N : ℕ) :
    Spells x.val k (sequenceWindow x k N) := by
  intro i hi
  simp [sequenceWindow]

theorem sequenceWindow_take (x : CoverSequence) (k : ℤ) (N m : ℕ) (hm : m ≤ N) :
    (sequenceWindow x k N).take m = sequenceWindow x k m := by
  apply List.ext_getElem
  · simp [Nat.min_eq_left hm]
  · intro i hi hj
    simp [sequenceWindow]

theorem sequenceWindow_total (x : CoverSequence) (k : ℤ) (N : ℕ) :
    total cover.ℓ (sequenceWindow x k N) =
      VTile.cumulative cover x (k + N) - VTile.cumulative cover x k := by
  induction N generalizing k with
  | zero => simp [sequenceWindow,total]
  | succ n ih =>
    have he : sequenceWindow x k (n+1) = x.val k :: sequenceWindow x (k+1) n := by
      unfold sequenceWindow
      rw [List.ofFn_succ]
      congr 1
      · simp
      · apply congrArg List.ofFn
        funext i
        apply congrArg x.val
        simp only [Fin.val_succ,Nat.cast_add,Nat.cast_one]
        omega
    rw [he,total,ih,VTile.cumulative_succ]
    rw [show k+1+(n:ℤ) = k+(n+1:ℕ) by omega]
    ring

/-- A finite collection of actual anchors lies in one contiguous legal word. -/
theorem finite_interval_word (x : X) (F : Set (CoverLetter × ℝ))
    (hF : F.Finite) (hocc : ∀ t ∈ F, OccX x t.2 t.1) :
    ∃ w : List CoverLetter, ∃ u : ℝ, Legal coverRule w ∧
      ∀ t ∈ F, ∃ l r : List CoverLetter,
        w = l ++ t.1 :: r ∧ t.2 = u + total cover.ℓ l := by
  classical
  obtain ⟨z,s,rfl⟩ := arc_surjective (symbolic cover.σ).shift cover.physicalRoof x
  let d := s.val * cover.ℓ (z.val 0)
  have index_exists (t : F) : ∃ n : ℤ,
      t.val.2 + d = VTile.cumulative cover z n ∧ z.val n = t.val.1 := by
    apply (VTile.at_origin_iff flowX_physical z _ _).mp
    apply (OccX.flow_iff (cover.origin z) d t.val.2 t.val.1).mp
    rw [show flowX d (cover.origin z) =
      arc (symbolic cover.σ).shift cover.physicalRoof z s from flowX_physical z s]
    exact hocc t.val t.property
  choose index hindex htype using index_exists
  letI : Fintype F := hF.fintype
  obtain ⟨N,hN⟩ := Finite.bddAbove_range (fun t : F => (index t).natAbs)
  let w := sequenceWindow z (-(N:ℤ)) (2*N+1)
  refine ⟨w,VTile.cumulative cover z (-(N:ℤ)) - d,
    z.property _ _ (sequenceWindow_spells z (-(N:ℤ)) (2*N+1)),?_⟩
  intro t ht
  let a : F := ⟨t,ht⟩
  let m := (index a + N).toNat
  have hb : (index a).natAbs ≤ N := hN (mem_range_self a)
  have hm : m < w.length := by simp only [w,sequenceWindow_length]; unfold m; omega
  have he : -(N:ℤ) + m = index a := by unfold m; omega
  have hw : w[m] = t.1 := by
    simp only [w,sequenceWindow,List.getElem_ofFn]
    rw [he]
    exact htype a
  refine ⟨w.take m,w.drop (m+1),?_,?_⟩
  · rw [← hw, List.getElem_cons_drop]
    exact (List.take_append_drop m w).symm
  · have htotal : total cover.ℓ (w.take m) =
        VTile.cumulative cover z (index a) - VTile.cumulative cover z (-(N:ℤ)) := by
      rw [show w.take m = sequenceWindow z (-(N:ℤ)) m from
        sequenceWindow_take z (-(N:ℤ)) (2*N+1) m (by simpa [w] using hm.le),
        sequenceWindow_total, he]
    rw [htotal]
    have hh := hindex a
    change t.2 + d = _ at hh
    linarith

theorem cover_blocks_nonempty (n : ℕ) (a : CoverLetter) :
    blockWord coverRule n a ≠ [] :=
  (cover.lengthAction (A,1)).nonempty_block n a

theorem cover_primitive_later (m : ℕ) (a target : CoverLetter) :
    target ∈ blockWord coverRule (m+2) a := by
  obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil _ (cover_blocks_nonempty m a)
  rw [block_add]
  apply List.mem_flatMap.mpr
  refine ⟨c,hc,?_⟩
  change target ∈ (coverRule c).flatMap (blockWord coverRule 1)
  have h₁ : blockWord coverRule 1 = coverRule := by
    funext d
    simp [blockWord]
  rw [h₁]
  exact List.mem_flatMap.mpr
    ⟨(A,c.2*b),cover_rule_contains_A c,cover_A_contains_all (c.2*b) target⟩

private theorem block_infix (m n : ℕ) (a b : CoverLetter) (w l r : List CoverLetter)
    (hb : b ∈ blockWord coverRule m a)
    (hw : blockWord coverRule n b = l ++ w ++ r) :
    ∃ L R, blockWord coverRule (m+n) a = L ++ w ++ R := by
  obtain ⟨p,q,hp⟩ := List.append_of_mem hb
  refine ⟨p.flatMap (blockWord coverRule n) ++ l,
    r ++ q.flatMap (blockWord coverRule n),?_⟩
  rw [block_add,hp,List.flatMap_append,List.flatMap_cons,hw]
  simp only [List.append_assoc]

/-- No independent substitution depths are silently substituted for a common level. -/
theorem legal_words_common_level (w v : List CoverLetter)
    (hw : Legal coverRule w) (hv : Legal coverRule v) :
    ∃ N : ℕ, ∃ l r p q : List CoverLetter,
      blockWord coverRule N (A,1) = l ++ w ++ r ∧
      blockWord coverRule N (A,1) = p ++ v ++ q := by
  obtain ⟨n,a,l,r,hl⟩ := hw
  obtain ⟨m,b,p,q,hp⟩ := hv
  obtain ⟨L,R,hL⟩ := block_infix (m+2) n (A,1) a w l r
    (cover_primitive_later m (A,1) a) hl
  obtain ⟨P,Q,hP⟩ := block_infix (n+2) m (A,1) b v p q
    (cover_primitive_later n (A,1) b) hp
  refine ⟨n+m+2,L,R,P,Q,?_,?_⟩
  · simpa only [show m+2+n = n+m+2 by omega] using hL
  · simpa only [show n+2+m = n+m+2 by omega] using hP

#print axioms finite_interval_word
#print axioms legal_words_common_level

end Pisot79.Native
