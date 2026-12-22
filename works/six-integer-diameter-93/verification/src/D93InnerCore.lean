/- SPDX-License-Identifier: Apache-2.0 -/
import Source97Core

set_option maxRecDepth 1000000
set_option maxHeartbeats 0

namespace SixIntegers.D93Inner
open SixIntegers.Source97 (pre value letters value_allowed prefix_succ defect)

/- Z[j] counts jumps at or before j. A regular cut uses 0 ≤ j ≤ 240. -/
def Z : Array Int := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 4, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 8, 8, 8, 8, 8, 9, 9, 9, 9, 9, 9, 9, 9, 9, 10, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12, 13, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 14, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 17, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18]
def high (j : Nat) : Int := (j : Int) - Z[j]!
def low (j : Nat) : Int := 42 - Z[240-j]!

def row (a : Int) (b t : Nat) : Int :=
  (b : Int) + min (3 * high (16*b+t)) (18*a + 1 + 3 * low (16*b+t))

def regular (i t : Nat) : Int :=
  18 * pre (i/15) + 141 * ((i/15 : Nat) : Int) + row (value (i/15)) (i%15) t

def innerPrefix (i t : Nat) : Int :=
  if t=17 then regular (i+1) 0 else regular i t

def Small (x : Int) : Prop := x=0 ∨ x=1 ∨ x=3
instance (x : Int) : Decidable (Small x) := by
  unfold Small
  infer_instance

/- A selector determines both the residue modulo 3 and the source index. -/
def track (e : Fin 2) (i t : Nat) : Int :=
  if e.val=0 then high (16*(i%15)+t) else low (16*(i%15)+t)

def Active (e : Fin 2) (i t : Nat) : Prop :=
  (e.val=0 ∧ 16*(i%15)+t ≤ 213) ∨ (e.val=1 ∧ 27 ≤ 16*(i%15)+t)

instance (e : Fin 2) (i t : Nat) : Decidable (Active e i t) := by
  unfold Active
  infer_instance

def purePrefix (e : Fin 2) (i t : Nat) : Int :=
  (i : Int) + 18 * pre (i/15+e.val) + 126 * ((i/15 : Nat) : Int) +
    3 * track e i t + (e.val : Int)

private def OnTracks (a : Int) (b t : Nat) : Prop :=
  (row a b t = (b : Int) + 3 * high (16*b+t) ∧ 16*b+t ≤ 213) ∨
  (row a b t = (b : Int) + (18*a+1+3*low (16*b+t)) ∧ 27 ≤ 16*b+t)

private instance (a : Int) (b t : Nat) : Decidable (OnTracks a b t) := by
  unfold OnTracks
  infer_instance

private theorem row_tracks_0 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 0 t.val := by decide +kernel
private theorem row_tracks_1 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 1 t.val := by decide +kernel
private theorem row_tracks_2 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 2 t.val := by decide +kernel
private theorem row_tracks_3 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 3 t.val := by decide +kernel
private theorem row_tracks_4 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 4 t.val := by decide +kernel
private theorem row_tracks_5 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 5 t.val := by decide +kernel
private theorem row_tracks_6 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 6 t.val := by decide +kernel
private theorem row_tracks_7 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 7 t.val := by decide +kernel
private theorem row_tracks_8 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 8 t.val := by decide +kernel
private theorem row_tracks_9 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 9 t.val := by decide +kernel
private theorem row_tracks_10 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 10 t.val := by decide +kernel
private theorem row_tracks_11 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 11 t.val := by decide +kernel
private theorem row_tracks_12 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 12 t.val := by decide +kernel
private theorem row_tracks_13 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 13 t.val := by decide +kernel
private theorem row_tracks_14 : ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) 14 t.val := by decide +kernel
private theorem row_tracks : ∀ b : Fin 15, ∀ a : Fin 27, ∀ t : Fin 17, OnTracks (letters a) b.val t.val := by
  intro ⟨b, hb⟩
  match b with
  | 0 => exact row_tracks_0
  | 1 => exact row_tracks_1
  | 2 => exact row_tracks_2
  | 3 => exact row_tracks_3
  | 4 => exact row_tracks_4
  | 5 => exact row_tracks_5
  | 6 => exact row_tracks_6
  | 7 => exact row_tracks_7
  | 8 => exact row_tracks_8
  | 9 => exact row_tracks_9
  | 10 => exact row_tracks_10
  | 11 => exact row_tracks_11
  | 12 => exact row_tracks_12
  | 13 => exact row_tracks_13
  | 14 => exact row_tracks_14
  | n+15 => omega

private theorem regular_tracks (i t : Nat) (ht : t < 17) :
    ∃ e : Fin 2, regular i t = purePrefix e i t ∧ Active e i t := by
  obtain ⟨a, ha⟩ := value_allowed (i/15)
  have hb : i%15 < 15 := Nat.mod_lt _ (by decide)
  have H : OnTracks (letters a) (i%15) t := row_tracks ⟨i%15,hb⟩ a ⟨t,ht⟩
  rw [← ha] at H
  unfold OnTracks at H
  obtain ⟨hr,hj⟩ | ⟨hr,hj⟩ := H
  · refine ⟨0, ?_, Or.inl ⟨rfl,hj⟩⟩
    change 18*pre (i/15) + 141*((i/15 : Nat) : Int) + row (value (i/15)) (i%15) t =
      (i : Int) + 18*pre (i/15) + 126*((i/15 : Nat) : Int) + 3*high (16*(i%15)+t) + 0
    omega
  · refine ⟨1, ?_, Or.inr ⟨rfl,hj⟩⟩
    change 18*pre (i/15) + 141*((i/15 : Nat) : Int) + row (value (i/15)) (i%15) t =
      (i : Int) + 18*pre (i/15+1) + 126*((i/15 : Nat) : Int) + 3*low (16*(i%15)+t) + 1
    rw [prefix_succ]
    omega

/- Only progressions entirely within one active domain need certification. -/
private def Phase (e : Fin 2) (i h t : Nat) : Prop :=
  Active e i t → Active e (i+h) t → Active e (i+2*h) t →
    (track e i t - 2*track e (i+h) t + track e (i+2*h) t)%6 ≠ 0

private instance (e : Fin 2) (i h t : Nat) : Decidable (Phase e i h t) := by
  unfold Phase
  infer_instance

private theorem phase_0_0 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 0 := by decide +kernel
private theorem phase_0_1 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 1 := by decide +kernel
private theorem phase_0_2 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 2 := by decide +kernel
private theorem phase_0_3 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 3 := by decide +kernel
private theorem phase_0_4 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 4 := by decide +kernel
private theorem phase_0_5 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 5 := by decide +kernel
private theorem phase_0_6 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 6 := by decide +kernel
private theorem phase_0_7 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 7 := by decide +kernel
private theorem phase_0_8 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 8 := by decide +kernel
private theorem phase_0_9 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 9 := by decide +kernel
private theorem phase_0_10 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 10 := by decide +kernel
private theorem phase_0_11 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 11 := by decide +kernel
private theorem phase_0_12 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 12 := by decide +kernel
private theorem phase_0_13 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 13 := by decide +kernel
private theorem phase_0_14 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 14 := by decide +kernel
private theorem phase_0_15 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 15 := by decide +kernel
private theorem phase_0_16 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) 16 := by decide +kernel
private theorem phase_0 : ∀ t : Fin 17, ∀ i : Fin 15, ∀ h : Fin 14, Phase 0 i.val (h.val+1) t.val := by
  intro ⟨t, ht⟩
  match t with
  | 0 => exact phase_0_0
  | 1 => exact phase_0_1
  | 2 => exact phase_0_2
  | 3 => exact phase_0_3
  | 4 => exact phase_0_4
  | 5 => exact phase_0_5
  | 6 => exact phase_0_6
  | 7 => exact phase_0_7
  | 8 => exact phase_0_8
  | 9 => exact phase_0_9
  | 10 => exact phase_0_10
  | 11 => exact phase_0_11
  | 12 => exact phase_0_12
  | 13 => exact phase_0_13
  | 14 => exact phase_0_14
  | 15 => exact phase_0_15
  | 16 => exact phase_0_16
  | n+17 => omega
private theorem phase_1_0 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 0 := by decide +kernel
private theorem phase_1_1 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 1 := by decide +kernel
private theorem phase_1_2 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 2 := by decide +kernel
private theorem phase_1_3 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 3 := by decide +kernel
private theorem phase_1_4 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 4 := by decide +kernel
private theorem phase_1_5 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 5 := by decide +kernel
private theorem phase_1_6 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 6 := by decide +kernel
private theorem phase_1_7 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 7 := by decide +kernel
private theorem phase_1_8 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 8 := by decide +kernel
private theorem phase_1_9 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 9 := by decide +kernel
private theorem phase_1_10 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 10 := by decide +kernel
private theorem phase_1_11 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 11 := by decide +kernel
private theorem phase_1_12 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 12 := by decide +kernel
private theorem phase_1_13 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 13 := by decide +kernel
private theorem phase_1_14 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 14 := by decide +kernel
private theorem phase_1_15 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 15 := by decide +kernel
private theorem phase_1_16 : ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) 16 := by decide +kernel
private theorem phase_1 : ∀ t : Fin 17, ∀ i : Fin 15, ∀ h : Fin 14, Phase 1 i.val (h.val+1) t.val := by
  intro ⟨t, ht⟩
  match t with
  | 0 => exact phase_1_0
  | 1 => exact phase_1_1
  | 2 => exact phase_1_2
  | 3 => exact phase_1_3
  | 4 => exact phase_1_4
  | 5 => exact phase_1_5
  | 6 => exact phase_1_6
  | 7 => exact phase_1_7
  | 8 => exact phase_1_8
  | 9 => exact phase_1_9
  | 10 => exact phase_1_10
  | 11 => exact phase_1_11
  | 12 => exact phase_1_12
  | 13 => exact phase_1_13
  | 14 => exact phase_1_14
  | 15 => exact phase_1_15
  | 16 => exact phase_1_16
  | n+17 => omega

private theorem phase_cert : ∀ e : Fin 2, ∀ t : Fin 17,
    ∀ i : Fin 15, ∀ h : Fin 14, Phase e i.val (h.val+1) t.val := by
  intro ⟨e,he⟩
  match e with
  | 0 => exact phase_0
  | 1 => exact phase_1
  | n+2 => omega

private theorem rem_shift (n r : Nat) : (15*n+r)%15 = r%15 := by omega

private theorem phase_divisible (e : Fin 2) (i h t : Nat) (ht : t < 17)
    (a0 : Active e i t) (a1 : Active e (i+h) t) (a2 : Active e (i+2*h) t)
    (hd : (track e i t - 2*track e (i+h) t + track e (i+2*h) t)%6 = 0) :
    15 ∣ h := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : h%15 = 0
  · exact hz
  · have hi : i%15 < 15 := Nat.mod_lt _ (by decide)
    have hh : h%15 < 15 := Nat.mod_lt _ (by decide)
    have hp := phase_cert e ⟨t,ht⟩ ⟨i%15,hi⟩ ⟨h%15-1,by omega⟩
    change Phase e (i%15) (h%15-1+1) t at hp
    have he : h%15-1+1 = h%15 := by omega
    rw [he] at hp
    have M0 := rem_shift (i/15) (i%15)
    have M1 := rem_shift (i/15+h/15) (i%15+h%15)
    have M2 := rem_shift (i/15+2*(h/15)) (i%15+2*(h%15))
    rw [show 15*(i/15)+i%15 = i by omega] at M0
    rw [show 15*(i/15+h/15)+(i%15+h%15) = i+h by omega] at M1
    rw [show 15*(i/15+2*(h/15))+(i%15+2*(h%15)) = i+2*h by omega] at M2
    have hp' : Phase e i h t := by
      unfold Phase Active track at hp ⊢
      rw [← M0, ← M1, ← M2] at hp
      exact hp
    exact False.elim (hp' a0 a1 a2 hd)

/- The three bits must be equal because their second difference is divisible by 3. -/
private theorem same_selector : ∀ e f g : Fin 2,
    ((e.val : Int) - 2*(f.val : Int) + (g.val : Int))%3 = 0 →
    f=e ∧ g=e := by decide +kernel

private theorem regular_no_square (i h t : Nat) (hh : 0 < h) (ht : t < 17) :
    regular i t - 2*regular (i+h) t + regular (i+2*h) t ≠ 0 := by
  intro hs
  obtain ⟨e,p0,a0⟩ := regular_tracks i t ht
  obtain ⟨f,p1,a1⟩ := regular_tracks (i+h) t ht
  obtain ⟨g,p2,a2⟩ := regular_tracks (i+2*h) t ht
  rw [p0,p1,p2] at hs
  unfold purePrefix at hs
  obtain ⟨hf,hg⟩ := same_selector e f g (by omega)
  subst f
  subst g
  have hm : (track e i t - 2*track e (i+h) t + track e (i+2*h) t)%6 = 0 := by
    omega
  obtain ⟨k,hk⟩ := phase_divisible e i h t ht a0 a1 a2 hm
  have hk0 : 0 < k := by omega
  have M1 : (i+h)%15 = i%15 := by omega
  have M2 : (i+2*h)%15 = i%15 := by omega
  have T1 : track e (i+h) t = track e i t := by unfold track; rw [M1]
  have T2 : track e (i+2*h) t = track e i t := by unfold track; rw [M2]
  have Q1 : (i+h)/15+e.val = i/15+e.val+k := by omega
  have Q2 : (i+2*h)/15+e.val = i/15+e.val+2*k := by omega
  rw [T1,T2,Q1,Q2] at hs
  apply SixIntegers.Source97.no_square k hk0 (i/15+e.val)
  unfold defect
  omega

theorem no_square (i h t : Nat) (hh : 0 < h) (ht : t ≤ 17) :
    innerPrefix i t - 2*innerPrefix (i+h) t + innerPrefix (i+2*h) t ≠ 0 := by
  by_cases he : t=17
  · subst t
    change regular (i+1) 0 - 2*regular (i+h+1) 0 + regular (i+2*h+1) 0 ≠ 0
    rw [show i+h+1 = i+1+h by omega, show i+2*h+1 = i+1+2*h by omega]
    exact regular_no_square (i+1) h 0 hh (by decide)
  · simp only [innerPrefix, ite_eq_right he]
    exact regular_no_square i h t hh (by omega)

#print axioms no_square
end SixIntegers.D93Inner
