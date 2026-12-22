/- SPDX-License-Identifier: Apache-2.0 -/
import D93Inner
set_option maxRecDepth 1000000
set_option maxHeartbeats 0
namespace SixIntegers.D93
open SixIntegers.D93Inner (innerPrefix inner_step Small)

-- Entry r records the sums and number of zero slots strictly before cut r.
def bases : Array Int := #[0, 0, 10, 10, 11, 11, 21, 21, 35, 35, 36, 50, 50, 64, 74, 74, 75, 75, 85, 85, 99, 99, 109, 110, 110, 111, 125, 126, 136, 136, 146, 147, 157, 171, 171, 185, 195, 209, 209, 210, 210, 220, 220, 221, 235, 236, 246, 246, 256, 270]
def slots : Array Nat := #[0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 5, 6, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 11, 11, 11, 11, 11, 12, 12, 12, 12, 12, 13, 13, 13, 13, 14, 14, 15, 15, 16, 16, 16, 16, 16, 17, 17, 17]
def periodic (n : Nat) : Int := 270 * (n/49 : Nat) + bases[n%49]!
def outputPrefix (n : Nat) : Int :=
  periodic n + 31 * innerPrefix (n/49) slots[n%49]!
def word (n : Nat) : Int := outputPrefix (n+1) - outputPrefix n

private theorem base_start : bases[0]! = 0 := by decide +kernel
private theorem base_end : bases[49]! = 270 := by decide +kernel
private theorem slots_start : slots[0]! = 0 := by decide +kernel
private theorem slots_end : slots[49]! = 17 := by decide +kernel
private theorem slots_bound : ∀ r : Fin 49, slots[r.val]! ≤ 17 := by decide +kernel
private theorem seam (n : Nat) : innerPrefix n 17 = innerPrefix (n+1) 0 := by rfl

-- The endpoint r = 49 is needed when taking the last difference.
theorem prefix_block (n r : Nat) (hr : r ≤ 49) :
    outputPrefix (49*n+r) = 270*(n : Int) + bases[r]! + 31*innerPrefix n slots[r]! := by
  by_cases hr' : r < 49
  · have hq : (49*n+r)/49 = n := by omega
    have hm : (49*n+r)%49 = r := by omega
    simp only [outputPrefix, periodic, hq, hm]
  · have he : r = 49 := by omega
    subst r
    have hq : (49*n+49)/49 = n+1 := by omega
    have hm : (49*n+49)%49 = 0 := by omega
    simp only [outputPrefix, periodic, hq, hm, base_start, base_end, slots_start, slots_end, seam]
    omega

theorem word_block (n r : Nat) (hr : r < 49) :
    word (49*n+r) = bases[r+1]! - bases[r]! +
      31*(innerPrefix n slots[r+1]! - innerPrefix n slots[r]!) := by
  have h0 := prefix_block n r (by omega)
  have h1 := prefix_block n (r+1) (by omega)
  have he : (49*n+r)+1 = 49*n+(r+1) := by omega
  unfold word
  rw [he, h0, h1]
  omega

def InAlphabet (x : Int) : Prop := x=0 ∨ x=1 ∨ x=10 ∨ x=14 ∨ x=31 ∨ x=93

private theorem checked_steps : ∀ r : Fin 49,
    (slots[r.val+1]! = slots[r.val]! ∧
      (bases[r.val+1]! - bases[r.val]! = 1 ∨ bases[r.val+1]! - bases[r.val]! = 10 ∨
       bases[r.val+1]! - bases[r.val]! = 14)) ∨
    (slots[r.val+1]! = slots[r.val]! + 1 ∧ slots[r.val]! < 17 ∧
      bases[r.val+1]! = bases[r.val]!) := by decide +kernel

theorem outer_step (r : Nat) (hr : r < 49) :
    (slots[r+1]! = slots[r]! ∧
      (bases[r+1]! - bases[r]! = 1 ∨ bases[r+1]! - bases[r]! = 10 ∨
       bases[r+1]! - bases[r]! = 14)) ∨
    (slots[r+1]! = slots[r]! + 1 ∧ slots[r]! < 17 ∧ bases[r+1]! = bases[r]!) :=
  checked_steps ⟨r,hr⟩

theorem word_range (n : Nat) : InAlphabet (word n) := by
  let q := n/49
  let r := n%49
  have hr : r < 49 := Nat.mod_lt _ (by decide)
  have hn : 49*q+r = n := by dsimp [q,r]; omega
  have hw := word_block q r hr
  rw [hn] at hw
  rw [hw]
  unfold InAlphabet
  rcases outer_step r hr with ⟨hs,hb⟩ | ⟨hs,ht,hb⟩
  · rw [hs]
    omega
  · rw [hs]
    have hd := inner_step q slots[r]! ht
    unfold Small at hd
    omega

theorem witness_0 : word 18 = 0 := by decide +kernel
theorem witness_1 : word 3 = 1 := by decide +kernel
theorem witness_10 : word 1 = 10 := by decide +kernel
theorem witness_14 : word 7 = 14 := by decide +kernel
theorem witness_31 : word 46 = 31 := by decide +kernel
theorem witness_93 : word 0 = 93 := by decide +kernel

theorem exact_alphabet (x : Int) : (∃ n : Nat, word n = x) ↔ InAlphabet x := by
  constructor
  · intro ⟨n, hn⟩
    rw [← hn]
    exact word_range n
  · intro hx
    rcases hx with h|h|h|h|h|h
    · exact ⟨18, by rw [h]; exact witness_0⟩
    · exact ⟨3, by rw [h]; exact witness_1⟩
    · exact ⟨1, by rw [h]; exact witness_10⟩
    · exact ⟨7, by rw [h]; exact witness_14⟩
    · exact ⟨46, by rw [h]; exact witness_31⟩
    · exact ⟨0, by rw [h]; exact witness_93⟩

theorem periodic_shift (n t : Nat) : periodic (49*n+t) = 270*(n : Int)+periodic t := by
  have hq : (49*n+t)/49 = n+t/49 := by omega
  have hm : (49*n+t)%49 = t%49 := by omega
  simp only [periodic, hq, hm]
  omega

theorem periodic_defect (i h : Nat) :
    periodic i - 2*periodic (i+h)+periodic (i+2*h) =
      periodic (i%49)-2*periodic (i%49+h%49)+periodic (i%49+2*(h%49)) := by
  have p0 := periodic_shift (i/49) (i%49)
  have p1 := periodic_shift (i/49+h/49) (i%49+h%49)
  have p2 := periodic_shift (i/49+2*(h/49)) (i%49+2*(h%49))
  have e0 : 49*(i/49)+i%49 = i := by omega
  have e1 : 49*(i/49+h/49)+(i%49+h%49) = i+h := by omega
  have e2 : 49*(i/49+2*(h/49))+(i%49+2*(h%49)) = i+2*h := by omega
  rw [e0] at p0
  rw [e1] at p1
  rw [e2] at p2
  omega

theorem prefix_phase (n : Nat) : (outputPrefix n-periodic n)%31=0 := by
  unfold outputPrefix
  omega

-- Each lemma checks the 48 nonzero half-length residues at one starting residue.
private theorem phase_0 : ∀ h : Fin 48, (periodic 0 - 2*periodic (0+h.val+1)+periodic (0+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_1 : ∀ h : Fin 48, (periodic 1 - 2*periodic (1+h.val+1)+periodic (1+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_2 : ∀ h : Fin 48, (periodic 2 - 2*periodic (2+h.val+1)+periodic (2+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_3 : ∀ h : Fin 48, (periodic 3 - 2*periodic (3+h.val+1)+periodic (3+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_4 : ∀ h : Fin 48, (periodic 4 - 2*periodic (4+h.val+1)+periodic (4+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_5 : ∀ h : Fin 48, (periodic 5 - 2*periodic (5+h.val+1)+periodic (5+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_6 : ∀ h : Fin 48, (periodic 6 - 2*periodic (6+h.val+1)+periodic (6+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_7 : ∀ h : Fin 48, (periodic 7 - 2*periodic (7+h.val+1)+periodic (7+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_8 : ∀ h : Fin 48, (periodic 8 - 2*periodic (8+h.val+1)+periodic (8+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_9 : ∀ h : Fin 48, (periodic 9 - 2*periodic (9+h.val+1)+periodic (9+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_10 : ∀ h : Fin 48, (periodic 10 - 2*periodic (10+h.val+1)+periodic (10+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_11 : ∀ h : Fin 48, (periodic 11 - 2*periodic (11+h.val+1)+periodic (11+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_12 : ∀ h : Fin 48, (periodic 12 - 2*periodic (12+h.val+1)+periodic (12+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_13 : ∀ h : Fin 48, (periodic 13 - 2*periodic (13+h.val+1)+periodic (13+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_14 : ∀ h : Fin 48, (periodic 14 - 2*periodic (14+h.val+1)+periodic (14+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_15 : ∀ h : Fin 48, (periodic 15 - 2*periodic (15+h.val+1)+periodic (15+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_16 : ∀ h : Fin 48, (periodic 16 - 2*periodic (16+h.val+1)+periodic (16+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_17 : ∀ h : Fin 48, (periodic 17 - 2*periodic (17+h.val+1)+periodic (17+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_18 : ∀ h : Fin 48, (periodic 18 - 2*periodic (18+h.val+1)+periodic (18+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_19 : ∀ h : Fin 48, (periodic 19 - 2*periodic (19+h.val+1)+periodic (19+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_20 : ∀ h : Fin 48, (periodic 20 - 2*periodic (20+h.val+1)+periodic (20+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_21 : ∀ h : Fin 48, (periodic 21 - 2*periodic (21+h.val+1)+periodic (21+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_22 : ∀ h : Fin 48, (periodic 22 - 2*periodic (22+h.val+1)+periodic (22+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_23 : ∀ h : Fin 48, (periodic 23 - 2*periodic (23+h.val+1)+periodic (23+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_24 : ∀ h : Fin 48, (periodic 24 - 2*periodic (24+h.val+1)+periodic (24+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_25 : ∀ h : Fin 48, (periodic 25 - 2*periodic (25+h.val+1)+periodic (25+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_26 : ∀ h : Fin 48, (periodic 26 - 2*periodic (26+h.val+1)+periodic (26+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_27 : ∀ h : Fin 48, (periodic 27 - 2*periodic (27+h.val+1)+periodic (27+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_28 : ∀ h : Fin 48, (periodic 28 - 2*periodic (28+h.val+1)+periodic (28+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_29 : ∀ h : Fin 48, (periodic 29 - 2*periodic (29+h.val+1)+periodic (29+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_30 : ∀ h : Fin 48, (periodic 30 - 2*periodic (30+h.val+1)+periodic (30+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_31 : ∀ h : Fin 48, (periodic 31 - 2*periodic (31+h.val+1)+periodic (31+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_32 : ∀ h : Fin 48, (periodic 32 - 2*periodic (32+h.val+1)+periodic (32+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_33 : ∀ h : Fin 48, (periodic 33 - 2*periodic (33+h.val+1)+periodic (33+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_34 : ∀ h : Fin 48, (periodic 34 - 2*periodic (34+h.val+1)+periodic (34+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_35 : ∀ h : Fin 48, (periodic 35 - 2*periodic (35+h.val+1)+periodic (35+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_36 : ∀ h : Fin 48, (periodic 36 - 2*periodic (36+h.val+1)+periodic (36+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_37 : ∀ h : Fin 48, (periodic 37 - 2*periodic (37+h.val+1)+periodic (37+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_38 : ∀ h : Fin 48, (periodic 38 - 2*periodic (38+h.val+1)+periodic (38+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_39 : ∀ h : Fin 48, (periodic 39 - 2*periodic (39+h.val+1)+periodic (39+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_40 : ∀ h : Fin 48, (periodic 40 - 2*periodic (40+h.val+1)+periodic (40+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_41 : ∀ h : Fin 48, (periodic 41 - 2*periodic (41+h.val+1)+periodic (41+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_42 : ∀ h : Fin 48, (periodic 42 - 2*periodic (42+h.val+1)+periodic (42+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_43 : ∀ h : Fin 48, (periodic 43 - 2*periodic (43+h.val+1)+periodic (43+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_44 : ∀ h : Fin 48, (periodic 44 - 2*periodic (44+h.val+1)+periodic (44+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_45 : ∀ h : Fin 48, (periodic 45 - 2*periodic (45+h.val+1)+periodic (45+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_46 : ∀ h : Fin 48, (periodic 46 - 2*periodic (46+h.val+1)+periodic (46+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_47 : ∀ h : Fin 48, (periodic 47 - 2*periodic (47+h.val+1)+periodic (47+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
private theorem phase_48 : ∀ h : Fin 48, (periodic 48 - 2*periodic (48+h.val+1)+periodic (48+2*(h.val+1))) %31 ≠ 0 := by decide +kernel
theorem phase_separates : ∀ i : Fin 49, ∀ h : Fin 48,
    (periodic i.val - 2*periodic (i.val+h.val+1)+periodic (i.val+2*(h.val+1)))%31 ≠ 0 := by
  intro ⟨i, hi⟩
  match i with
  | 0 => exact phase_0
  | 1 => exact phase_1
  | 2 => exact phase_2
  | 3 => exact phase_3
  | 4 => exact phase_4
  | 5 => exact phase_5
  | 6 => exact phase_6
  | 7 => exact phase_7
  | 8 => exact phase_8
  | 9 => exact phase_9
  | 10 => exact phase_10
  | 11 => exact phase_11
  | 12 => exact phase_12
  | 13 => exact phase_13
  | 14 => exact phase_14
  | 15 => exact phase_15
  | 16 => exact phase_16
  | 17 => exact phase_17
  | 18 => exact phase_18
  | 19 => exact phase_19
  | 20 => exact phase_20
  | 21 => exact phase_21
  | 22 => exact phase_22
  | 23 => exact phase_23
  | 24 => exact phase_24
  | 25 => exact phase_25
  | 26 => exact phase_26
  | 27 => exact phase_27
  | 28 => exact phase_28
  | 29 => exact phase_29
  | 30 => exact phase_30
  | 31 => exact phase_31
  | 32 => exact phase_32
  | 33 => exact phase_33
  | 34 => exact phase_34
  | 35 => exact phase_35
  | 36 => exact phase_36
  | 37 => exact phase_37
  | 38 => exact phase_38
  | 39 => exact phase_39
  | 40 => exact phase_40
  | 41 => exact phase_41
  | 42 => exact phase_42
  | 43 => exact phase_43
  | 44 => exact phase_44
  | 45 => exact phase_45
  | 46 => exact phase_46
  | 47 => exact phase_47
  | 48 => exact phase_48
  | n+49 => omega


theorem square_divisible (i h : Nat)
    (hs : outputPrefix i-2*outputPrefix (i+h)+outputPrefix (i+2*h)=0) : 49 ∣ h := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : h%49=0
  · exact hz
  · have hi : i%49<49 := Nat.mod_lt _ (by decide)
    have hh : h%49<49 := Nat.mod_lt _ (by decide)
    have hp := phase_separates ⟨i%49,hi⟩ ⟨h%49-1,by omega⟩
    change (periodic (i%49)-2*periodic (i%49+(h%49-1)+1)+
      periodic (i%49+2*(h%49-1+1)))%31 ≠ 0 at hp
    have he : h%49-1+1 = h%49 := by omega
    rw [Nat.add_assoc, he] at hp
    have pd := periodic_defect i h
    have p0 := prefix_phase i
    have p1 := prefix_phase (i+h)
    have p2 := prefix_phase (i+2*h)
    omega

theorem no_square (i h : Nat) (hh : 0<h) :
    outputPrefix i-2*outputPrefix (i+h)+outputPrefix (i+2*h) ≠ 0 := by
  intro hs
  obtain ⟨k,hk⟩ := square_divisible i h hs
  have hk0 : 0<k := by omega
  let n := i/49
  let r := i%49
  have hr : r<49 := Nat.mod_lt _ (by decide)
  have e0 : i=49*n+r := by dsimp [n,r]; omega
  have e1 : i+h=49*(n+k)+r := by omega
  have e2 : i+2*h=49*(n+2*k)+r := by omega
  have p0 := prefix_block n r (by omega)
  have p1 := prefix_block (n+k) r (by omega)
  have p2 := prefix_block (n+2*k) r (by omega)
  rw [←e0] at p0
  rw [←e1] at p1
  rw [←e2] at p2
  have ht : slots[r]! ≤ 17 := slots_bound ⟨r,hr⟩
  apply SixIntegers.D93Inner.no_square n k slots[r]! hk0 ht
  omega

def blockSum (i : Nat) : Nat → Int
  | 0 => 0
  | h+1 => blockSum i h + word (i+h)

theorem blockSum_eq (i h : Nat) : blockSum i h = outputPrefix (i+h)-outputPrefix i := by
  induction h with
  | zero => simp [blockSum]
  | succ h ih =>
    simp only [blockSum, word]
    rw [ih]
    have e : i+(h+1)=(i+h)+1 := by omega
    rw [e]
    omega

theorem all_lengths (i h : Nat) (hh : 0<h) : blockSum i h ≠ blockSum (i+h) h := by
  intro hs
  have p0 := blockSum_eq i h
  have p1 := blockSum_eq (i+h) h
  have hn := no_square i h hh
  have he : i+h+h=i+2*h := by omega
  rw [he] at p1
  omega

#print axioms exact_alphabet
#print axioms all_lengths
end SixIntegers.D93
