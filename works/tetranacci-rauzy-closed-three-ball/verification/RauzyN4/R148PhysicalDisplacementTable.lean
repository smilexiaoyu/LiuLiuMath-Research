import RauzyN4.R148PhysicalPairWindow

/-! An exhaustive decision over the coordinate-four box arising from original
digit expansion. A binary-search hint is always verified by literal equality. -/

noncomputable section
namespace RauzyN4.R148PhysicalDisplacementTable
open Coloured R148PhysicalPairWindow
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 32000

def candidate : Fin 69 → Z4 := ![![-2,1,1,-1],![-1,-1,1,1],![-1,-1,1,2],![-1,-1,2,1],![-1,0,0,1],![-1,0,0,2],![-1,0,1,-1],![-1,0,1,0],![-1,0,1,1],![-1,0,2,0],![-1,1,-1,0],![-1,1,-1,1],![-1,1,-1,2],![-1,1,0,-1],![-1,1,0,0],![-1,1,0,1],![-1,1,1,-2],![-1,1,1,-1],![-1,1,1,0],![-1,1,2,-1],![-1,2,-1,1],![-1,2,0,0],![0,-1,0,0],![0,-1,0,1],![0,-1,0,2],![0,-1,1,-1],![0,-1,1,0],![0,-1,1,1],![0,-1,1,2],![0,-1,2,0],![0,0,-1,0],![0,0,-1,1],![0,0,-1,2],![0,0,0,-1],![0,0,0,0],![0,0,0,1],![0,0,1,-2],![0,0,1,-1],![0,0,1,0],![0,1,-2,0],![0,1,-1,-2],![0,1,-1,-1],![0,1,-1,0],![0,1,-1,1],![0,1,0,-2],![0,1,0,-1],![0,1,0,0],![1,-2,0,0],![1,-2,1,-1],![1,-1,-2,1],![1,-1,-1,0],![1,-1,-1,1],![1,-1,-1,2],![1,-1,0,-1],![1,-1,0,0],![1,-1,0,1],![1,-1,1,-2],![1,-1,1,-1],![1,-1,1,0],![1,0,-2,0],![1,0,-1,-1],![1,0,-1,0],![1,0,-1,1],![1,0,0,-2],![1,0,0,-1],![1,1,-2,-1],![1,1,-1,-2],![1,1,-1,-1],![2,-1,-1,1]]

private def key (q : Z4) : ℕ :=
  ((((q 0+4).toNat*9+(q 1+4).toNat)*9+(q 2+4).toNat)*9+(q 3+4).toNat)

def guess (q : Z4) : Fin 69 :=
  let n := key q
  (if n ≤ 3279 then (if n ≤ 2639 then (if n ≤ 2560 then (if n ≤ 2489 then (if n ≤ 2480 then (if n ≤ 1911 then 0 else 1) else (if n ≤ 2481 then 2 else 3)) else (if n ≤ 2553 then (if n ≤ 2552 then 4 else 5) else (if n ≤ 2559 then 6 else 7))) else (if n ≤ 2624 then (if n ≤ 2569 then (if n ≤ 2561 then 8 else 9) else (if n ≤ 2623 then 10 else 11)) else (if n ≤ 2631 then (if n ≤ 2625 then 12 else 13) else (if n ≤ 2632 then 14 else (if n ≤ 2633 then 15 else 16))))) else (if n ≤ 3201 then (if n ≤ 2705 then (if n ≤ 2641 then (if n ≤ 2640 then 17 else 18) else (if n ≤ 2649 then 19 else 20)) else (if n ≤ 3199 then (if n ≤ 2713 then 21 else 22) else (if n ≤ 3200 then 23 else 24))) else (if n ≤ 3210 then (if n ≤ 3208 then (if n ≤ 3207 then 25 else 26) else (if n ≤ 3209 then 27 else 28)) else (if n ≤ 3271 then (if n ≤ 3217 then 29 else 30) else (if n ≤ 3272 then 31 else (if n ≤ 3273 then 32 else 33)))))) else (if n ≤ 3919 then (if n ≤ 3351 then (if n ≤ 3288 then (if n ≤ 3281 then (if n ≤ 3280 then 34 else 35) else (if n ≤ 3287 then 36 else 37)) else (if n ≤ 3343 then (if n ≤ 3289 then 38 else 39) else (if n ≤ 3350 then 40 else 41))) else (if n ≤ 3360 then (if n ≤ 3353 then (if n ≤ 3352 then 42 else 43) else (if n ≤ 3359 then 44 else 45)) else (if n ≤ 3847 then (if n ≤ 3361 then 46 else 47) else (if n ≤ 3855 then 48 else (if n ≤ 3911 then 49 else 50))))) else (if n ≤ 3991 then (if n ≤ 3928 then (if n ≤ 3921 then (if n ≤ 3920 then 51 else 52) else (if n ≤ 3927 then 53 else 54)) else (if n ≤ 3935 then (if n ≤ 3929 then 55 else 56) else (if n ≤ 3936 then 57 else (if n ≤ 3937 then 58 else 59)))) else (if n ≤ 4007 then (if n ≤ 4000 then (if n ≤ 3999 then 60 else 61) else (if n ≤ 4001 then 62 else 63)) else (if n ≤ 4071 then (if n ≤ 4008 then 64 else 65) else (if n ≤ 4079 then 66 else (if n ≤ 4080 then 67 else 68)))))))

def box (a b c d : Fin 9) : Z4 :=
  ![(a.val:ℤ)-4,(b.val:ℤ)-4,(c.val:ℤ)-4,(d.val:ℤ)-4]

private def boxBlock (a b : Fin 9) : Bool := decide (∀ c d : Fin 9,
  spatialTest (box a b c d) = true →
    candidate (guess (box a b c d)) = box a b c d)

private theorem boxBlock_0_0 : boxBlock 0 0 = true := by decide +kernel
private theorem boxBlock_0_1 : boxBlock 0 1 = true := by decide +kernel
private theorem boxBlock_0_2 : boxBlock 0 2 = true := by decide +kernel
private theorem boxBlock_0_3 : boxBlock 0 3 = true := by decide +kernel
private theorem boxBlock_0_4 : boxBlock 0 4 = true := by decide +kernel
private theorem boxBlock_0_5 : boxBlock 0 5 = true := by decide +kernel
private theorem boxBlock_0_6 : boxBlock 0 6 = true := by decide +kernel
private theorem boxBlock_0_7 : boxBlock 0 7 = true := by decide +kernel
private theorem boxBlock_0_8 : boxBlock 0 8 = true := by decide +kernel
private theorem boxBlock_1_0 : boxBlock 1 0 = true := by decide +kernel
private theorem boxBlock_1_1 : boxBlock 1 1 = true := by decide +kernel
private theorem boxBlock_1_2 : boxBlock 1 2 = true := by decide +kernel
private theorem boxBlock_1_3 : boxBlock 1 3 = true := by decide +kernel
private theorem boxBlock_1_4 : boxBlock 1 4 = true := by decide +kernel
private theorem boxBlock_1_5 : boxBlock 1 5 = true := by decide +kernel
private theorem boxBlock_1_6 : boxBlock 1 6 = true := by decide +kernel
private theorem boxBlock_1_7 : boxBlock 1 7 = true := by decide +kernel
private theorem boxBlock_1_8 : boxBlock 1 8 = true := by decide +kernel
private theorem boxBlock_2_0 : boxBlock 2 0 = true := by decide +kernel
private theorem boxBlock_2_1 : boxBlock 2 1 = true := by decide +kernel
private theorem boxBlock_2_2 : boxBlock 2 2 = true := by decide +kernel
private theorem boxBlock_2_3 : boxBlock 2 3 = true := by decide +kernel
private theorem boxBlock_2_4 : boxBlock 2 4 = true := by decide +kernel
private theorem boxBlock_2_5 : boxBlock 2 5 = true := by decide +kernel
private theorem boxBlock_2_6 : boxBlock 2 6 = true := by decide +kernel
private theorem boxBlock_2_7 : boxBlock 2 7 = true := by decide +kernel
private theorem boxBlock_2_8 : boxBlock 2 8 = true := by decide +kernel
private theorem boxBlock_3_0 : boxBlock 3 0 = true := by decide +kernel
private theorem boxBlock_3_1 : boxBlock 3 1 = true := by decide +kernel
private theorem boxBlock_3_2 : boxBlock 3 2 = true := by decide +kernel
private theorem boxBlock_3_3 : boxBlock 3 3 = true := by decide +kernel
private theorem boxBlock_3_4 : boxBlock 3 4 = true := by decide +kernel
private theorem boxBlock_3_5 : boxBlock 3 5 = true := by decide +kernel
private theorem boxBlock_3_6 : boxBlock 3 6 = true := by decide +kernel
private theorem boxBlock_3_7 : boxBlock 3 7 = true := by decide +kernel
private theorem boxBlock_3_8 : boxBlock 3 8 = true := by decide +kernel
private theorem boxBlock_4_0 : boxBlock 4 0 = true := by decide +kernel
private theorem boxBlock_4_1 : boxBlock 4 1 = true := by decide +kernel
private theorem boxBlock_4_2 : boxBlock 4 2 = true := by decide +kernel
private theorem boxBlock_4_3 : boxBlock 4 3 = true := by decide +kernel
private theorem boxBlock_4_4 : boxBlock 4 4 = true := by decide +kernel
private theorem boxBlock_4_5 : boxBlock 4 5 = true := by decide +kernel
private theorem boxBlock_4_6 : boxBlock 4 6 = true := by decide +kernel
private theorem boxBlock_4_7 : boxBlock 4 7 = true := by decide +kernel
private theorem boxBlock_4_8 : boxBlock 4 8 = true := by decide +kernel
private theorem boxBlock_5_0 : boxBlock 5 0 = true := by decide +kernel
private theorem boxBlock_5_1 : boxBlock 5 1 = true := by decide +kernel
private theorem boxBlock_5_2 : boxBlock 5 2 = true := by decide +kernel
private theorem boxBlock_5_3 : boxBlock 5 3 = true := by decide +kernel
private theorem boxBlock_5_4 : boxBlock 5 4 = true := by decide +kernel
private theorem boxBlock_5_5 : boxBlock 5 5 = true := by decide +kernel
private theorem boxBlock_5_6 : boxBlock 5 6 = true := by decide +kernel
private theorem boxBlock_5_7 : boxBlock 5 7 = true := by decide +kernel
private theorem boxBlock_5_8 : boxBlock 5 8 = true := by decide +kernel
private theorem boxBlock_6_0 : boxBlock 6 0 = true := by decide +kernel
private theorem boxBlock_6_1 : boxBlock 6 1 = true := by decide +kernel
private theorem boxBlock_6_2 : boxBlock 6 2 = true := by decide +kernel
private theorem boxBlock_6_3 : boxBlock 6 3 = true := by decide +kernel
private theorem boxBlock_6_4 : boxBlock 6 4 = true := by decide +kernel
private theorem boxBlock_6_5 : boxBlock 6 5 = true := by decide +kernel
private theorem boxBlock_6_6 : boxBlock 6 6 = true := by decide +kernel
private theorem boxBlock_6_7 : boxBlock 6 7 = true := by decide +kernel
private theorem boxBlock_6_8 : boxBlock 6 8 = true := by decide +kernel
private theorem boxBlock_7_0 : boxBlock 7 0 = true := by decide +kernel
private theorem boxBlock_7_1 : boxBlock 7 1 = true := by decide +kernel
private theorem boxBlock_7_2 : boxBlock 7 2 = true := by decide +kernel
private theorem boxBlock_7_3 : boxBlock 7 3 = true := by decide +kernel
private theorem boxBlock_7_4 : boxBlock 7 4 = true := by decide +kernel
private theorem boxBlock_7_5 : boxBlock 7 5 = true := by decide +kernel
private theorem boxBlock_7_6 : boxBlock 7 6 = true := by decide +kernel
private theorem boxBlock_7_7 : boxBlock 7 7 = true := by decide +kernel
private theorem boxBlock_7_8 : boxBlock 7 8 = true := by decide +kernel
private theorem boxBlock_8_0 : boxBlock 8 0 = true := by decide +kernel
private theorem boxBlock_8_1 : boxBlock 8 1 = true := by decide +kernel
private theorem boxBlock_8_2 : boxBlock 8 2 = true := by decide +kernel
private theorem boxBlock_8_3 : boxBlock 8 3 = true := by decide +kernel
private theorem boxBlock_8_4 : boxBlock 8 4 = true := by decide +kernel
private theorem boxBlock_8_5 : boxBlock 8 5 = true := by decide +kernel
private theorem boxBlock_8_6 : boxBlock 8 6 = true := by decide +kernel
private theorem boxBlock_8_7 : boxBlock 8 7 = true := by decide +kernel
private theorem boxBlock_8_8 : boxBlock 8 8 = true := by decide +kernel

private theorem all_boxBlock (a b : Fin 9) : boxBlock a b = true := by
  fin_cases a <;> fin_cases b
  · exact boxBlock_0_0
  · exact boxBlock_0_1
  · exact boxBlock_0_2
  · exact boxBlock_0_3
  · exact boxBlock_0_4
  · exact boxBlock_0_5
  · exact boxBlock_0_6
  · exact boxBlock_0_7
  · exact boxBlock_0_8
  · exact boxBlock_1_0
  · exact boxBlock_1_1
  · exact boxBlock_1_2
  · exact boxBlock_1_3
  · exact boxBlock_1_4
  · exact boxBlock_1_5
  · exact boxBlock_1_6
  · exact boxBlock_1_7
  · exact boxBlock_1_8
  · exact boxBlock_2_0
  · exact boxBlock_2_1
  · exact boxBlock_2_2
  · exact boxBlock_2_3
  · exact boxBlock_2_4
  · exact boxBlock_2_5
  · exact boxBlock_2_6
  · exact boxBlock_2_7
  · exact boxBlock_2_8
  · exact boxBlock_3_0
  · exact boxBlock_3_1
  · exact boxBlock_3_2
  · exact boxBlock_3_3
  · exact boxBlock_3_4
  · exact boxBlock_3_5
  · exact boxBlock_3_6
  · exact boxBlock_3_7
  · exact boxBlock_3_8
  · exact boxBlock_4_0
  · exact boxBlock_4_1
  · exact boxBlock_4_2
  · exact boxBlock_4_3
  · exact boxBlock_4_4
  · exact boxBlock_4_5
  · exact boxBlock_4_6
  · exact boxBlock_4_7
  · exact boxBlock_4_8
  · exact boxBlock_5_0
  · exact boxBlock_5_1
  · exact boxBlock_5_2
  · exact boxBlock_5_3
  · exact boxBlock_5_4
  · exact boxBlock_5_5
  · exact boxBlock_5_6
  · exact boxBlock_5_7
  · exact boxBlock_5_8
  · exact boxBlock_6_0
  · exact boxBlock_6_1
  · exact boxBlock_6_2
  · exact boxBlock_6_3
  · exact boxBlock_6_4
  · exact boxBlock_6_5
  · exact boxBlock_6_6
  · exact boxBlock_6_7
  · exact boxBlock_6_8
  · exact boxBlock_7_0
  · exact boxBlock_7_1
  · exact boxBlock_7_2
  · exact boxBlock_7_3
  · exact boxBlock_7_4
  · exact boxBlock_7_5
  · exact boxBlock_7_6
  · exact boxBlock_7_7
  · exact boxBlock_7_8
  · exact boxBlock_8_0
  · exact boxBlock_8_1
  · exact boxBlock_8_2
  · exact boxBlock_8_3
  · exact boxBlock_8_4
  · exact boxBlock_8_5
  · exact boxBlock_8_6
  · exact boxBlock_8_7
  · exact boxBlock_8_8

private def digit (z : ℤ) (h : |z|≤4) : Fin 9 := by
  have hh := abs_le.mp h
  exact ⟨(z+4).toNat,by omega⟩

private theorem digit_value (z : ℤ) (h : |z|≤4) :
    ((digit z h).val : ℤ)-4=z := by
  have hh := abs_le.mp h
  change ((z+4).toNat : ℤ)-4=z
  omega

theorem window_covered {q : Z4} (hb : ∀ i, |q i|≤4) (hs : spatialTest q = true) :
    candidate (guess q)=q := by
  let d (i : Fin 4) := digit (q i) (hb i)
  have he : box (d 0) (d 1) (d 2) (d 3)=q := by
    funext k
    fin_cases k
    · change box (d 0) (d 1) (d 2) (d 3) (0 : Fin 4) = q 0
      simpa only [box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, d] using digit_value (q 0) (hb 0)
    · change box (d 0) (d 1) (d 2) (d 3) (1 : Fin 4) = q 1
      simpa only [box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, d] using digit_value (q 1) (hb 1)
    · change box (d 0) (d 1) (d 2) (d 3) (2 : Fin 4) = q 2
      simpa only [box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, d] using digit_value (q 2) (hb 2)
    · change box (d 0) (d 1) (d 2) (d 3) (3 : Fin 4) = q 3
      simpa only [box, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, d] using digit_value (q 3) (hb 3)
  have ok : ∀ c z : Fin 9, spatialTest (box (d 0) (d 1) c z)=true →
      candidate (guess (box (d 0) (d 1) c z))=box (d 0) (d 1) c z :=
    of_decide_eq_true (all_boxBlock (d 0) (d 1))
  have h := ok (d 2) (d 3) (he.symm ▸ hs)
  rwa [he] at h

theorem physical_covered {i j : Colour} {q : Z4} (hp : Physical i q j) :
    candidate (guess q)=q := window_covered (lattice_window hp) (physical_spatialTest hp)

end RauzyN4.R148PhysicalDisplacementTable

