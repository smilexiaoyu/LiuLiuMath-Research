import RauzyN4.Inverse

/-! A proved finite carry box in original coordinates. Both forward infinite
addresses are retained. Finite-box pruning will only supply certificates. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000

def expansion (x : R4) : ℝ := x 0+(b+b^2+b^3)*x 1+(b+b^2)*x 2+b*x 3

theorem expansion_add (x y : R4) : expansion (x+y)=expansion x+expansion y := by
  simp [expansion]; ring

theorem expansion_sub (x y : R4) : expansion (x-y)=expansion x-expansion y := by
  simp [expansion]; ring

theorem expansion_smul (r : ℝ) (x : R4) : expansion (r • x)=r*expansion x := by
  simp [expansion]; ring

theorem expansion_N (x : R4) : expansion (N x)=b*expansion x := by
  simp [expansion,N]
  linear_combination -(x 1)*b_quartic

theorem expansion_perron : expansion perron=5*b-2*b^2-b^3-1 := by
  simp [expansion,perron]
  linear_combination (3*b-1)*b_quartic

theorem expansion_perron_lower : (9/10 : ℝ) ≤ expansion perron := by
  rw [expansion_perron]
  linarith only [b_lower,b_power2_upper,b_power3_upper]

theorem expansion_plane (x : R4) (hx : x ∈ stablePlane) :
    expansion x=(1-b)*x 0+(b^2+b^3)*x 1+b^2*x 2 := by
  change total x=0 at hx
  unfold total at hx
  dsimp [expansion]
  linear_combination b*hx

theorem expansion_plane_bound (x : R4) (hx : x ∈ stablePlane)
    (hb : ∀ i,|x i|<2) : |expansion x| ≤ (5/2 : ℝ) := by
  rw [expansion_plane x hx]
  have h0 : 0 ≤ 1-b := by linarith [b_lt_one]
  have h1 : 0 ≤ b^2+b^3 := add_nonneg (sq_nonneg _) (pow_nonneg b_pos.le 3)
  have h2 : 0 ≤ b^2 := sq_nonneg b
  have hc : (1-b)+(b^2+b^3)+b^2 ≤ (5/4 : ℝ) := by
    linarith only [b_lower,b_power2_upper,b_power3_upper]
  calc
    _ ≤ |(1-b)*x 0+(b^2+b^3)*x 1|+|b^2*x 2| := abs_add_le _ _
    _ ≤ (|(1-b)*x 0|+|(b^2+b^3)*x 1|)+|b^2*x 2| :=
      add_le_add (abs_add_le _ _) le_rfl
    _ = (1-b)*|x 0|+(b^2+b^3)*|x 1|+b^2*|x 2| := by
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg h0,abs_of_nonneg h1,abs_of_nonneg h2]
    _ ≤ (1-b)*2+(b^2+b^3)*2+b^2*2 := by gcongr <;> exact (hb _).le
    _ ≤ 5/2 := by linarith

def carryNext (q : Z4) (a e : Bool) : Z4 :=
  ![q 1,q 2,q 3,q 0-q 1-q 2-q 3+(if a then 1 else 0)-(if e then 1 else 0)]

def intCarry (q : Z4) (d e : Digits) : ℕ → Z4
  | 0 => q
  | n+1 => carryNext (intCarry q d e n) (d n) (e n)

theorem carryNext_inverse (q : Z4) (a e : Bool) :
    latticeVec (carryNext q a e)=N (latticeVec q+
      ((if a then (1 : ℝ) else 0)-(if e then 1 else 0)) • e0) := by
  ext i
  fin_cases i <;> cases a <;> cases e <;> simp [latticeVec,carryNext,N,e0] <;> ring

theorem carryNext_projection (q : Z4) (a e : Bool) :
    H (P (latticeVec (carryNext q a e)))=P (latticeVec q)+
      ((if a then (1 : ℝ) else 0)-(if e then 1 else 0)) • v := by
  rw [H_P,carryNext_inverse,H,M_N,P_add,P_smul]
  rfl

theorem carryNext_expansion (q : Z4) (a e : Bool) :
    expansion (latticeVec (carryNext q a e))=
      b*(expansion (latticeVec q)+(if a then (1 : ℝ) else 0)-(if e then 1 else 0)) := by
  rw [carryNext_inverse,expansion_N,expansion_add,expansion_smul]
  simp [expansion,e0,add_sub_assoc] <;> ring <;> simp

theorem carryNext_expansion_bound {q : Z4}
    (hq : |expansion (latticeVec q)| ≤ 2) (a e : Bool) :
    |expansion (latticeVec (carryNext q a e))| ≤ 2 := by
  have hd : |(if a then (1 : ℝ) else 0)-(if e then 1 else 0)| ≤ 1 := by
    cases a <;> cases e <;> norm_num
  have hh : |expansion (latticeVec q)+(if a then (1 : ℝ) else 0)-(if e then 1 else 0)| ≤ 3 := by
    rw [add_sub_assoc]
    exact (abs_add_le _ _).trans (by linarith)
  rw [carryNext_expansion,abs_mul,abs_of_pos b_pos]
  have h := mul_le_mul_of_nonneg_left hh b_pos.le
  linarith [b_upper]

theorem intCarry_expansion_bound {q : Z4} (hq : |expansion (latticeVec q)| ≤ 2)
    (d e : Digits) (n : ℕ) : |expansion (latticeVec (intCarry q d e n))| ≤ 2 := by
  induction n with
  | zero => exact hq
  | succ n ih => exact carryNext_expansion_bound ih _ _

theorem intCarry_projection_tail {q : Z4} (d e : Digits)
    (h : originalCode e-originalCode d=P (latticeVec q)) (n : ℕ) :
    P (latticeVec (intCarry q d e n))=originalCode (drop n e)-originalCode (drop n d) := by
  induction n with
  | zero =>
    have hz (t : Digits) : drop 0 t=t := by funext k; simp [drop]
    simpa only [intCarry,hz] using h.symm
  | succ n ih =>
    apply H_injective_on_plane (total_P _) (stable_difference (originalCode_mem_plane _) (originalCode_mem_plane _))
    rw [intCarry,carryNext_projection,ih]
    have he := code_tail_step e n
    have hd := code_tail_step d n
    have hsub : H (originalCode (drop (n+1) e)-originalCode (drop (n+1) d))=
      H (originalCode (drop (n+1) e))-H (originalCode (drop (n+1) d)) := by
      simp [H,M_sub,P_sub]
    rw [hsub,he,hd,sub_smul]
    abel

theorem perron_bound (i : Fin 4) : |perron i| ≤ (11/20 : ℝ) := by
  fin_cases i <;> norm_num [perron,abs_of_pos b_pos,abs_pow] <;>
    linarith only [b_lower,b_upper,b_power2_upper,b_power3_upper,b_power4_upper]

/-- The carry bound is proved globally, not assumed as a search cutoff. -/
theorem lattice_bound_from_embeddings (q : Z4) (hx : |expansion (latticeVec q)| ≤ 2)
    (hp : ∀ i,|P (latticeVec q) i|<2) : ∀ i,|q i| ≤ 4 := by
  let x := latticeVec q
  have hg : |expansion (P x)| ≤ (5/2 : ℝ) := expansion_plane_bound _ (total_P x) hp
  have he : expansion (P x)=expansion x-total x*expansion perron := by
    rw [P,expansion_sub,expansion_smul]
  have hmass : |total x| ≤ 5 := by
    have hh : |total x| *expansion perron ≤ (9/2 : ℝ) := by
      have hr : total x*expansion perron=expansion x-expansion (P x) := by linarith
      have ht := abs_sub (expansion x) (expansion (P x))
      rw [← hr,abs_mul,abs_of_pos (by linarith [expansion_perron_lower] : 0 < expansion perron)] at ht
      linarith
    nlinarith [expansion_perron_lower,abs_nonneg (total x)]
  intro i
  have hid : x i=P x i+total x*perron i := by simp [P]
  have hi : |(q i : ℝ)| < 5 := by
    change |x i|<5
    rw [hid]
    have ha : |P x i+total x*perron i| ≤ |P x i|+|total x| *|perron i| := by
      simpa [abs_mul] using abs_add_le (P x i) (total x*perron i)
    have hm := mul_le_mul hmass (perron_bound i) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 5)
    have hpi := hp i
    linarith
  have hh : |q i|<(5 : ℤ) := by exact_mod_cast hi
  omega

theorem intCarry_finite_bound {q : Z4} {d e : Digits}
    (hq : |expansion (latticeVec q)| ≤ 2)
    (h : originalCode e-originalCode d=P (latticeVec q)) (n : ℕ) :
    ∀ i,|intCarry q d e n i| ≤ 4 := by
  apply lattice_bound_from_embeddings _ (intCarry_expansion_bound hq d e n)
  intro i
  rw [intCarry_projection_tail d e h]
  exact coordinate_oscillation _ _ i

theorem neighbor_expansion_bound {q : Z4} (hq : q ∈ eighteenShifts) :
    |expansion (latticeVec q)| ≤ 2 := by
  simp only [eighteenShifts,Finset.mem_insert,Finset.mem_singleton] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [expansion,latticeVec,abs_le] <;> (try constructor) <;>
      linarith only [b_lower,b_upper,b_power2_lower,b_power2_upper,b_power3_lower,b_power3_upper]

end RauzyN4
