import RBGelfondFinal
import RBRealIntervals

open scoped BigOperators

namespace RationalBase.Base

noncomputable def progressionCountReal (b : Base) (H m A y : Nat) (X L : ℝ) : Nat :=
  ((Finset.Ico ⌈X⌉₊ ⌈X+L⌉₊).filter
    (fun n => n%H=A%H ∧ b.digitSum n%m=y%m)).card

theorem progressionCountReal_as_nat (b : Base) (H m A y : Nat) (X L : ℝ) :
    b.progressionCountReal H m A y X L = b.progressionCount H m A y ⌈X⌉₊ (⌈X+L⌉₊-⌈X⌉₊) := by
  classical
  unfold progressionCountReal progressionCount
  symm
  let a := ⌈X⌉₊
  let d := ⌈X+L⌉₊
  apply Finset.card_bij (fun j _ => a+j)
  · intro j hj
    obtain ⟨hk,hq⟩ := Finset.mem_filter.mp hj
    have hlt : j<d-a := Finset.mem_range.mp hk
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega,by omega⟩,hq⟩
  · intro j _ k _ h
    exact Nat.add_left_cancel h
  · intro j hj
    obtain ⟨hj0,hj1⟩ := Finset.mem_filter.mp hj
    obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hj0
    have hs : a+(j-a)=j := by omega
    refine ⟨j-a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩,hs⟩
    rwa [hs]

noncomputable def gelfondMainInterval (b : Base) (H m A y : Nat) (L : ℝ) : ℝ :=
  if y%(b.progressionObstruction H m)=(b.q*A)%(b.progressionObstruction H m)
  then (b.progressionObstruction H m:ℝ)*L/((H:ℝ)*(m:ℝ)) else 0

theorem gelfondMainInterval_nat (b : Base) (H m A y L : Nat) :
    b.gelfondMainInterval H m A y L=b.gelfondMainReal H m A y L := rfl

theorem ceil_interval_count_error (X L : ℝ) (hX : 0≤X) (hL : 2≤L) :
    let N := ⌈X+L⌉₊-⌈X⌉₊
    0<N ∧ (N:ℝ)≤2*L ∧ |(N:ℝ)-L|≤1 := by
  let a := ⌈X⌉₊
  let d := ⌈X+L⌉₊
  have hx : 0≤X+L := by linarith
  have a1 : X≤(a:ℝ) := Nat.le_ceil _
  have a2 : (a:ℝ)<X+1 := Nat.ceil_lt_add_one hX
  have d1 : X+L≤(d:ℝ) := Nat.le_ceil _
  have d2 : (d:ℝ)<X+L+1 := Nat.ceil_lt_add_one hx
  have had : a<d := by exact_mod_cast (show (a:ℝ)<d by linarith)
  change 0<d-a ∧ ((d-a:Nat):ℝ)≤2*L ∧ |((d-a:Nat):ℝ)-L|≤1
  refine ⟨Nat.sub_pos_of_lt had,?_,?_⟩
  · rw [Nat.cast_sub (Nat.le_of_lt had)]
    linarith
  · rw [Nat.cast_sub (Nat.le_of_lt had)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Corollary 4.1 exactly on ordinary points of half-open real intervals:
incompatible residues never occur; compatible residues have the precise
main term with an exponent independent of the progression modulus H. -/
theorem gelfond_corollary_4_1 (b : Base) (hc : Nat.Coprime b.p b.q) (m : Nat) (hm : 0<m) :
    (∀ (H A y : Nat) (X L : ℝ),
        y%(b.progressionObstruction H m)≠(b.q*A)%(b.progressionObstruction H m) →
          b.progressionCountReal H m A y X L=0) ∧
    (∃ η : ℝ,0<η ∧ η≤1/2 ∧ ∀ H : Nat,0<H → ∃ C : ℝ,0≤C ∧ ∀ (A y : Nat) (X L : ℝ),
      0≤X → 2≤L →
      |(b.progressionCountReal H m A y X L:ℝ)-b.gelfondMainInterval H m A y L|≤C*L^(1-η)) := by
  constructor
  · intro H A y X L he
    rw [b.progressionCountReal_as_nat]
    exact b.progression_incompatible_count_zero H m A y _ _ he
  · obtain ⟨η,hη,hη',h⟩ := b.gelfond_integer_intervals hc m hm
    refine ⟨η,hη,hη',fun H hH=>?_⟩
    obtain ⟨C,hC,hN⟩ := h H hH
    let B := (b.progressionObstruction H m:ℝ)/((H:ℝ)*(m:ℝ))
    have hB : 0≤B := by dsimp [B]; positivity
    refine ⟨2*C+B,by positivity,fun A y X L hX hL => ?_⟩
    let N := ⌈X+L⌉₊-⌈X⌉₊
    let U := (b.progressionCountReal H m A y X L:ℝ)
    let Y := b.gelfondMainInterval H m A y N
    let Z := b.gelfondMainInterval H m A y L
    obtain ⟨hn,hN2,hN1⟩ := ceil_interval_count_error X L hX hL
    have h1 : |U-Y|≤C*(N:ℝ)^(1-η) := by
      simpa only [U,Y,N,b.progressionCountReal_as_nat,b.gelfondMainInterval_nat]
        using hN A y ⌈X⌉₊ N hn
    have h2 : |Y-Z|≤B := by
      unfold Y Z gelfondMainInterval
      split_ifs with hh
      · rw [show (b.progressionObstruction H m:ℝ)*(N:ℝ)/((H:ℝ)*(m:ℝ))-
             (b.progressionObstruction H m:ℝ)*L/((H:ℝ)*(m:ℝ))=B*((N:ℝ)-L) by unfold B; ring,
             abs_mul,abs_of_nonneg hB]
        simpa using mul_le_mul_of_nonneg_left hN1 hB
      · simpa only [sub_self,abs_zero] using hB
    have hs : 0≤1-η := by linarith
    have hs' : 1-η≤1 := by linarith
    have hLr : 0≤L := by linarith
    have hp : (N:ℝ)^(1-η)≤2*L^(1-η) := by
      calc
        _ ≤ (2*L)^(1-η) := Real.rpow_le_rpow (Nat.cast_nonneg _) hN2 hs
        _ = (2:ℝ)^(1-η)*L^(1-η) := Real.mul_rpow (by norm_num) hLr
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hLr _)
          exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs').trans_eq (Real.rpow_one _)
    have hb : B≤B*L^(1-η) := by
      have h1 := Real.one_le_rpow (show (1:ℝ)≤L by linarith) hs
      simpa using mul_le_mul_of_nonneg_left h1 hB
    change |U-Z|≤(2*C+B)*L^(1-η)
    calc
      _ ≤ |U-Y|+|Y-Z| := abs_sub_le _ _ _
      _ ≤ C*(2*L^(1-η))+B*L^(1-η) :=
          add_le_add (h1.trans (mul_le_mul_of_nonneg_left hp hC)) (h2.trans hb)
      _ = _ := by ring

#print axioms gelfond_corollary_4_1
end RationalBase.Base
