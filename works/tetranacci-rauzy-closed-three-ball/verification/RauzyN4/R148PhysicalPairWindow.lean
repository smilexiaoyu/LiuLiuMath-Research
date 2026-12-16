import RauzyN4.R148OriginalStripTable
import RauzyN4.ColouredPairGeometry

/-! Actual pair contacts, with arbitrary integer displacement. The original
coding bound is applied before any restriction to the 37 stored displacements. -/

noncomputable section

namespace RauzyN4.R148PhysicalPairWindow

open Set Coloured R148SteppedSurfaceProjection R148OriginalStripTable

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

def CommonLevel (i : Colour) (q : Z4) (j : Colour) : Prop :=
  ∃ t : ℝ, (0 ≤ t ∧ t < R148SteppedSurfaceProjection.weight i) ∧
    (0 ≤ t+height q ∧ t+height q < R148SteppedSurfaceProjection.weight j)

def Physical (i : Colour) (q : Z4) (j : Colour) : Prop :=
  (Coloured.pairSet (i,q,j)).Nonempty ∧ CommonLevel i q j

theorem weight_le_one (i : Colour) : R148SteppedSurfaceProjection.weight i ≤ 1 := by
  have hh := (weight_bounds i).2
  have hi : hiWeight i ≤ 10000 := by fin_cases i <;> decide
  have hr : (hiWeight i : ℝ) ≤ 10000 := by exact_mod_cast hi
  linarith

theorem height_window {i j : Colour} {q : Z4} (hc : CommonLevel i q j) :
    |height q| < 1 := by
  obtain ⟨t,⟨h0,h1⟩,⟨h2,h3⟩⟩ := hc
  rw [abs_lt]
  constructor <;> linarith [weight_le_one i,weight_le_one j]

theorem codes_difference {i j : Colour} {q : Z4} (hc : (Coloured.pairSet (i,q,j)).Nonempty) :
    ∃ d e : Digits, originalCode e-originalCode d=P (latticeVec q) := by
  obtain ⟨x,hx⟩ := hc
  have xl : x ∈ originalTile := tile_subset i hx.1
  have xr : x-proj q ∈ originalTile := tile_subset j hx.2
  refine ⟨chosenCode (x-proj q),chosenCode x,?_⟩
  rw [chosenCode_value xl,chosenCode_value xr]
  change x - (x - proj q) = proj q
  abel

theorem spatial_window {i j : Colour} {q : Z4} (hc : (Coloured.pairSet (i,q,j)).Nonempty) :
    ∀ k, |P (latticeVec q) k| < 2 := by
  obtain ⟨d,e,he⟩ := codes_difference hc
  intro k
  rw [← he]
  exact coordinate_oscillation e d k

theorem lattice_window {i j : Colour} {q : Z4} (hp : Physical i q j) :
    ∀ k, |q k| ≤ 4 := by
  obtain ⟨d,e,he⟩ := codes_difference hp.1
  have hq : |expansion (latticeVec q)| ≤ 2 := by
    change |height q| ≤ 2
    linarith [height_window hp.2]
  exact intCarry_finite_bound hq he 0

private theorem child_level (t : ℝ) (e : Fin 7)
    (hl : 0 ≤ t ∧ t < R148SteppedSurfaceProjection.weight (edgeSource e)) :
    0 ≤ b*(t+(if edgeDigit e then 1 else 0)) ∧
      b*(t+(if edgeDigit e then 1 else 0)) < R148SteppedSurfaceProjection.weight (edgeTarget e) := by
  have hd : (0 : ℝ) ≤ if edgeDigit e then 1 else 0 := by split <;> norm_num
  refine ⟨mul_nonneg b_pos.le (add_nonneg hl.1 hd), ?_⟩
  calc
    b * (t + (if edgeDigit e then 1 else 0)) <
        b * (R148SteppedSurfaceProjection.weight (edgeSource e) +
          (if edgeDigit e then 1 else 0)) :=
      mul_lt_mul_of_pos_left
        (add_lt_add_of_lt_of_le hl.2 (le_refl (if edgeDigit e then (1 : ℝ) else 0))) b_pos
    _ ≤ R148SteppedSurfaceProjection.weight (edgeTarget e) := edge_weight_upper e

theorem physical_child {i j : Colour} {q : Z4} (hp : Physical i q j) :
    ∃ a z : Fin 7, edgeSource a=i ∧ edgeSource z=j ∧
      Physical (edgeTarget a) (carryNext q (edgeDigit z) (edgeDigit a)) (edgeTarget z) := by
  obtain ⟨⟨x,hx⟩,t,ht,hu⟩ := hp
  obtain ⟨a,z,haz,y,hy,_⟩ := pair_forward (i,q,j) hx
  have ha : edgeSource a=i := haz.1
  have hz : edgeSource z=j := haz.2
  refine ⟨a,z,ha,hz,⟨y,hy⟩,b*(t+(if edgeDigit a then 1 else 0)),?_,?_⟩
  · exact child_level t a (by simpa only [ha] using ht)
  · have ch := child_level (t+height q) z (by simpa only [hz] using hu)
    have he : height (carryNext q (edgeDigit z) (edgeDigit a)) =
        b*(height q+(if edgeDigit z then 1 else 0)-(if edgeDigit a then 1 else 0)) :=
      carryNext_expansion _ _ _
    have eq : b*(t+(if edgeDigit a then 1 else 0))+height (carryNext q (edgeDigit z) (edgeDigit a)) =
        b*(t+height q+(if edgeDigit z then 1 else 0)) := by rw [he]; ring
    rwa [eq]

theorem height_compatible_signs {i j : Colour} {q : Z4} (hc : CommonLevel i q j) :
    0 < highHeight (q+unitVec i) ∧ 0 < highHeight (unitVec j-q) := by
  obtain ⟨t,⟨h0,h1⟩,⟨h2,h3⟩⟩ := hc
  have hqa := (height_bounds (q+unitVec i)).2
  have hqb := (height_bounds (unitVec j-q)).2
  rw [height_addition,height_unitVec] at hqa
  rw [height_subtraction,height_unitVec] at hqb
  have hl : (0:ℝ) < (highHeight (q+unitVec i):ℝ) := by linarith
  have hu : (0:ℝ) < (highHeight (unitVec j-q):ℝ) := by linarith
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

def lowP : Fin 4 → ℤ := ![5187,2691,1396,724]
def highP : Fin 4 → ℤ := ![5188,2692,1397,725]

theorem perron_window (i : Fin 4) :
    (lowP i : ℝ) ≤ 10000 * perron i ∧ 10000 * perron i ≤ (highP i : ℝ) := by
  have h2l : (518790063675/10^12:ℝ)^2 ≤ b^2 := by gcongr <;> first | exact b_lower | norm_num
  have h2u : b^2 ≤ (518790063676/10^12:ℝ)^2 := by gcongr <;> first | exact b_upper | exact b_pos.le | positivity
  have h3l : (518790063675/10^12:ℝ)^3 ≤ b^3 := by gcongr <;> first | exact b_lower | norm_num
  have h3u : b^3 ≤ (518790063676/10^12:ℝ)^3 := by gcongr <;> first | exact b_upper | exact b_pos.le | positivity
  have h4l : (518790063675/10^12:ℝ)^4 ≤ b^4 := by gcongr <;> first | exact b_lower | norm_num
  have h4u : b^4 ≤ (518790063676/10^12:ℝ)^4 := by gcongr <;> first | exact b_upper | exact b_pos.le | positivity
  norm_num at h2l h2u h3l h3u h4l h4u
  fin_cases i <;> constructor <;>
    norm_num [lowP,highP,perron,Matrix.cons_val_two,Matrix.cons_val_three] <;>
    linarith only [b_lower,b_upper,h2l,h2u,h3l,h3u,h4l,h4u]

def mass (q : Z4) : ℤ := q 0+q 1+q 2+q 3
def coordLow (q : Z4) (k : Fin 4) : ℤ :=
  10000*q k - (if mass q < 0 then lowP k else highP k)*mass q
def coordHigh (q : Z4) (k : Fin 4) : ℤ :=
  10000*q k - (if mass q < 0 then highP k else lowP k)*mass q

theorem coord_bounds (q : Z4) (k : Fin 4) :
    (coordLow q k : ℝ) ≤ 10000*P (latticeVec q) k ∧
      10000*P (latticeVec q) k ≤ (coordHigh q k : ℝ) := by
  have eq : 10000*P (latticeVec q) k =
      10000*(q k : ℝ) - (10000*perron k)*(mass q : ℝ) := by
    simp [P,latticeVec,total,mass]
    <;> ring
  obtain ⟨lo,hi⟩ := perron_window k
  rw [eq]
  by_cases h : mass q < 0
  · have hm : (mass q : ℝ) ≤ 0 := by exact_mod_cast h.le
    simp only [coordLow,coordHigh,if_pos h,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact ⟨sub_le_sub_left (mul_le_mul_of_nonpos_right lo hm) _,
      sub_le_sub_left (mul_le_mul_of_nonpos_right hi hm) _⟩
  · have hm : 0 ≤ (mass q : ℝ) := by exact_mod_cast (le_of_not_gt h)
    simp only [coordLow,coordHigh,if_neg h,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
    exact ⟨sub_le_sub_left (mul_le_mul_of_nonneg_right hi hm) _,
      sub_le_sub_left (mul_le_mul_of_nonneg_right lo hm) _⟩

def spatialTest (q : Z4) : Bool :=
  decide (0 < highHeight (q+unitVec 0) ∧ 0 < highHeight (unitVec 0-q) ∧
    ∀ k : Fin 4, coordLow q k < 20000 ∧ -20000 < coordHigh q k)

theorem physical_spatialTest {i j : Colour} {q : Z4} (hp : Physical i q j) :
    spatialTest q = true := by
  apply decide_eq_true
  have hw := height_window hp.2
  have hz : CommonLevel 0 q 0 := by
    obtain ⟨t,⟨h0,h1⟩,⟨h2,h3⟩⟩ := hp.2
    exact ⟨t,⟨h0,h1.trans_le (weight_le_one i)⟩,⟨h2,h3.trans_le (weight_le_one j)⟩⟩
  obtain ⟨hl,hu⟩ := height_compatible_signs hz
  refine ⟨hl,hu,?_⟩
  intro k
  obtain ⟨a,z⟩ := abs_lt.mp (spatial_window hp.1 k)
  obtain ⟨l,u⟩ := coord_bounds q k
  have hl : (coordLow q k : ℝ) < 20000 := by linarith
  have hu : (-20000:ℝ) < (coordHigh q k:ℝ) := by linarith
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

end RauzyN4.R148PhysicalPairWindow

