import RauzyN4.ReversingZipperCurve
import RauzyN4.Coverage
import RauzyN4.GraphDirectedComparison

/-! Finite affine arc systems with one, two or three children.
The common action H becomes contracting after sixteen original steps. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S]

structure Data (S : Type*) where
  lastIndex : S → Fin 3
  target : S → Fin 3 → S
  label : S → Fin 3 → Z4
  reverse : S → Fin 3 → Bool
  point : S → Fin 2 → R4
  point_plane : ∀ s k,point s k ∈ stablePlane
  first : ∀ s,branchAffine (label s 0)
    (point (target s 0) (if reverse s 0 then 1 else 0))=point s 0
  seam : ∀ s (j : Fin 2),branchAffine (label s j.castSucc)
    (point (target s j.castSucc) (if reverse s j.castSucc then 0 else 1))=
    branchAffine (label s j.succ)
      (point (target s j.succ) (if reverse s j.succ then 1 else 0))
  last : ∀ s,branchAffine (label s (lastIndex s))
    (point (target s (lastIndex s)) (if reverse s (lastIndex s) then 0 else 1))=point s 1

variable (D : Data S)

def denom (s : S) : ℝ := ((D.lastIndex s).val : ℝ)+1

theorem denom_pos (s : S) : 0<denom D s := by unfold denom; positivity

def signed (b : Bool) (t : Interval) : Interval := if b then flip t else t

theorem signed_continuous (b : Bool) : Continuous (signed b) := by
  cases b with
  | false => exact continuous_id
  | true => exact continuous_flip

def stretch (s : S) (j : Fin 3) (t : Interval) : Interval :=
  clamp (denom D s*(t:ℝ)-(j:ℝ))

theorem stretch_continuous (s : S) (j : Fin 3) : Continuous (stretch D s j) :=
  continuous_clamp.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

abbrev FunctionSpace := S → C(Interval,R4)
abbrev CurveSpace := {f : FunctionSpace (S := S) //
  (∀ s,f s leftEnd=D.point s 0 ∧ f s rightEnd=D.point s 1) ∧
  ∀ s t,f s t ∈ stablePlane}

theorem curveSpace_isClosed : IsClosed {f : FunctionSpace (S := S) |
    (∀ s,f s leftEnd=D.point s 0 ∧ f s rightEnd=D.point s 1) ∧ ∀ s t,f s t ∈ stablePlane} := by
  have he (s : S) (t : Interval) : Continuous (fun f : FunctionSpace (S := S) => f s t) :=
    (ContinuousEvalConst.continuous_eval_const t).comp (continuous_apply s)
  have h0 (s : S) := isClosed_eq (he s leftEnd) (continuous_const : Continuous (fun _ : FunctionSpace (S := S) => D.point s 0))
  have h1 (s : S) := isClosed_eq (he s rightEnd) (continuous_const : Continuous (fun _ : FunctionSpace (S := S) => D.point s 1))
  have hp (s : S) (t : Interval) := stablePlane_isClosed.preimage (he s t)
  convert (isClosed_iInter (fun s => (h0 s).inter (h1 s))).inter
    (isClosed_iInter fun s => isClosed_iInter fun t => hp s t) using 1
  ext f
  simp
  aesop

instance curveSpace_complete : CompleteSpace (CurveSpace D) :=
  (curveSpace_isClosed D).completeSpace_coe

def straightCurves : CurveSpace D := by
  let f : FunctionSpace (S := S) := fun s =>
    ⟨fun t => (1-(t:ℝ)) • D.point s 0+(t:ℝ) • D.point s 1,by fun_prop⟩
  refine ⟨f,?_,?_⟩
  · intro s
    constructor <;> simp [f,leftEnd,rightEnd]
  · intro s t
    change total ((1-(t:ℝ)) • D.point s 0+(t:ℝ) • D.point s 1)=0
    rw [total_add,total_smul,total_smul,D.point_plane s 0,D.point_plane s 1]
    ring

instance curveSpace_nonempty : Nonempty (CurveSpace D) := ⟨straightCurves D⟩

theorem signed_left_value (f : CurveSpace D) (s : S) (b : Bool) :
    f.val s (signed b leftEnd)=D.point s (if b then 1 else 0) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,flip_left]
  · exact (f.property.1 s).1
  · exact (f.property.1 s).2

theorem signed_right_value (f : CurveSpace D) (s : S) (b : Bool) :
    f.val s (signed b rightEnd)=D.point s (if b then 0 else 1) := by
  cases b <;> simp only [signed,Bool.false_eq_true,ite_false,ite_true,flip_right]
  · exact (f.property.1 s).2
  · exact (f.property.1 s).1

def piece (f : CurveSpace D) (s : S) (j : Fin 3) (t : Interval) : R4 :=
  branchAffine (D.label s j) (f.val (D.target s j)
    (signed (D.reverse s j) (stretch D s j t)))

def assemble (f : CurveSpace D) (s : S) (t : Interval) : R4 :=
  if (t:ℝ) ≤ 1/denom D s then piece D f s 0 t else
  if (t:ℝ) ≤ 2/denom D s then piece D f s 1 t else piece D f s 2 t

theorem piece_continuous (f : CurveSpace D) (s : S) (j : Fin 3) : Continuous (piece D f s j) :=
  (continuous_const.add continuous_H).comp ((f.val (D.target s j)).continuous.comp
    ((signed_continuous _).comp (stretch_continuous D s j)))

theorem assemble_continuous (f : CurveSpace D) (s : S) : Continuous (assemble D f s) := by
  have hd := denom_pos D s
  have hc : (1:ℝ)/denom D s ≤ 2/denom D s := div_le_div_of_nonneg_right (by norm_num) hd.le
  have hp : Continuous (fun t : Interval => if (t:ℝ) ≤ 2/denom D s
      then piece D f s 1 t else piece D f s 2 t) := by
    apply Continuous.if_le (piece_continuous D f s 1) (piece_continuous D f s 2) continuous_subtype_val continuous_const
    intro t ht
    have hdt : denom D s*(t:ℝ)=2 := by rw [ht]; field_simp
    have h1 : stretch D s 1 t=rightEnd := by simp only [stretch,hdt]; norm_num
    have h2 : stretch D s 2 t=leftEnd := by simp only [stretch,hdt]; norm_num
    simp only [piece,h1,h2,signed_right_value,signed_left_value]
    exact D.seam s 1
  apply Continuous.if_le (piece_continuous D f s 0) hp continuous_subtype_val continuous_const
  intro t ht
  have hdt : denom D s*(t:ℝ)=1 := by rw [ht]; field_simp
  have h0 : stretch D s 0 t=rightEnd := by simp only [stretch,hdt]; norm_num
  have h1 : stretch D s 1 t=leftEnd := by simp only [stretch,hdt]; norm_num
  rw [if_pos (by rw [ht]; exact hc)]
  simp only [piece,h0,h1,signed_right_value,signed_left_value]
  exact D.seam s 0

theorem assemble_left (f : CurveSpace D) (s : S) : assemble D f s leftEnd=D.point s 0 := by
  have hd := denom_pos D s
  have h0 : stretch D s 0 leftEnd=leftEnd := by simp [stretch,leftEnd]
  rw [assemble,if_pos (by change (0:ℝ) ≤ 1/denom D s; positivity)]
  rw [piece,h0,signed_left_value,D.first]

theorem assemble_right (f : CurveSpace D) (s : S) : assemble D f s rightEnd=D.point s 1 := by
  generalize he : D.lastIndex s=k
  fin_cases k
  · have hd : denom D s=1 := by norm_num [denom,he]
    have h0 : stretch D s 0 rightEnd=rightEnd := by norm_num [stretch,hd,rightEnd]
    rw [assemble,if_pos (by change (1:ℝ) ≤ 1/denom D s; rw [hd]; norm_num),piece,h0,signed_right_value]
    have h := D.last s
    norm_num [he] at h ⊢
    exact h
  · have hd : denom D s=2 := by norm_num [denom,he]
    have h1 : stretch D s 1 rightEnd=rightEnd := by norm_num [stretch,hd,rightEnd]
    rw [assemble,if_neg (by change ¬(1:ℝ) ≤ 1/denom D s; rw [hd]; norm_num),
      if_pos (by change (1:ℝ) ≤ 2/denom D s; rw [hd]; norm_num),piece,h1,signed_right_value]
    have h := D.last s
    norm_num [he] at h ⊢
    exact h
  · have hd : denom D s=3 := by norm_num [denom,he]
    have h2 : stretch D s 2 rightEnd=rightEnd := by norm_num [stretch,hd,rightEnd]
    rw [assemble,if_neg (by change ¬(1:ℝ) ≤ 1/denom D s; rw [hd]; norm_num),
      if_neg (by change ¬(1:ℝ) ≤ 2/denom D s; rw [hd]; norm_num),piece,h2,signed_right_value]
    have h := D.last s
    norm_num [he] at h ⊢
    exact h

def transform (f : CurveSpace D) : CurveSpace D :=
  ⟨fun s => ⟨assemble D f s,assemble_continuous D f s⟩,
    (fun s => ⟨assemble_left D f s,assemble_right D f s⟩),by
      intro s t
      dsimp [assemble,piece]
      split_ifs <;> change total (proj _+H _)=0 <;> rw [total_add,proj,total_P,H_mem_plane,add_zero]⟩

end RauzyN4.VariableZipper
