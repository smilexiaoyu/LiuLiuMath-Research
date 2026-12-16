import RauzyN4.Algebra

/-! A continuous curve for a three-map zipper, constructed by Banach's theorem.
The construction uses the full closed interval and checks both seams. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ReversingZipper
set_option maxHeartbeats 2000000

abbrev Interval := Icc (0 : ℝ) 1

def leftEnd : Interval := ⟨0,by constructor <;> norm_num⟩
def rightEnd : Interval := ⟨1,by constructor <;> norm_num⟩

def clamp (x : ℝ) : Interval := projIcc 0 1 (by norm_num) x

theorem continuous_clamp : Continuous clamp := continuous_projIcc (h := by norm_num)

@[simp] theorem clamp_left : clamp 0=leftEnd := by apply Subtype.ext; simp [clamp,leftEnd]
@[simp] theorem clamp_right : clamp 1=rightEnd := by apply Subtype.ext; simp [clamp,rightEnd]
@[simp] theorem clamp_coe (t : Interval) : clamp (t : ℝ)=t := projIcc_val _ t

def stretch (i : Fin 3) (t : Interval) : Interval := clamp (3*(t : ℝ)-(i : ℝ))

theorem continuous_stretch (i : Fin 3) : Continuous (stretch i) :=
  continuous_clamp.comp ((continuous_const.mul continuous_subtype_val).sub continuous_const)

def embed (i : Fin 3) (t : Interval) : Interval :=
  ⟨((t : ℝ)+(i : ℝ))/3,by
    have hi : (i : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by omega)
    have hi0 : (0 : ℝ) ≤ i := by positivity
    constructor <;> linarith [t.property.1,t.property.2]⟩

theorem continuous_embed (i : Fin 3) : Continuous (embed i) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.add continuous_const).div_const 3

@[simp] theorem stretch_embed (i : Fin 3) (t : Interval) : stretch i (embed i t)=t := by
  change clamp (3*(((t : ℝ)+(i : ℝ))/3)-(i : ℝ))=t
  have he : 3*(((t : ℝ)+(i : ℝ))/3)-(i : ℝ)=(t : ℝ) := by ring
  rw [he,clamp_coe]

def flip (t : Interval) : Interval := ⟨1-(t : ℝ),by constructor <;> linarith [t.property.1,t.property.2]⟩

theorem continuous_flip : Continuous flip :=
  (continuous_const.sub continuous_subtype_val).subtype_mk _

@[simp] theorem flip_left : flip leftEnd=rightEnd := by apply Subtype.ext; simp [flip,leftEnd,rightEnd]
@[simp] theorem flip_right : flip rightEnd=leftEnd := by apply Subtype.ext; simp [flip,leftEnd,rightEnd]
@[simp] theorem flip_flip (t : Interval) : flip (flip t)=t := by apply Subtype.ext; simp [flip]

def orient (i : Fin 3) (t : Interval) : Interval := if i=1 then flip t else t

@[simp] theorem orient_zero (t : Interval) : orient 0 t=t := by simp [orient]
@[simp] theorem orient_one (t : Interval) : orient 1 t=flip t := by simp [orient]
@[simp] theorem orient_two (t : Interval) : orient 2 t=t := by simp [orient]
@[simp] theorem orient_involutive (i : Fin 3) (t : Interval) : orient i (orient i t)=t := by
  by_cases hi : i=1 <;> simp [orient,hi]

theorem continuous_orient (i : Fin 3) : Continuous (orient i) := by
  change Continuous (fun t : Interval => if i=1 then flip t else t)
  by_cases hi : i=1
  · simp only [hi,ite_true]
    exact continuous_flip
  · simp only [hi,ite_false]
    exact continuous_id

theorem orient_dist (i : Fin 3) (t u : Interval) :
    |((orient i t : Interval) : ℝ)-(orient i u : ℝ)|=|(t : ℝ)-(u : ℝ)| := by
  by_cases hi : i=1
  · simp only [orient,hi,ite_true,flip]
    have he : (1-(t : ℝ))-(1-(u : ℝ))=-((t : ℝ)-(u : ℝ)) := by ring
    rw [he,abs_neg]
  · simp [orient,hi]

structure Data where
  maps : Fin 3 → R4 → R4
  ratio : NNReal
  ratio_lt_one : ratio < 1
  lipschitz : ∀ i, LipschitzWith ratio (maps i)
  p : R4
  q : R4
  first : maps 0 p=p
  seam01 : maps 0 q=maps 1 q
  seam12 : maps 1 p=maps 2 p
  last : maps 2 q=q

variable (D : Data)

abbrev CurveSpace := {f : C(Interval,R4) // f leftEnd=D.p ∧ f rightEnd=D.q}

theorem curveSpace_isClosed : IsClosed {f : C(Interval,R4) | f leftEnd=D.p ∧ f rightEnd=D.q} :=
  (isClosed_eq (ContinuousEvalConst.continuous_eval_const leftEnd) continuous_const).inter
    (isClosed_eq (ContinuousEvalConst.continuous_eval_const rightEnd) continuous_const)

instance curveSpace_complete : CompleteSpace (CurveSpace D) :=
  (curveSpace_isClosed D).completeSpace_coe

def straightCurve : CurveSpace D :=
  ⟨⟨fun t => (1-(t : ℝ)) • D.p+(t : ℝ) • D.q, by fun_prop⟩,by
    constructor <;> simp [leftEnd,rightEnd]⟩

instance curveSpace_nonempty : Nonempty (CurveSpace D) := ⟨straightCurve D⟩

def assemble (f : CurveSpace D) (t : Interval) : R4 :=
  if (t : ℝ) ≤ 1/3 then D.maps 0 (f.val (orient 0 (stretch 0 t)))
  else if (t : ℝ) ≤ 2/3 then D.maps 1 (f.val (orient 1 (stretch 1 t)))
  else D.maps 2 (f.val (orient 2 (stretch 2 t)))

theorem assemble_continuous (f : CurveSpace D) : Continuous (assemble D f) := by
  have hc (i : Fin 3) : Continuous (fun t => D.maps i (f.val (orient i (stretch i t)))) :=
    (D.lipschitz i).continuous.comp (f.val.continuous.comp ((continuous_orient i).comp (continuous_stretch i)))
  have hi : Continuous (fun t : Interval => if (t : ℝ) ≤ 2/3
      then D.maps 1 (f.val (orient 1 (stretch 1 t))) else D.maps 2 (f.val (orient 2 (stretch 2 t)))) := by
    apply Continuous.if_le (hc 1) (hc 2) continuous_subtype_val continuous_const
    intro t ht
    have h1 : stretch 1 t=rightEnd := by
      norm_num [stretch,ht]
    have h2 : stretch 2 t=leftEnd := by
      norm_num [stretch,ht]
    simp only [h1,h2,orient_one,orient_two,flip_right,f.property.1]
    exact D.seam12
  apply Continuous.if_le (hc 0) hi continuous_subtype_val continuous_const
  intro t ht
  have h0 : stretch 0 t=rightEnd := by
    norm_num [stretch,ht]
  have h1 : stretch 1 t=leftEnd := by
    norm_num [stretch,ht]
  simp only [if_pos (show (t : ℝ) ≤ 2/3 by rw [ht]; norm_num),h0,h1,
    orient_zero,orient_one,flip_left,f.property.2]
  exact D.seam01

theorem assemble_left (f : CurveSpace D) : assemble D f leftEnd=D.p := by
  have hs : stretch 0 leftEnd=leftEnd := by simp [stretch,leftEnd]
  simp only [assemble,leftEnd,show (0 : ℝ) ≤ 1/3 by norm_num,ite_true]
  change D.maps 0 (f.val (stretch 0 leftEnd))=D.p
  rw [hs,f.property.1,D.first]

theorem assemble_right (f : CurveSpace D) : assemble D f rightEnd=D.q := by
  have hs : stretch 2 rightEnd=rightEnd := by
    apply Subtype.ext
    norm_num [stretch,rightEnd,clamp,projIcc]
  simp only [assemble,rightEnd,show ¬(1 : ℝ) ≤ 1/3 by norm_num,
    show ¬(1 : ℝ) ≤ 2/3 by norm_num,ite_false]
  change D.maps 2 (f.val (stretch 2 rightEnd))=D.q
  rw [hs,f.property.2,D.last]

def transform (f : CurveSpace D) : CurveSpace D :=
  ⟨⟨assemble D f,assemble_continuous D f⟩,assemble_left D f,assemble_right D f⟩

theorem transform_contracting : ContractingWith D.ratio (transform D) := by
  refine ⟨D.ratio_lt_one,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist (transform D f).val (transform D g).val ≤ (D.ratio : ℝ)*dist f.val g.val
  apply (ContinuousMap.dist_le (mul_nonneg D.ratio.coe_nonneg dist_nonneg)).mpr
  intro t
  change dist (assemble D f t) (assemble D g t) ≤ _
  have hh (i : Fin 3) :
      dist (D.maps i (f.val (orient i (stretch i t)))) (D.maps i (g.val (orient i (stretch i t)))) ≤
        (D.ratio : ℝ)*dist f.val g.val := by
    calc
      _ ≤ (D.ratio : ℝ)*dist (f.val (orient i (stretch i t))) (g.val (orient i (stretch i t))) :=
        (D.lipschitz i).dist_le_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (ContinuousMap.dist_apply_le_dist _) D.ratio.coe_nonneg
  unfold assemble
  split_ifs <;> exact hh _

def fixedCurve : CurveSpace D := ContractingWith.fixedPoint (transform D) (transform_contracting D)

def curve : C(Interval,R4) := (fixedCurve D).val

@[simp] theorem curve_left : curve D leftEnd=D.p := (fixedCurve D).property.1
@[simp] theorem curve_right : curve D rightEnd=D.q := (fixedCurve D).property.2

theorem curve_fixed (t : Interval) : curve D t=assemble D (fixedCurve D) t := by
  have hh := (transform_contracting D).fixedPoint_isFixedPt
  have hv := congrArg (fun f : CurveSpace D => f.val t) hh
  exact hv.symm

theorem assemble_embed (f : CurveSpace D) (i : Fin 3) (t : Interval) :
    assemble D f (embed i t)=D.maps i (f.val (orient i t)) := by
  fin_cases i
  · change assemble D f (embed 0 t)=D.maps 0 (f.val t)
    have hc : ((embed 0 t : Interval) : ℝ) ≤ 1/3 := by
      simp only [embed,Fin.val_zero,Nat.cast_zero,add_zero]
      linarith [t.property.2]
    simp only [assemble,if_pos hc,stretch_embed,orient_zero]
  · change assemble D f (embed 1 t)=D.maps 1 (f.val (flip t))
    by_cases ht : (t : ℝ)=0
    · have htl : t=leftEnd := Subtype.ext ht
      subst t
      have he : ((embed 1 leftEnd : Interval) : ℝ)=1/3 := by simp [embed,leftEnd]
      have hs : stretch 0 (embed 1 leftEnd)=rightEnd := by
        norm_num [stretch,he]
      simp only [assemble,if_pos (show ((embed 1 leftEnd : Interval) : ℝ) ≤ 1/3 by rw [he]),hs,orient_zero,flip_left,f.property.2]
      exact D.seam01
    · have hc0 : ¬((embed 1 t : Interval) : ℝ) ≤ 1/3 := by
        simp only [embed,Fin.val_one,Nat.cast_one]
        have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        linarith
      have hc1 : ((embed 1 t : Interval) : ℝ) ≤ 2/3 := by
        simp only [embed,Fin.val_one,Nat.cast_one]
        linarith [t.property.2]
      simp only [assemble,if_neg hc0,if_pos hc1,stretch_embed,orient_one]
  · change assemble D f (embed 2 t)=D.maps 2 (f.val t)
    have hc0 : ¬((embed 2 t : Interval) : ℝ) ≤ 1/3 := by
      norm_num [embed]
      linarith [t.property.1]
    rw [assemble,if_neg hc0]
    by_cases ht : (t : ℝ)=0
    · have htl : t=leftEnd := Subtype.ext ht
      subst t
      have he : ((embed 2 leftEnd : Interval) : ℝ)=2/3 := by simp [embed,leftEnd]
      have hs : stretch 1 (embed 2 leftEnd)=rightEnd := by
        norm_num [stretch,he]
      simp only [if_pos (show ((embed 2 leftEnd : Interval) : ℝ) ≤ 2/3 by rw [he]),hs,orient_one,flip_right,f.property.1]
      exact D.seam12
    · have hc1 : ¬((embed 2 t : Interval) : ℝ) ≤ 2/3 := by
        norm_num [embed]
        have hp : 0 < (t : ℝ) := lt_of_le_of_ne t.property.1 (Ne.symm ht)
        linarith
      simp only [if_neg hc1,stretch_embed,orient_two]

theorem curve_embed (i : Fin 3) (t : Interval) : curve D (embed i t)=D.maps i (curve D (orient i t)) := by
  rw [curve_fixed,assemble_embed]
  rfl

end RauzyN4.ReversingZipper
