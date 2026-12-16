import RauzyN4.VariableZipperCurves

/-! Sixteen-step contraction on continuous families, with exact endpoint and
stable-plane constraints. The resulting family is fixed after ONE step. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.VariableZipper
open ReversingZipper
set_option maxHeartbeats 4000000
variable {S : Type*} [Fintype S] (D : Data S)

def select (s : S) (t : Interval) : Fin 3 :=
  if (t:ℝ) ≤ 1/denom D s then 0 else if (t:ℝ) ≤ 2/denom D s then 1 else 2

def nextParameter (s : S) (t : Interval) : Interval :=
  signed (D.reverse s (select D s t)) (stretch D s (select D s t) t)

theorem transform_eval (f : CurveSpace D) (s : S) (t : Interval) :
    (transform D f).val s t=branchAffine (D.label s (select D s t))
      (f.val (D.target s (select D s t)) (nextParameter D s t)) := by
  change assemble D f s t=_
  dsimp only [assemble,piece,nextParameter,select]
  split_ifs <;> rfl

theorem transform_difference (f g : CurveSpace D) (s : S) (t : Interval) :
    (transform D f).val s t-(transform D g).val s t=
      H (f.val (D.target s (select D s t)) (nextParameter D s t)-
         g.val (D.target s (select D s t)) (nextParameter D s t)) := by
  rw [transform_eval,transform_eval,branchAffine_difference]

/-- The same branch is followed for both functions: no loss accumulates in
intermediate noncontracting one-step norms. -/
theorem iterate_difference (n : ℕ) (f g : CurveSpace D) (s : S) (t : Interval) :
    ∃ z ∈ stablePlane,‖z‖ ≤ dist f g ∧
      ((transform D)^[n] f).val s t-((transform D)^[n] g).val s t=(H^[n]) z := by
  induction n generalizing s t with
  | zero =>
    refine ⟨f.val s t-g.val s t,stable_difference (f.property.2 s t) (g.property.2 s t),?_,rfl⟩
    rw [← dist_eq_norm]
    exact (ContinuousMap.dist_apply_le_dist t).trans (dist_le_pi_dist f.val g.val s)
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',transform_difference]
    obtain ⟨z,hz,hb,he⟩ := ih (D.target s (select D s t)) (nextParameter D s t)
    exact ⟨z,hz,hb,by rw [he,Function.iterate_succ_apply']⟩

theorem transform16_contracting : ContractingWith (1/9 : NNReal) ((transform D)^[16]) := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul ?_⟩
  intro f g
  change dist ((transform D)^[16] f).val ((transform D)^[16] g).val ≤ (1/9 : ℝ)*dist f.val g.val
  apply (dist_pi_le_iff (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro s
  apply (ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)).mpr
  intro t
  obtain ⟨z,hz,hb,he⟩ := iterate_difference D 16 f g s t
  rw [dist_eq_norm,he]
  exact (H_sixteen_norm hz).trans (mul_le_mul_of_nonneg_left hb (by norm_num))

def fixedFamily : CurveSpace D :=
  ContractingWith.fixedPoint ((transform D)^[16]) (transform16_contracting D)

theorem fixedFamily_one_step : transform D (fixedFamily D)=fixedFamily D := by
  have h16 : ((transform D)^[16]) (fixedFamily D)=fixedFamily D :=
    (transform16_contracting D).fixedPoint_isFixedPt
  apply (transform16_contracting D).fixedPoint_unique
  change ((transform D)^[16]) (transform D (fixedFamily D))=transform D (fixedFamily D)
  have hcomm : ((transform D)^[16]) (transform D (fixedFamily D))=
      transform D (((transform D)^[16]) (fixedFamily D)) := by
    rw [← Function.iterate_succ_apply,Function.iterate_succ_apply']
  rw [hcomm,h16]

def curve (s : S) : C(Interval,R4) := (fixedFamily D).val s

@[simp] theorem curve_left (s : S) : curve D s leftEnd=D.point s 0 := ((fixedFamily D).property.1 s).1
@[simp] theorem curve_right (s : S) : curve D s rightEnd=D.point s 1 := ((fixedFamily D).property.1 s).2

theorem curve_plane (s : S) (t : Interval) : curve D s t ∈ stablePlane :=
  (fixedFamily D).property.2 s t

theorem curve_selected (s : S) (t : Interval) :
    curve D s t=branchAffine (D.label s (select D s t))
      (curve D (D.target s (select D s t)) (nextParameter D s t)) := by
  have h := congrArg (fun f : CurveSpace D => f.val s t) (fixedFamily_one_step D)
  change (transform D (fixedFamily D)).val s t=curve D s t at h
  rw [transform_eval] at h
  exact h.symm

end RauzyN4.VariableZipper
