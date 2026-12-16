import RauzyN4.BingOriginalCapCrush
import RauzyN4.BingUniformCapErasure

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap
namespace RauzyN4.BingActualPaidCapModulus
open BingOriginalSphereRetraction BingOriginalFineSideFaces BingR148PullbackFaces
open BingOriginalTargetSeam BingTargetSeamPunctures BingUniformCapErasure
open R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

private theorem same_tail {A : AdjacentFaces} (T : Seam A) (p q : punctured A)
    (he : normalizedTail ((parameter A.R A.subdivision).symm p.val).val =
      normalizedTail ((parameter A.R A.subdivision).symm q.val).val) :
    (retract_away_poles T p).val = (retract_away_poles T q).val := by
  change parameter A.R A.subdivision ⟨_,_⟩ = parameter A.R A.subdivision ⟨_,_⟩
  apply congrArg (parameter A.R A.subdivision)
  apply Subtype.ext
  apply congrArg (lift T.t)
  exact congrArg _ he

private theorem tail_fixed_label (A : AdjacentFaces) (b : FixedInterval) (z : Triangle) :
    normalizedTail ((parameter A.R A.subdivision).symm (fixedLabel (b,z))).val = z.val := by
  let x : A.R.space := ⟨lift b.val z.val,(space_eq_stdBoundary A).symm.subset
    (lift_mem_stdBoundary ((by norm_num : (0:ℝ) ≤ 1/4).trans b.property.1)
      (b.property.2.trans (by norm_num)) z.property)⟩
  change normalizedTail ((parameter A.R A.subdivision).symm (parameter A.R A.subdivision x)).val = _
  rw [Homeomorph.symm_apply_apply]
  exact normalizedTail_lift (b.property.2.trans_lt (by norm_num)) z.val

/-- Inside the fixed middle cylinder the actual punctured-sphere retraction
changes only height and preserves the complete normalized angular coordinate. -/
theorem retract_fixed_label {A : AdjacentFaces} (T : Seam A) (b : FixedInterval) (z : Triangle)
    (hp : fixedLabel (b,z) ∈ punctured A) :
    (retract_away_poles T ⟨fixedLabel (b,z),hp⟩).val =
      fixedLabel (⟨T.t,by constructor <;> linarith [T.lower,T.l_lt,T.t_lt,T.upper]⟩,z) := by
  let c : FixedInterval := ⟨T.t,by constructor <;> linarith [T.lower,T.l_lt,T.t_lt,T.upper]⟩
  have lev : fixedLabel (c,z) ∈ level A T.t := fixedChart_height A (c,z)
  have same := same_tail T ⟨fixedLabel (b,z),hp⟩
    ⟨fixedLabel (c,z),level_subset_punctured T lev⟩
    ((tail_fixed_label A b z).trans (tail_fixed_label A c z).symm)
  exact same.trans (retract_away_poles_fixed T _ lev)

/-- A uniform scalar tolerance for the physical displacement of the prescribed
retraction, independent of target subdivision, level, and actual source stage. -/
theorem uniform_retract_budget {β : ℝ} (hβ : 0 < β) :
    ∃ σ ∈ Ioc (0 : ℝ) (1/12), ∀ (A : AdjacentFaces) (T : Seam A) (q : punctured A),
      |height A q.val - T.t| < σ →
      dist (e (retract_away_poles T q).val) (e q.val) < β := by
  obtain ⟨d,hd,hmod⟩ := uniform_vertical_modulus hβ
  let σ := min d (1/12)
  have hσ : 0 < σ := lt_min hd (by norm_num)
  have hσc : σ ≤ 1/12 := min_le_right _ _
  refine ⟨σ,⟨hσ,hσc⟩,?_⟩
  intro A T q hq
  obtain ⟨h₁,h₂⟩ := abs_lt.mp hq
  have hin : q.val ∈ band A (1/4) (3/4) := by
    change height A q.val ∈ Icc _ _
    constructor <;> linarith [T.lower,T.l_lt,T.t_lt,T.upper]
  obtain ⟨⟨b,z⟩,h⟩ := (fixedChart A).surjective ⟨q.val,hin⟩
  have eqn : fixedLabel (b,z) = q.val := congrArg Subtype.val h
  have hb : height A q.val = b.val := eqn ▸ fixedChart_height A (b,z)
  let c : FixedInterval := ⟨T.t,by constructor <;> linarith [T.lower,T.l_lt,T.t_lt,T.upper]⟩
  have qeq : q = ⟨fixedLabel (b,z),eqn.symm ▸ q.property⟩ := Subtype.ext eqn.symm
  rw [qeq,retract_fixed_label]
  apply hmod z c b
  change |T.t - b.val| < d
  rw [abs_sub_comm,← hb]
  exact hq.trans_le (min_le_left _ _)

end RauzyN4.BingActualPaidCapModulus
