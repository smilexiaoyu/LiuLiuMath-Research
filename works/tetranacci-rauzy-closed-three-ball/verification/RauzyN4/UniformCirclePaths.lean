import DifferentialGeometry.External.CanonicalTopology.Topology.LoopSpace.BasedCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Maps.Basic

/-! Uniform subdivision of the ACTUAL parameter circle. A finite family of
based paths descends with a pointwise equation on EVERY complete subinterval. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.UniformCirclePaths
open DifferentialGeometry.Topology
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

def circleCoordinate : AddCircle (1:ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
theorem coordinate_real (t : ℝ) : circleCoordinate (t : AddCircle (1:ℝ)) = Real.fourierChar t := by
  simp [circleCoordinate,AddCircle.homeomorphCircle_apply,AddCircle.toCircle_apply_mk,Real.fourierChar_apply']

def loopCircleMap {X : Type*} [TopologicalSpace X] {b : X} (p : Path b b) : C(Circle,X) :=
  (pathToCircle p).comp (circleCoordinate.symm : C(_, _))

theorem loopCircleMap_param {X : Type*} [TopologicalSpace X] {b : X}
    (p : Path b b) (t : unitInterval) : loopCircleMap p (Real.fourierChar (t:ℝ)) = p t := by
  rw [← coordinate_real (t:ℝ)]
  change pathToCircle p (circleCoordinate.symm (circleCoordinate _)) = _
  rw [Homeomorph.symm_apply_apply]
  exact pathToCircle_coe p t

@[simp] theorem loopCircleMap_one {X : Type*} [TopologicalSpace X] {b : X}
    (p : Path b b) : loopCircleMap p 1 = b := by
  have h := loopCircleMap_param p 0
  simpa using h

theorem circle_param_surjective (z : Circle) : ∃ t : unitInterval, Real.fourierChar (t:ℝ) = z := by
  obtain ⟨t,ht⟩ := unitInterval_to_loopCircle_surjective (circleCoordinate.symm z)
  refine ⟨t,?_⟩
  rw [← coordinate_real]
  exact (congrArg circleCoordinate ht).trans (circleCoordinate.apply_symm_apply z)

abbrev Interval (N : ℕ) := Icc (0:ℝ) (N:ℝ)

def segmentPoint (N : ℕ) (a : Fin N × unitInterval) : Interval N :=
  ⟨(a.1:ℝ)+(a.2:ℝ),by
    constructor
    · exact add_nonneg (Nat.cast_nonneg _) a.2.property.1
    · have hn : (a.1:ℝ)+1 ≤ (N:ℝ) := by exact_mod_cast a.1.isLt
      linarith [a.2.property.2]⟩

theorem continuous_segmentPoint (N : ℕ) : Continuous (segmentPoint N) := by
  have hk : Continuous (fun k : Fin N => (k:ℝ)) := continuous_of_discreteTopology
  exact ((hk.comp continuous_fst).add
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

theorem segments_cover : ∀ N : ℕ, 0 < N → Function.Surjective (segmentPoint N) := by
  intro N
  induction N with
  | zero => intro h; omega
  | succ n ih =>
    intro h x
    by_cases hn : n = 0
    · subst n
      let t : unitInterval := ⟨x.val,x.property.1,by simpa only [Nat.zero_add,Nat.cast_one] using x.property.2⟩
      refine ⟨(0,t),?_⟩
      apply Subtype.ext
      simp [segmentPoint,t]
    · by_cases hx : x.val ≤ (n:ℝ)
      · obtain ⟨⟨k,t⟩,he⟩ := ih (Nat.pos_of_ne_zero hn) ⟨x.val,x.property.1,hx⟩
        refine ⟨(k.castSucc,t),?_⟩
        apply Subtype.ext
        exact congrArg (fun y : Interval n => (y:ℝ)) he
      · have hb : x.val ≤ (n:ℝ)+1 := by simpa only [Nat.cast_add,Nat.cast_one] using x.property.2
        let t : unitInterval := ⟨x.val-(n:ℝ),by constructor <;> linarith⟩
        refine ⟨(Fin.last n,t),?_⟩
        apply Subtype.ext
        simp [segmentPoint,t]

def segmentMap (N : ℕ) : C(Fin N × unitInterval,Interval N) :=
  ⟨segmentPoint N,continuous_segmentPoint N⟩

theorem segment_quotient (N : ℕ) (hN : 0 < N) : IsQuotientMap (segmentMap N) :=
  (continuous_segmentPoint N).isClosedMap.isQuotientMap (continuous_segmentPoint N) (segments_cover N hN)

variable {X : Type*} [TopologicalSpace X] {b : X} (N : ℕ) (hN : 0 < N)
variable (paths : Fin N → Path b b)

def segmentValue : C(Fin N × unitInterval,X) :=
  ⟨fun a => paths a.1 a.2,by
    have hp : Continuous (fun k : Fin N => (paths k : C(unitInterval,X))) := continuous_of_discreteTopology
    exact continuous_eval.comp ((hp.comp continuous_fst).prodMk continuous_snd)⟩

theorem segmentValue_factors : Function.FactorsThrough (segmentValue N paths) (segmentMap N) := by
  rintro ⟨k,t⟩ ⟨l,u⟩ he
  have hv : (k:ℝ)+(t:ℝ) = (l:ℝ)+(u:ℝ) := congrArg Subtype.val he
  change paths k t = paths l u
  by_cases hk : k = l
  · subst l
    have ht : t = u := Subtype.ext (by linarith)
    rw [ht]
  · rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hk) with hkl | hlk
    · have hs : (k:ℝ)+1 ≤ (l:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hkl
      have ht : t = 1 := Subtype.ext (by change (t:ℝ)=1; linarith [t.property.2,u.property.1])
      have hu : u = 0 := Subtype.ext (by change (u:ℝ)=0; linarith [t.property.2,u.property.1])
      rw [ht,hu,Path.target,Path.source]
    · have hs : (l:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlk
      have ht : t = 0 := Subtype.ext (by change (t:ℝ)=0; linarith [u.property.2,t.property.1])
      have hu : u = 1 := Subtype.ext (by change (u:ℝ)=1; linarith [u.property.2,t.property.1])
      rw [ht,hu,Path.source,Path.target]

def intervalValue : C(Interval N,X) :=
  (segment_quotient N hN).lift (segmentValue N paths) (segmentValue_factors N paths)

theorem intervalValue_segment (k : Fin N) (t : unitInterval) :
    intervalValue N hN paths (segmentPoint N (k,t)) = paths k t := by
  exact congrArg (fun f : C(Fin N × unitInterval,X) => f (k,t))
    ((segment_quotient N hN).lift_comp (segmentValue N paths) (segmentValue_factors N paths))

def scaleParam : C(unitInterval,Interval N) :=
  ⟨fun t => ⟨(N:ℝ)*(t:ℝ),
    mul_nonneg (Nat.cast_nonneg N) t.property.1,
    by nlinarith [t.property.2,show (0:ℝ)≤N from Nat.cast_nonneg N]⟩,
    (continuous_const.mul continuous_subtype_val).subtype_mk _⟩

theorem scaleParam_zero : scaleParam N 0 = segmentPoint N (⟨0,hN⟩,0) := by
  apply Subtype.ext
  simp [scaleParam,segmentPoint]

theorem scaleParam_one : scaleParam N 1 = segmentPoint N (⟨N-1,by omega⟩,1) := by
  apply Subtype.ext
  change (N:ℝ)*1 = ((N-1:ℕ):ℝ)+1
  rw [mul_one]
  exact_mod_cast (show N=N-1+1 by omega)

def wholePath : Path b b where
  toContinuousMap := (intervalValue N hN paths).comp (scaleParam N)
  source' := by
    change intervalValue N hN paths (scaleParam N 0) = b
    rw [scaleParam_zero N hN,intervalValue_segment,Path.source]
  target' := by
    change intervalValue N hN paths (scaleParam N 1) = b
    rw [scaleParam_one N hN,intervalValue_segment,Path.target]

def circularWord : C(Circle,X) := loopCircleMap (wholePath N hN paths)

theorem circularWord_segment (k : Fin N) (t : unitInterval) :
    circularWord N hN paths (Real.fourierChar (((k:ℝ)+(t:ℝ))/(N:ℝ))) = paths k t := by
  have hpos : (0:ℝ)<N := by exact_mod_cast hN
  let s : unitInterval := ⟨((k:ℝ)+(t:ℝ))/(N:ℝ),by
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (le_of_lt hpos)
    · apply (div_le_one hpos).mpr
      exact (segmentPoint N (k,t)).property.2⟩
  have hs := loopCircleMap_param (wholePath N hN paths) s
  change loopCircleMap (wholePath N hN paths) (Real.fourierChar (s:ℝ)) = _
  rw [hs]
  change intervalValue N hN paths _ = _
  have he : (⟨(N:ℝ)*(s:ℝ),by constructor <;> nlinarith [s.property.1,s.property.2]⟩ : Interval N) =
      segmentPoint N (k,t) := by
    apply Subtype.ext
    dsimp [s,segmentPoint]
    exact mul_div_cancel₀ _ (ne_of_gt hpos)
  change scaleParam N s = segmentPoint N (k,t) at he
  rw [he,intervalValue_segment]


@[simp] theorem circularWord_one : circularWord N hN paths 1 = b :=
  loopCircleMap_one (wholePath N hN paths)

theorem circle_segments (hN : 0 < N) (z : Circle) :
    ∃ k : Fin N, ∃ t : unitInterval,
      Real.fourierChar (((k:ℝ)+(t:ℝ))/(N:ℝ)) = z := by
  have hn : (0:ℝ)<N := by exact_mod_cast hN
  obtain ⟨u,hu⟩ := circle_param_surjective z
  obtain ⟨⟨k,t⟩,he⟩ := segments_cover N hN (scaleParam N u)
  have hv : (k:ℝ)+(t:ℝ) = (N:ℝ)*(u:ℝ) := congrArg (fun x : Interval N => (x:ℝ)) he
  refine ⟨k,t,?_⟩
  rw [hv,mul_div_cancel_left₀ _ (ne_of_gt hn)]
  exact hu

end RauzyN4.UniformCirclePaths
