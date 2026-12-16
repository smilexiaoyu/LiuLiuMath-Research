import RauzyN4.ClosedRimRelatorsCertified
import Mathlib.Topology.Maps.Basic
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Algebra.Ring.Commute

/-! First nontrivial actual rim: the literal benchmark p=1,n=0 nonorientable
 rim. The forward homeomorphism is the original circle squared, not an
 abstract classification or a chosen free-group equivalence. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
open LeanEval.Topology.ClassificationOfSurfaces
namespace RauzyN4.ProjectiveRimGeometry
open CanonicalRim CanonicalRimStandard ClosedRimEdges
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

abbrev Rim := NonorientableRim 1 0
abbrev q : C(Circle,Rim) := rimCircleMap (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)

theorem fourier_periodic : Function.Periodic Real.fourierChar 1 := by
  intro t
  rw [AddChar.map_add_eq_mul]
  simp [Real.fourierChar_apply']

theorem fourier_surjective : Function.Surjective Real.fourierChar := by
  intro z
  obtain ⟨a,ha⟩ := Circle.exp_surjective z
  refine ⟨a/(2*Real.pi),?_⟩
  change Circle.exp (2*Real.pi*(a/(2*Real.pi))) = z
  rw [mul_div_cancel₀ _ (ne_of_gt Real.two_pi_pos)]
  exact ha

/-- Every actual boundary point lies in one of the two marked semicircles. -/
theorem circle_two_arcs (z : Circle) :
    ∃ t : unitInterval, z = Real.fourierChar ((t:ℝ)/2) ∨
      z = Real.fourierChar ((1+(t:ℝ))/2) := by
  obtain ⟨a,ha⟩ := fourier_surjective z
  obtain ⟨u,hu,he⟩ := fourier_periodic.exists_mem_Ico₀ (by norm_num : (0:ℝ)<1) a
  have hzu : z = Real.fourierChar u := ha.symm.trans he
  by_cases h : u ≤ 1/2
  · let t : unitInterval := ⟨2*u,by constructor <;> linarith [hu.1]⟩
    refine ⟨t,Or.inl ?_⟩
    convert hzu using 1 <;> congr 1 <;> dsimp [t] <;> ring
  · let t : unitInterval := ⟨2*u-1,by constructor <;> linarith [hu.1,hu.2]⟩
    refine ⟨t,Or.inr ?_⟩
    convert hzu using 1 <;> congr 1 <;> dsimp [t] <;> ring

def square : C(Circle,Circle) := ⟨fun z => z^2,by fun_prop⟩
@[simp] theorem square_fourier (t : ℝ) : square (Real.fourierChar t) = Real.fourierChar (2*t) := by
  change (Real.fourierChar t)^2 = _
  rw [pow_two,← AddChar.map_add_eq_mul]
  congr 1;ring

theorem square_surjective : Function.Surjective square := by
  intro z
  obtain ⟨t,rfl⟩ := fourier_surjective z
  refine ⟨Real.fourierChar (t/2),?_⟩
  rw [square_fourier]
  congr 1;ring

/-- The raw generating relation preserves the actual complex square. -/
theorem raw_square_compatible {x y : Disk} (h : NonOrientableRel 1 0 x y) :
    (x:ℂ)^2 = (y:ℂ)^2 := by
  cases h with
  | a t i =>
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    have he : square (Real.fourierChar ((t:ℝ)/2)) =
        square (Real.fourierChar ((1+(t:ℝ))/2)) := by
      rw [square_fourier,square_fourier]
      have h0 : 2*((t:ℝ)/2) = (t:ℝ) := by ring
      have h1 : 2*((1+(t:ℝ))/2) = (t:ℝ)+1 := by ring
      rw [h0,h1,fourier_periodic]
    simpa [Complex.ClosedUnitDisc.bdyPtOfReal,square] using congrArg (fun z : Circle => (z:ℂ)) he
  | c t i => exact Fin.elim0 i

theorem square_factors : Function.FactorsThrough square q := by
  intro z w h
  have hgen := (boundary_identification_exact (NonOrientableRel 1 0)
    (nonorientable_boundaryOnly 1 0) z w).mp h
  have hs : ∀ x y : Disk, Relation.EqvGen (NonOrientableRel 1 0) x y →
      (x:ℂ)^2 = (y:ℂ)^2 := by
    intro x y h
    induction h with
    | rel x y h => exact raw_square_compatible h
    | refl x => rfl
    | symm x y h ih => exact ih.symm
    | trans x y z hxy hyz ihxy ihyz => exact ihxy.trans ihyz
  have he := hs (diskOfCircle z) (diskOfCircle w) hgen
  apply Subtype.ext
  exact he

def toCircle : C(Rim,Circle) :=
  (rimCircleMap_quotient (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)).lift square square_factors

@[simp] theorem toCircle_q (z : Circle) : toCircle (q z) = z^2 := by
  exact congrArg (fun f : C(Circle,Circle) => f z)
    ((rimCircleMap_quotient (NonOrientableRel 1 0) (nonorientable_boundaryOnly 1 0)).lift_comp square square_factors)

end RauzyN4.ProjectiveRimGeometry
