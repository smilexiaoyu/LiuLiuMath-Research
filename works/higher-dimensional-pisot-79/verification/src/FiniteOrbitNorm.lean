import LiuLiuMath.CRC.SuspensionH1
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.TensorProduct.Map
import Mathlib.Topology.Maps.Basic
import Mathlib.Algebra.Group.Equiv.Basic

/-!
# Finite orbit norms for genuine circle cohomology

Authors: Chunqing Liu, Chuyu Liu.

This file works with the existing CRC circle-cohomology model
`Q ⊗ (C(X, R/Z) / exp C(X,R))`.  The comparison with standard open-cover
Čech cohomology is a theorem of `SuspensionCechEquiv`, not a definition made
by the present file.  The hypotheses below describe a topological orbit
quotient only; no cohomological conclusion is a structure field.
-/

set_option autoImplicit false
noncomputable section

open scoped BigOperators TensorProduct
open LiuLiuMath.CRC.Suspension Topology

namespace Pisot79.CechBridge

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

/-- Pullback on continuous maps, with its natural integral-linear structure. -/
def circlePull (q : C(X, Y)) : C(Y, Circle) →ₗ[ℤ] C(X, Circle) :=
  (ContinuousMap.compAddMonoidHom' q).toIntLinearMap

/-- Pullback in integral circle cohomology. -/
def integralPull (q : C(X, Y)) : IntegralH1 Y →ₗ[ℤ] IntegralH1 X :=
  (exponential Y).range.mapQ (exponential X).range (circlePull q) <| by
    rintro f ⟨u, rfl⟩
    exact ⟨u.comp q, rfl⟩

@[simp] theorem integralPull_class (q : C(X, Y)) (f : C(Y, Circle)) :
    integralPull q (classMap Y f) = classMap X (f.comp q) := rfl

/-- Rationalization of an actual integral linear map. -/
def rationalMap {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) : (ℚ ⊗[ℤ] A) →ₗ[ℚ] (ℚ ⊗[ℤ] B) :=
  (TensorProduct.map (LinearMap.id : ℚ →ₗ[ℤ] ℚ) f).toAddMonoidHom.toRatLinearMap

@[simp] theorem rationalMap_tmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →ₗ[ℤ] B) (r : ℚ) (a : A) :
    rationalMap f (r ⊗ₜ[ℤ] a) = r ⊗ₜ[ℤ] f a := rfl

def circleH1Pull (q : C(X, Y)) : H1 Y →ₗ[ℚ] H1 X := rationalMap (integralPull q)

@[simp] theorem circleH1Pull_class (q : C(X, Y)) (f : C(Y, Circle)) :
    circleH1Pull q (rationalize Y (classMap Y f)) =
      rationalize X (classMap X (f.comp q)) := rfl

theorem integralPull_comp (p : C(Y, Z)) (q : C(X, Y)) :
    integralPull (p.comp q) = (integralPull q).comp (integralPull p) := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := (exponential Z).range.mkQ_surjective u
  rfl

theorem circleH1Pull_comp (p : C(Y, Z)) (q : C(X, Y)) :
    circleH1Pull (p.comp q) = (circleH1Pull q).comp (circleH1Pull p) := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [circleH1Pull, integralPull_comp]
  | add a b ha hb => simp [ha, hb]

section Orbit

variable (G : Type*) [Group G] [Fintype G] [MulAction G X]

/-- Purely geometric data for a finite group orbit quotient. -/
structure OrbitQuotient where
  map : C(X, Y)
  isQuotientMap : IsQuotientMap map
  continuous_smul : ∀ g : G, Continuous (fun x : X => g • x)
  orbit_iff : ∀ x x' : X, map x = map x' ↔ ∃ g : G, x' = g • x

variable {G}

namespace OrbitQuotient

variable (q : OrbitQuotient G (X := X) (Y := Y))

def act (g : G) : C(X, X) := ⟨fun x => g • x, q.continuous_smul g⟩

@[simp] theorem act_apply (g : G) (x : X) : q.act g x = g • x := rfl

theorem quotient_smul (g : G) (x : X) : q.map (g • x) = q.map x :=
  ((q.orbit_iff x (g • x)).2 ⟨g, rfl⟩).symm

/-- Descend a continuous invariant function along the actual quotient map. -/
def descend {A : Type*} [TopologicalSpace A] (f : C(X, A))
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) : C(Y, A) := by
  let s : Y → X := fun y => Classical.choose (q.isQuotientMap.surjective y)
  have hs : ∀ y, q.map (s y) = y := fun y =>
    Classical.choose_spec (q.isQuotientMap.surjective y)
  have heq : (fun y => f (s y)) ∘ q.map = f := by
    funext x
    obtain ⟨g, hg⟩ := (q.orbit_iff x (s (q.map x))).1 (hs (q.map x)).symm
    change f (s (q.map x)) = f x
    rw [hg]
    exact hf g x
  refine ⟨fun y => f (s y), q.isQuotientMap.continuous_iff.mpr ?_⟩
  rw [heq]
  exact f.continuous

@[simp] theorem descend_map {A : Type*} [TopologicalSpace A] (f : C(X, A))
    (hf : ∀ g : G, ∀ x : X, f (g • x) = f x) (x : X) :
    q.descend f hf (q.map x) = f x := by
  unfold descend
  change f (Classical.choose (q.isQuotientMap.surjective (q.map x))) = f x
  obtain ⟨g, hg⟩ := (q.orbit_iff x
    (Classical.choose (q.isQuotientMap.surjective (q.map x)))).1
      (Classical.choose_spec (q.isQuotientMap.surjective (q.map x))).symm
  rw [hg]
  exact hf g x

variable {A : Type*} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]

def orbitSum (f : C(X, A)) : C(X, A) := ∑ g : G, f.comp (q.act g)

@[simp] theorem orbitSum_apply (f : C(X, A)) (x : X) :
    q.orbitSum f x = ∑ g : G, f (g • x) := by simp [orbitSum, act]

theorem orbitSum_invariant (f : C(X, A)) (g : G) (x : X) :
    q.orbitSum f (g • x) = q.orbitSum f x := by
  simp only [orbitSum_apply, ← mul_smul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ (fun _ => rfl)

def norm (f : C(X, A)) : C(Y, A) := q.descend (q.orbitSum f) (q.orbitSum_invariant f)

@[simp] theorem norm_map (f : C(X, A)) (x : X) :
    q.norm f (q.map x) = ∑ g : G, f (g • x) := by
  simp [norm]

def normHom : C(X, A) →+ C(Y, A) where
  toFun := q.norm
  map_zero' := by
    ext y
    obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
    simp
  map_add' f h := by
    ext y
    obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
    simp [Finset.sum_add_distrib]

def normLinear : C(X, A) →ₗ[ℤ] C(Y, A) := q.normHom.toIntLinearMap

theorem norm_comp (f : C(Y, A)) :
    q.norm (f.comp q.map) = Fintype.card G • f := by
  ext y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  simp [q.quotient_smul]

theorem norm_exponential (u : C(X, ℝ)) :
    q.norm (exponential X u) = exponential Y (q.norm u) := by
  ext y
  obtain ⟨x, rfl⟩ := q.isQuotientMap.surjective y
  change q.norm (exponential X u) (q.map x) = ((q.norm u (q.map x) : ℝ) : Circle)
  rw [q.norm_map, q.norm_map]
  change (∑ g : G, ((u (g • x) : ℝ) : Circle)) =
    (((∑ g : G, u (g • x)) : ℝ) : Circle)
  simp

/-- The actual finite-orbit norm descends through real lifts. -/
def integralNorm : IntegralH1 X →ₗ[ℤ] IntegralH1 Y :=
  (exponential X).range.mapQ (exponential Y).range q.normLinear <| by
    rintro f ⟨u, rfl⟩
    exact ⟨q.norm u, q.norm_exponential u |>.symm⟩

@[simp] theorem integralNorm_class (f : C(X, Circle)) :
    q.integralNorm (classMap X f) = classMap Y (q.norm f) := rfl

theorem integralNorm_pull (u : IntegralH1 Y) :
    q.integralNorm (integralPull q.map u) = Fintype.card G • u := by
  obtain ⟨f, rfl⟩ := (exponential Y).range.mkQ_surjective u
  change classMap Y (q.norm (f.comp q.map)) = Fintype.card G • classMap Y f
  rw [q.norm_comp, map_nsmul]

theorem pull_integralNorm (u : IntegralH1 X) :
    integralPull q.map (q.integralNorm u) = ∑ g : G, integralPull (q.act g) u := by
  obtain ⟨f, rfl⟩ := (exponential X).range.mkQ_surjective u
  change classMap X ((q.norm f).comp q.map) =
    ∑ g : G, classMap X (f.comp (q.act g))
  rw [← map_sum]
  congr 1
  ext x
  simp

def circleH1Norm : H1 X →ₗ[ℚ] H1 Y := rationalMap q.integralNorm

theorem circleH1Norm_pull (u : H1 Y) :
    q.circleH1Norm (circleH1Pull q.map u) = (Fintype.card G : ℚ) • u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      simp only [circleH1Norm, circleH1Pull, rationalMap_tmul, q.integralNorm_pull]
      simp [TensorProduct.tmul_smul, Nat.cast_smul_eq_nsmul]
  | add a b ha hb => simp [ha, hb, smul_add]

theorem pull_circleH1Norm (u : H1 X) :
    circleH1Pull q.map (q.circleH1Norm u) = ∑ g : G, circleH1Pull (q.act g) u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      simp only [circleH1Norm, circleH1Pull, rationalMap_tmul, q.pull_integralNorm]
      exact TensorProduct.tmul_sum _ _ _
  | add a b ha hb => simp [ha, hb, Finset.sum_add_distrib]

theorem circleH1Pull_injective : Function.Injective (circleH1Pull q.map) := by
  intro u v huv
  have h := congrArg q.circleH1Norm huv
  rw [q.circleH1Norm_pull, q.circleH1Norm_pull] at h
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hh := congrArg (fun a : H1 Y => (Fintype.card G : ℚ)⁻¹ • a) h
  simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using hh


/-- Fixed classes for the genuine geometric action on circle cohomology. -/
def invariantClasses : Submodule ℚ (H1 X) where
  carrier := {u | ∀ g : G, circleH1Pull (q.act g) u = u}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv g; simp [hu g, hv g]
  smul_mem' := by intro r u hu g; simp [hu g]

theorem pull_invariant (u : H1 Y) (g : G) :
    circleH1Pull (q.act g) (circleH1Pull q.map u) = circleH1Pull q.map u := by
  have h : q.map.comp (q.act g) = q.map := by
    ext x
    exact q.quotient_smul g x
  have hh := congrArg (fun f : H1 Y →ₗ[ℚ] H1 X => f u)
    (circleH1Pull_comp q.map (q.act g))
  simpa only [h, LinearMap.comp_apply] using hh.symm

def pullToInvariants : H1 Y →ₗ[ℚ] q.invariantClasses :=
  (circleH1Pull q.map).codRestrict q.invariantClasses q.pull_invariant

theorem pullToInvariants_surjective : Function.Surjective q.pullToInvariants := by
  intro u
  refine ⟨(Fintype.card G : ℚ)⁻¹ • q.circleH1Norm u, ?_⟩
  apply Subtype.ext
  change circleH1Pull q.map ((Fintype.card G : ℚ)⁻¹ • q.circleH1Norm u.val) = u.val
  rw [map_smul, q.pull_circleH1Norm]
  have hs : (∑ g : G, circleH1Pull (q.act g) u.val) = Fintype.card G • u.val := by
    have hu : ∀ g : G, circleH1Pull (q.act g) u.val = u.val := u.property
    simp only [hu]
    simp
  rw [hs, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  have hc : (Fintype.card G : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hc, one_smul]

/-- A proved finite-orbit transfer theorem, not an assumed cohomological field. -/
def circleH1EquivInvariants : H1 Y ≃ₗ[ℚ] q.invariantClasses :=
  LinearEquiv.ofBijective q.pullToInvariants
    ⟨fun u v h => q.circleH1Pull_injective (congrArg Subtype.val h),
      q.pullToInvariants_surjective⟩

end OrbitQuotient
end Orbit
end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.OrbitQuotient.circleH1EquivInvariants
