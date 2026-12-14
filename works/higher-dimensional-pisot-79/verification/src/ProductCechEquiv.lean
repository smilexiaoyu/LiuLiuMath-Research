import ProductCircle
import LiuLiuMath.CRC.SuspensionCechEquiv

/-! # Standard Čech first cohomology and product splitting

Authors: Chunqing Liu, Chuyu Liu.

`Cech.H` below is the pre-existing all-open-cover nerve cohomology.  All
comparisons are through proved equivalences; it is never redefined as a
finite matrix quotient.
-/

set_option autoImplicit false
noncomputable section

open LiuLiuMath.CRC.Suspension Topology
open scoped TensorProduct

namespace Pisot79.CechBridge

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z]

@[simp] theorem integralPull_id :
    integralPull (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := (exponential X).range.mkQ_surjective u
  rfl

@[simp] theorem integralPull_const (y : Y) :
    integralPull (ContinuousMap.const X y) = 0 := by
  apply LinearMap.ext
  intro u
  obtain ⟨f, rfl⟩ := (exponential Y).range.mkQ_surjective u
  change classMap X (f.comp (ContinuousMap.const X y)) = 0
  apply (class_zero_iff _).2
  exact ⟨ContinuousMap.const X (circleLog (f y)), fun _ => circleLog_lifts _⟩

@[simp] theorem circleH1Pull_id :
    circleH1Pull (ContinuousMap.id X) = LinearMap.id := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [circleH1Pull]
  | add a b ha hb => simp [ha, hb]

@[simp] theorem circleH1Pull_const (y : Y) :
    circleH1Pull (ContinuousMap.const X y) = 0 := by
  apply LinearMap.ext
  intro u
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a => simp [circleH1Pull]
  | add a b ha hb => simp [ha, hb]

@[simp] theorem circleH1Pull_comp_apply (p : C(Y, Z)) (q : C(X, Y)) (u : H1 Z) :
    circleH1Pull q (circleH1Pull p u) = circleH1Pull (p.comp q) u := by
  rw [circleH1Pull_comp]
  rfl

def firstProjection : C(X × Y, X) := ⟨Prod.fst, continuous_fst⟩
def secondProjection : C(X × Y, Y) := ⟨Prod.snd, continuous_snd⟩
def firstInclusion (y₀ : Y) : C(X, X × Y) :=
  ⟨fun x => (x, y₀), continuous_id.prodMk continuous_const⟩
def secondInclusion (x₀ : X) : C(Y, X × Y) :=
  ⟨fun y => (x₀, y), continuous_const.prodMk continuous_id⟩

@[simp] theorem firstProjection_firstInclusion (y₀ : Y) :
    (firstProjection : C(X × Y, X)).comp (firstInclusion y₀) = ContinuousMap.id X := rfl

@[simp] theorem firstProjection_secondInclusion (x₀ : X) :
    (firstProjection : C(X × Y, X)).comp (secondInclusion x₀) =
      ContinuousMap.const Y x₀ := rfl

@[simp] theorem secondProjection_firstInclusion (y₀ : Y) :
    (secondProjection : C(X × Y, Y)).comp (firstInclusion y₀) =
      ContinuousMap.const X y₀ := rfl

@[simp] theorem secondProjection_secondInclusion (x₀ : X) :
    (secondProjection : C(X × Y, Y)).comp (secondInclusion x₀) = ContinuousMap.id Y := rfl

def productSplit (x₀ : X) (y₀ : Y) : H1 (X × Y) →ₗ[ℚ] H1 X × H1 Y :=
  (circleH1Pull (firstInclusion y₀)).prod (circleH1Pull (secondInclusion x₀))

def productCombine : H1 X × H1 Y →ₗ[ℚ] H1 (X × Y) :=
  (circleH1Pull firstProjection).coprod (circleH1Pull secondProjection)

theorem productSplit_combine (x₀ : X) (y₀ : Y) (u : H1 X × H1 Y) :
    productSplit x₀ y₀ (productCombine u) = u := by
  rcases u with ⟨u, v⟩
  apply Prod.ext <;> simp [productSplit, productCombine]

theorem productCombine_split [CompactSpace X] [PreconnectedSpace X]
    [PreconnectedSpace Y] (x₀ : X) (y₀ : Y) (u : H1 (X × Y)) :
    productCombine (productSplit x₀ y₀ u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
      obtain ⟨f, rfl⟩ := (exponential (X × Y)).range.mkQ_surjective a
      change r ⊗ₜ[ℤ] classMap (X × Y)
          ((f.comp (firstInclusion y₀)).comp firstProjection) +
        r ⊗ₜ[ℤ] classMap (X × Y)
          ((f.comp (secondInclusion x₀)).comp secondProjection) =
        r ⊗ₜ[ℤ] classMap (X × Y) f
      rw [← TensorProduct.tmul_add]
      exact congrArg (fun a : IntegralH1 (X × Y) => r ⊗ₜ[ℤ] a)
        (product_class_decomposition x₀ y₀ f).symm
  | add a b ha hb => simp [ha, hb]

/-- Genuine first circle cohomology splits for compact connected products. -/
def circleH1ProductEquiv [CompactSpace X] [PreconnectedSpace X]
    [PreconnectedSpace Y] (x₀ : X) (y₀ : Y) :
    H1 (X × Y) ≃ₗ[ℚ] H1 X × H1 Y :=
  LinearEquiv.ofLinearMap (productSplit x₀ y₀) productCombine
    (LinearMap.ext (productSplit_combine x₀ y₀))
    (LinearMap.ext (productCombine_split x₀ y₀))

/-- The corresponding theorem for standard rational open-cover Čech H¹. -/
def cechProductEquiv [CompactSpace X] [T2Space X] [PreconnectedSpace X]
    [CompactSpace Y] [T2Space Y] [PreconnectedSpace Y] (x₀ : X) (y₀ : Y) :
    Cech.H (X × Y) ≃ₗ[ℚ] Cech.H X × Cech.H Y :=
  (Cech.comparisonEquiv (X × Y)).symm.trans
    ((circleH1ProductEquiv x₀ y₀).trans
      ((Cech.comparisonEquiv X).prodCongr (Cech.comparisonEquiv Y)))

section Quotient
variable {G : Type*} [Group G] [Fintype G] [MulAction G X]
  (q : OrbitQuotient G (X := X) (Y := Y))

/-- A standard Čech class on a finite orbit quotient is exactly an invariant
circle-cohomology class on the original compact space. -/
def cechEquivInvariants [CompactSpace Y] [T2Space Y] :
    Cech.H Y ≃ₗ[ℚ] q.invariantClasses :=
  (Cech.comparisonEquiv Y).symm.trans q.circleH1EquivInvariants

end Quotient
end Pisot79.CechBridge

#print axioms Pisot79.CechBridge.cechProductEquiv
#print axioms Pisot79.CechBridge.cechEquivInvariants
