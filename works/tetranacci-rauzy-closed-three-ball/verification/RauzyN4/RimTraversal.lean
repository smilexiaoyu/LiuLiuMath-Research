import RauzyN4.PinnedHatcherCircleFundamentalGroup
import RauzyN4.CanonicalRimUniversal
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Data.List.OfFn

/-! Literal boundary traversal, with the inverse-path convention that makes
written multiplication follow traversal order in Mathlib's fundamental group. -/
noncomputable section
open Set Topology
open scoped ContinuousMap
namespace RauzyN4.RimTraversal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {X : Type*} [TopologicalSpace X] {b : X}
def walkClass (p : Path b b) : FundamentalGroup X b :=
  Path.Homotopic.Quotient.mk p.symm

theorem walkClass_trans (p q : Path b b) :
    walkClass (p.trans q) = walkClass p * walkClass q := by
  change Path.Homotopic.Quotient.mk (p.trans q).symm =
    Path.Homotopic.Quotient.mk (q.symm.trans p.symm)
  rw [Path.trans_symm]
@[simp] theorem walkClass_symm (p : Path b b) : walkClass p.symm = (walkClass p)⁻¹ := rfl
@[simp] theorem walkClass_refl (b : X) : walkClass (Path.refl b) = 1 := rfl
theorem walkClass_homotopic {p q : Path b b} (h : p.Homotopic q) : walkClass p = walkClass q :=
  Path.Homotopic.Quotient.eq.mpr h.symm₂

def arc (f : C(ℝ,X)) (a c : ℝ) : Path (f a) (f c) :=
  (Path.segment a c).map f.continuous

theorem arc_concat (f : C(ℝ,X)) (a c d : ℝ) :
    ((arc f a c).trans (arc f c d)).Homotopic (arc f a d) := by
  have h : ((Path.segment a c).trans (Path.segment c d)).Homotopic (Path.segment a d) :=
    Path.Homotopic.Quotient.eq.mp (Subsingleton.elim _ _)
  simpa only [arc,Path.map_trans] using h.map f

def loopArc (f : C(ℝ,X)) (b : X) (a c : ℝ) (ha : f a = b) (hc : f c = b) : Path b b :=
  (arc f a c).cast ha.symm hc.symm
def arcClass (f : C(ℝ,X)) (b : X) (a c : ℝ) (ha : f a = b) (hc : f c = b) :
    FundamentalGroup X b := walkClass (loopArc f b a c ha hc)

theorem arcClass_concat (f : C(ℝ,X)) (b : X) (a c d : ℝ)
    (ha : f a = b) (hc : f c = b) (hd : f d = b) :
    arcClass f b a c ha hc * arcClass f b c d hc hd = arcClass f b a d ha hd := by
  rw [arcClass,arcClass,← walkClass_trans]
  apply walkClass_homotopic
  exact arc_concat f a c d

theorem arcClass_reverse (f : C(ℝ,X)) (b : X) (a c : ℝ)
    (ha : f a = b) (hc : f c = b) :
    arcClass f b c a hc ha = (arcClass f b a c ha hc)⁻¹ := by
  apply congrArg (fun p : Path b b => walkClass p)
  apply Path.ext
  funext t
  change f (Path.segment c a t) = f ((Path.segment a c).symm t)
  rw [Path.segment_symm]

@[simp] theorem arcClass_same (f : C(ℝ,X)) (b : X) (a : ℝ) (ha : f a = b) :
    arcClass f b a a ha ha = 1 := by
  have he : loopArc f b a a ha ha = Path.refl b := by
    apply Path.ext; funext t
    change f (Path.segment a a t) = b
    simpa only [Path.segment_same,Path.refl_apply] using ha
  rw [arcClass,he,walkClass_refl]

theorem arcClass_pointwise (f : C(ℝ,X)) (b : X) (a c d e : ℝ)
    (ha : f a = b) (hc : f c = b) (hd : f d = b) (he : f e = b)
    (h : ∀ t : unitInterval, f ((1-(t:ℝ))*a+(t:ℝ)*c) = f ((1-(t:ℝ))*d+(t:ℝ)*e)) :
    arcClass f b a c ha hc = arcClass f b d e hd he := by
  apply congrArg (fun p : Path b b => walkClass p)
  apply Path.ext; funext t
  change f (AffineMap.lineMap a c (t:ℝ)) = f (AffineMap.lineMap d e (t:ℝ))
  simpa only [AffineMap.lineMap_apply_module,smul_eq_mul] using h t

theorem telescoping_product {G : Type*} [Group G] (n : ℕ) (v : Fin (n+1) → G) :
    (List.ofFn (fun i : Fin n => (v i.castSucc)⁻¹ * v i.succ)).prod =
      (v 0)⁻¹ * v (Fin.last n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons]
    have ht := ih (fun i => v i.succ)
    simp only [Fin.succ_castSucc] at ht
    rw [ht]
    simp [mul_assoc]

def oneTurnClass : FundamentalGroup Circle (1:Circle) :=
  FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1))

/-- The explicit one-turn loop generates pi1 of the actual circle. -/
theorem oneTurn_generated (x : FundamentalGroup Circle (1:Circle)) :
    x ∈ Subgroup.zpowers (G := FundamentalGroup Circle (1:Circle)) oneTurnClass := by
  let e := Hatcher.Circle.fundamentalGroupEquivInt
  refine Subgroup.mem_zpowers_iff.mpr ⟨Multiplicative.toAdd (e x),?_⟩
  apply e.injective
  rw [map_zpow]
  have hg : e oneTurnClass = Multiplicative.ofAdd (1:ℤ) := by
    exact congrArg Multiplicative.ofAdd (Hatcher.Circle.windingNumberFun_loopOfInt_one)
  rw [hg]
  change Multiplicative.ofAdd ((Multiplicative.toAdd (e x)) • (1:ℤ)) = e x
  simp

/-- No choice of orientation in an abstract pi1(Circle)=Z equivalence is assumed. -/
theorem actual_meridian_normalClosure (R : CanonicalRim.Disk → CanonicalRim.Disk → Prop)
    (hR : CanonicalRim.BoundaryOnly R) :
    Subgroup.normalClosure {CanonicalRim.rimMeridian R hR} =
    Subgroup.normalClosure {FundamentalGroup.map (CanonicalRim.rimCircleMap R hR) 1
      (Path.Homotopic.Quotient.mk (Hatcher.Circle.loopOfInt 1))} := by
  exact (RimVanKampen.normalClosure_range_eq_normalClosure_singleton_of_zpowers
    (FundamentalGroup.map (CanonicalRim.rimCircleMap R hR) 1)
    CanonicalRim.circleGenerator CanonicalRim.circle_generated).symm.trans
    (RimVanKampen.normalClosure_range_eq_normalClosure_singleton_of_zpowers
      (FundamentalGroup.map (CanonicalRim.rimCircleMap R hR) 1) _ oneTurn_generated)

end RauzyN4.RimTraversal
