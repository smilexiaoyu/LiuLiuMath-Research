import LiuLiuMath.CRC.SuspensionTransitions
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# From circle homotopy classes to rational Čech cohomology

If a rational transition cocycle is a boundary after refinement, subtract the
vertex potentials. The adjusted real branches glue. Their residual error
modulo one is locally constant and therefore also lifts globally.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension.Cech
open Set Filter Topology
open scoped nonZeroDivisors
variable {X : Type*} [TopologicalSpace X] {f g : C(X,Circle)} {a b : cycles X}

lemma Represents.zero_exact (h : Represents (0 : C(X,Circle)) a) :
    a ∈ boundaries X := by
  obtain ⟨U,G,hG,hf,ha⟩ := h
  have hz (i : X) : ∃ n : ℤ, (n : ℝ) = G i i := integral_of_zero (hf i i (U.mem i))
  choose z hZ using hz
  have near (i : X) : ∃ V : Set X, IsOpen V ∧ i ∈ V ∧ V ⊆ U.sets i ∧
      ∀ p ∈ V, G i p = G i i := by
    have hc : ContinuousAt (G i) i := hG i i (U.mem i)
    have hb : ∀ᶠ p in 𝓝 i, |G i p - G i i| < 1 :=
      (hc.sub continuousAt_const).abs.eventually_lt continuousAt_const (by simp)
    obtain ⟨V,hV,ho,hv⟩ := mem_nhds_iff.mp ((U.isOpen i).eventually_mem (U.mem i) |>.and hb)
    refine ⟨V,ho,hv,fun p hp => (hV hp).1, fun p hp => ?_⟩
    apply close_lifts _ (hV hp).2
    rw [hf i p (hV hp).1,hf i i (U.mem i)]
    rfl
  choose V ho hm hs he using near
  refine ⟨⟨V,ho,hm⟩,fun i => (z i : ℚ), fun i j p hi hj => ?_⟩
  apply Rat.cast_injective (α := ℝ)
  rw [ha i j p (hs i hi) (hs j hj),he i p hi,he j p hj,Rat.cast_sub,
    Rat.cast_intCast,Rat.cast_intCast,hZ,hZ]

lemma Represents.unique (h : Represents f a) (k : Represents f b) :
    (boundaries X).mkQ a = (boundaries X).mkQ b := by
  have hd := h.sub k
  rw [sub_self] at hd
  rw [← sub_eq_zero,← map_sub,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
  exact hd.zero_exact

lemma represents_of_lift (u : C(X,ℝ)) (hu : ∀ x, (u x : Circle) = f x) :
    Represents f 0 :=
  ⟨full X,fun _ => u,fun _ _ _ => u.continuous.continuousAt,fun _ p _ => hu p,
    fun _ _ p _ _ => by change ((0 : ℚ) : ℝ) = u p - u p; rw [Rat.cast_zero,sub_self]⟩

lemma Represents.lift_of_exact (h : Represents f a) (ha : a ∈ boundaries X) :
    ∃ u : C(X,ℝ), ∀ x, (u x : Circle) = f x := by
  obtain ⟨U,G,hG,hf,ht⟩ := h
  obtain ⟨V,d,hd⟩ := ha
  let v (p : X) := G p p - (d p : ℝ)
  have local_eq (i p : X) (hp : p ∈ (U.meet V).sets i) : G i p - (d i : ℝ) = v p := by
    have e := ht i p p hp.1 (U.mem p)
    rw [hd i p p hp.2 (V.mem p),Rat.cast_sub] at e
    unfold v
    linarith
  have vc : Continuous v := by
    apply continuous_iff_continuousAt.mpr
    intro i
    apply ((hG i i (U.mem i)).sub (continuousAt_const (y := (d i : ℝ)))).congr
    filter_upwards [((U.meet V).isOpen i).mem_nhds ((U.meet V).mem i)] with p hp
    exact local_eq i p hp
  let e (p : X) : Circle := ((d p : ℝ) : Circle)
  have ec : IsLocallyConstant e := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro i
    filter_upwards [((U.meet V).isOpen i).mem_nhds ((U.meet V).mem i)] with p hp
    have h' := congrArg (fun x : ℝ => (x : Circle)) (local_eq i p hp)
    change ((G i p - (d i : ℝ) : ℝ) : Circle) = ((G p p - (d p : ℝ) : ℝ) : Circle) at h'
    rw [AddCircle.coe_sub,AddCircle.coe_sub,hf i p hp.1,hf p p (U.mem p)] at h'
    exact (sub_right_inj.mp h').symm
  have section_exists (z : Circle) : ∃ y : ℝ, (y : Circle) = z := by
    obtain ⟨y,_,hy⟩ := AddCircle.eq_coe_Ico z
    exact ⟨y,hy⟩
  choose s hs using section_exists
  refine ⟨⟨fun p => v p + s (e p),vc.add (ec.comp s).continuous⟩,fun p => ?_⟩
  change ((G p p - (d p : ℝ) + s (e p) : ℝ) : Circle) = f p
  rw [AddCircle.coe_add,AddCircle.coe_sub,hs,hf p p (U.mem p)]
  exact sub_add_cancel _ _

theorem Represents.zero_iff (h : Represents f a) :
    (boundaries X).mkQ a = 0 ↔ classMap X f = 0 := by
  rw [class_zero_iff]
  constructor
  · intro ha
    exact h.lift_of_exact ((Submodule.Quotient.mk_eq_zero _).mp ha)
  · rintro ⟨u,hu⟩
    exact (h.unique (represents_of_lift u hu)).trans (map_zero _)

variable (X) in
def transitions : C(X,Circle) →ₗ[ℤ] H X :=
  AddMonoidHom.toIntLinearMap {
    toFun := fun f => (boundaries X).mkQ (exists_rep f).choose
    map_zero' := by
      exact ((exists_rep 0).choose_spec.zero_iff).mpr (map_zero _)
    map_add' := by
      intro f g
      exact ((exists_rep (f+g)).choose_spec.unique
        ((exists_rep f).choose_spec.add (exists_rep g).choose_spec)).trans (map_add _ _ _) }

theorem transitions_zero (f : C(X,Circle)) :
    transitions X f = 0 ↔ classMap X f = 0 := (exists_rep f).choose_spec.zero_iff

variable (X) in
def integralComparison : IntegralH1 X →ₗ[ℤ] H X :=
  (exponential X).range.liftQ (transitions X) (by
    intro f h
    exact (transitions_zero f).mpr ((Submodule.Quotient.mk_eq_zero _).mpr h))

theorem integralComparison_injective : Function.Injective (integralComparison X) := by
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.ker_liftQ_eq_bot
  intro f h
  exact (Submodule.Quotient.mk_eq_zero _).mp ((transitions_zero f).mp h)

end LiuLiuMath.CRC.Suspension.Cech
