import LiuLiuMath.CRC.SuspensionTopology
import LiuLiuMath.CRC.SuspensionTransitions

/-!
# Every circle class on a symbolic suspension is a winding class

The zero-dimensional base admits continuous real lifts by choosing two
branches on complementary clopen sets. Lifting over the full cylinder then
recovers the integer winding from the mismatch of the two ends.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open Set Topology
open scoped nonZeroDivisors
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X]

theorem lift_base [CompactSpace X] [ZeroDimensionalSpace X] (f : C(X,Circle)) :
    ∃ u : C(X,ℝ), ∀ x, (u x : Circle) = f x := by
  classical
  let a : ℝ := 1/2
  have hn : (a : Circle) ≠ 0 := by
    intro h
    have he : a = 0 := Cech.close_lifts (b := 0) h (by norm_num [a])
    norm_num [a] at he
  have hZ : IsClosed {x | f x = 0} := isClosed_eq f.continuous continuous_const
  have hU : IsOpen {x | f x ≠ (a : Circle)} := isOpen_ne_fun f.continuous continuous_const
  obtain ⟨D,hD,hZD,hDU⟩ := exists_clopen_of_closed_subset_open hZ hU
    (fun x hx => show f x ≠ (a : Circle) from (show f x = 0 from hx) ▸ hn.symm)
  let g (b : ℝ) (x : X) : ℝ := (AddCircle.equivIco (1 : ℝ) b (f x)).val
  have gc (b : ℝ) (x : X) (h : f x ≠ (b : Circle)) : ContinuousAt (g b) x :=
    continuous_subtype_val.continuousAt.comp
      ((AddCircle.continuousAt_equivIco 1 b h).comp f.continuous.continuousAt)
  let u (x : X) := if x ∈ D then g a x else g 0 x
  have uc : Continuous u := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ D
    · apply (gc a x (hDU hx)).congr
      filter_upwards [hD.isOpen.mem_nhds hx] with y hy
      exact (ite_eq_left hy).symm
    · apply (gc 0 x (fun he => hx (hZD he))).congr
      filter_upwards [hD.isClosed.isOpen_compl.mem_nhds hx] with y hy
      exact (ite_eq_right hy).symm
  refine ⟨⟨u,uc⟩,fun x => ?_⟩
  change (u x : Circle) = _
  unfold u
  split <;> exact AddCircle.coe_equivIco

theorem windClass_surjective [CompactSpace X] [ZeroDimensionalSpace X] (T : X → X)
    (hT : Continuous T) (r : Roof X) : Function.Surjective (windClass T r) := by
  intro c
  obtain ⟨f,rfl⟩ := (exponential (Space T r)).range.mkQ_surjective c
  let H : C(I × X,Circle) :=
    ⟨fun p => f (arc T r p.2 p.1),f.continuous.comp ((continuous_arc T r).comp continuous_swap)⟩
  let f₀ : C(X,Circle) :=
    ⟨fun x => H (0,x),H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  obtain ⟨u,hu⟩ := lift_base f₀
  have h₀ (x : X) : H (0,x) = (u x : Circle) := (hu x).symm
  have cov := AddCircle.isCoveringMap_coe (1 : ℝ)
  let F := cov.liftHomotopy H u h₀
  have hF (t : I) (x : X) : (F (t,x) : Circle) = f (arc T r x t) :=
    congrFun (cov.liftHomotopy_lifts H u h₀) (t,x)
  have hz (x : X) : ∃ n : ℤ, (n : ℝ) = F (1,x) - F (0,T x) := by
    apply Cech.integral_of_zero
    rw [AddCircle.coe_sub,hF,hF,seam,sub_self]
  choose w hw using hz
  have wc : Continuous w := by
    apply Int.isClosedEmbedding_coe_real.isEmbedding.continuous_iff.mpr
    rw [show (Int.cast : ℤ → ℝ) ∘ w = fun x => F (1,x) - F (0,T x) from funext hw]
    exact (F.continuous.comp (continuous_const.prodMk continuous_id)).sub
      (F.continuous.comp (continuous_const.prodMk hT))
  let v : C(X,ℤ) := ⟨w,wc⟩
  let G (p : X × I) : ℝ := F (p.2,p.1) - p.2.val * (v p.1 : ℝ)
  have gc : Continuous G := (F.continuous.comp continuous_swap).sub
    ((continuous_subtype_val.comp continuous_snd).mul ((real_cont v).comp continuous_fst))
  have gs (x : X) : G (x,1) = G (T x,0) := by
    change F (1,x) - 1 * (w x : ℝ) = F (0,T x) - 0 * (w (T x) : ℝ)
    rw [one_mul,zero_mul,sub_zero,hw,sub_sub_cancel]
  refine ⟨v,?_⟩
  change classMap _ (wind T r v) = classMap _ f
  rw [eq_comm, ← sub_eq_zero,← map_sub,class_zero_iff]
  refine ⟨descend T r G gc gs,fun p => ?_⟩
  obtain ⟨x,t,rfl⟩ := arc_surjective T r p
  rw [descend_arc,ContinuousMap.sub_apply,wind_arc]
  change ((F (t,x) - t.val * (v x : ℝ) : ℝ) : Circle) = _
  rw [AddCircle.coe_sub,hF]

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {σ : A → List A} (r : Roof (Subshift σ))

theorem inclusion_surjective : Function.Surjective (inclusion r) := by
  have h := IsLocalizedModule.map_surjective ℤ⁰ (integralLocal σ)
    (TensorProduct.mk ℤ ℚ (IntegralH1 (MappingTorus r)) 1)
    (windClass (symbolic σ).shift r) (windClass_surjective _ (continuous_shift σ) r)
  intro c
  obtain ⟨f,hf⟩ := h c
  exact ⟨(symbolic σ).differences.mkQ f,hf⟩

def circleEquiv : (symbolic σ).Coinvariants ≃ₗ[ℚ] H1 (MappingTorus r) :=
  LinearEquiv.ofBijective (inclusion r) ⟨inclusion_injective r,inclusion_surjective r⟩

end LiuLiuMath.CRC.Suspension
