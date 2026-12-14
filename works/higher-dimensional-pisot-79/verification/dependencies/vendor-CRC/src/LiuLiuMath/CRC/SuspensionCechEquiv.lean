import LiuLiuMath.CRC.SuspensionNerves
import LiuLiuMath.CRC.SuspensionIsomorphism
import LiuLiuMath.CRC.SuspensionCechBridge
import Mathlib.Topology.PartitionOfUnity

/-!
# The converse comparison on compact Hausdorff spaces

Pass to a finite subcover, clear denominators and average the transition
cocycle against a subordinate partition of unity to build a circle map.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open Set Topology
open scoped nonZeroDivisors

namespace Cech
variable {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]

omit [T2Space X] in
lemma finite_representative (x : H X) :
    ∃ (s : Finset X) (U : Family X s) (a : s → s → ℚ) (ha : Triangle U.sets a),
      nerveClass U ha = x := by
  classical
  obtain ⟨V,a,ha,rfl⟩ := nerve_surjective x
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover V.sets V.isOpen
    (fun p _ => mem_iUnion.mpr ⟨p,V.mem p⟩)
  have hc (p : X) : ∃ i : s, p ∈ V.sets i.val := by
    obtain ⟨i,hi,hp⟩ := mem_iUnion₂.mp (hs (mem_univ p))
    exact ⟨⟨i,hi⟩,hp⟩
  let U : Family X s := ⟨fun i => V.sets i.val,fun i => V.isOpen _,hc⟩
  let b (i j : s) := a i.val j.val
  have hb : Triangle U.sets b := fun i j k => ha i.val j.val k.val
  refine ⟨s,U,b,hb,nerve_eq_of_refinement hb ha U ?_⟩
  exact ⟨id,Subtype.val,fun _ => 0,fun _ => Subset.rfl,fun _ => Subset.rfl,
    fun i j _ _ _ => by change b i j - b i j = 0 - 0; rw [sub_self, sub_self]⟩

lemma realize_integral [Fintype ι] (U : Family X ι) {a : ι → ι → ℚ}
    (ha : Triangle U.sets a) (hz : ∀ i j, ∃ n : ℤ, (n : ℚ) = a i j) :
    ∃ f : C(X,Circle), transitions X f = nerveClass U ha := by
  obtain ⟨φ,hφ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ U.sets U.isOpen
    (fun p _ => mem_iUnion.mpr (U.cover p))
  let G (i : ι) (p : X) : ℝ := ∑ k, φ k p * (a i k : ℝ)
  have gc (i : ι) : Continuous (G i) := by
    unfold G
    exact continuous_finsetSum _ fun k _ => (φ k).continuous.mul continuous_const
  have diff (i j : ι) (p : X) (hi : p ∈ U.sets i) (hj : p ∈ U.sets j) :
      G i p - G j p = (a i j : ℝ) := by
    have hone : ∑ k, φ k p = 1 := by
      simpa only [finsum_eq_sum_of_fintype] using φ.sum_eq_one (mem_univ p)
    calc
      G i p - G j p = ∑ k, φ k p * (a i j : ℝ) := by
        unfold G
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases h : φ k p = 0
        · rw [h,zero_mul,zero_mul,zero_mul,sub_zero]
        have hk : p ∈ U.sets k := hφ k (subset_tsupport (φ k) h)
        rw [← mul_sub, ← Rat.cast_sub, ← ha i j k p hi hj hk, add_sub_cancel_right]
      _ = (a i j : ℝ) := by rw [← Finset.sum_mul,hone,one_mul]
  let f (p : X) : Circle := (G (U.index p) p : Circle)
  have hF (i : ι) (p : X) (hi : p ∈ U.sets i) : (G i p : Circle) = f p := by
    obtain ⟨n,hn⟩ := hz i (U.index p)
    unfold f
    rw [← sub_eq_zero,← AddCircle.coe_sub,diff i _ p hi (U.center.mem p),← hn,
      Rat.cast_intCast,circle_int]
  have fc : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply (circle_cont.comp (gc (U.index p))).continuousAt.congr
    filter_upwards [(U.center.isOpen p).mem_nhds (U.center.mem p)] with y hy
    exact hF _ y hy
  let F : C(X,Circle) := ⟨f,fc⟩
  have rep : Represents F (pull ha U.center U.index (fun _ => Subset.rfl)) :=
    ⟨U.center,fun i => G (U.index i),fun i _ _ => (gc _).continuousAt,
      fun i p hp => hF (U.index i) p hp,fun i j p hi hj =>
        (diff (U.index i) (U.index j) p hi hj).symm⟩
  exact ⟨F,(exists_rep F).choose_spec.unique rep⟩

theorem comparison_surjective : Function.Surjective (comparison X) := by
  classical
  intro x
  obtain ⟨s,U,a,ha,hx⟩ := finite_representative x
  obtain ⟨n,hn⟩ := IsLocalization.exist_integer_multiples_of_finite ℤ⁰
    (fun ij : s × s => a ij.1 ij.2)
  let q := (n.val : ℚ)
  have hq : q ≠ 0 := Int.cast_ne_zero.mpr (mem_nonZeroDivisors_iff_ne_zero.mp n.property)
  have ht : Triangle U.sets (q • a) := by
    intro i j k p hi hj hk
    change q • a i j + q • a j k = q • a i k
    rw [← smul_add,ha i j k p hi hj hk]
  have hz (i j : s) : ∃ z : ℤ, (z : ℚ) = (q • a) i j := by
    obtain ⟨z,hz⟩ := hn (i,j)
    refine ⟨z,?_⟩
    change (z : ℚ) = (n.val : ℚ) • a i j
    rw [Int.cast_smul_eq_zsmul ℚ]
    simpa only [eq_intCast] using hz
  obtain ⟨f,hf⟩ := realize_integral U ht hz
  refine ⟨q⁻¹ • rationalize X (classMap X f),?_⟩
  rw [map_smul,comparison_apply,hf,nerve_smul q ha ht,hx,inv_smul_smul₀ hq]

def comparisonEquiv (X : Type*) [TopologicalSpace X] [CompactSpace X] [T2Space X] :
    H1 X ≃ₗ[ℚ] H X :=
  LinearEquiv.ofBijective (comparison X) ⟨comparison_injective X,comparison_surjective⟩

end Cech

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
    {σ : A → List A} (r : Roof (Subshift σ))

def cechEquiv : (symbolic σ).Coinvariants ≃ₗ[ℚ] Cech.H (MappingTorus r) :=
  (circleEquiv r).trans (Cech.comparisonEquiv _)

theorem cech_finrank_eq :
    Module.finrank ℚ (symbolic σ).Coinvariants = Module.finrank ℚ (Cech.H (MappingTorus r)) :=
  (cechEquiv r).finrank_eq

end LiuLiuMath.CRC.Suspension
