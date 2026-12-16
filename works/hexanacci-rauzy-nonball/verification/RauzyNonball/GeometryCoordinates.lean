import RauzyNonball.GeometryPerron
import RauzyNonball.Model
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.LocallyFinite

/-! Perron coordinates and finiteness of integer corners over compact sets. -/

namespace RauzyNonball.Geometry
open Set
open scoped BigOperators Topology Pointwise

noncomputable section
variable {n p : ℕ}

def heightLM (r : ℝ) (n : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun := height r
  map_add' x y := by simp [height,mul_add,Finset.sum_add_distrib]
  map_smul' a x := by
    change (∑ i, weight r i * (a*x i)) = a * ∑ i, weight r i * x i
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro _ _; ring

@[simp] theorem heightLM_apply (r : ℝ) (x : Fin n → ℝ) : heightLM r n x = height r x := rfl

private theorem height_vec_pos (p : ℕ) :
    0 < height (rho (p+1)) (perronVector (p+1)) :=
  Finset.sum_pos (fun i _ => mul_pos (weight_pos (rho_spec (Nat.succ_pos p)).1 i)
    (perronVector_pos i)) Finset.univ_nonempty

/-- Coordinates parallel and transverse to the right Perron eigenline. -/
def perronChart (p : ℕ) : (Fin (p+1) → ℝ) ≃ₗ[ℝ] Plane (p+1) × ℝ := by
  let n := p+1
  let f := heightLM (rho n) n
  let v := perronVector n
  let L := (project n).toLinearMap.prod f
  let G (s : Plane n × ℝ) := s.1.val + ((s.2 - f s.1.val)/f v) • v
  have hfv : f v ≠ 0 := (height_vec_pos p).ne'
  refine { L with invFun := G, left_inv := ?_, right_inv := ?_ }
  · intro x
    change (project n x).val + ((f x - f (project n x).val)/f v) • v = x
    rw [project_val,map_sub,map_smul]
    change x - (∑ i, x i) • v + ((f x-(f x-(∑ i, x i)*f v))/f v) • v = x
    rw [sub_sub_cancel,mul_div_cancel_right₀ _ hfv,sub_add_cancel]
  · rintro ⟨y,t⟩
    apply Prod.ext
    · change project n (y.val + ((t-f y.val)/f v) • v) = y
      rw [map_add,map_smul,project_plane,project_perronVector,smul_zero,add_zero]
    · change f (y.val + ((t-f y.val)/f v) • v) = t
      rw [map_add,map_smul,smul_eq_mul,div_mul_cancel₀ _ hfv]
      abel

@[simp] theorem perronChart_apply (p : ℕ) (x : Fin (p+1) → ℝ) :
    perronChart p x = (project (p+1) x, height (rho (p+1)) x) := rfl

theorem compact_integer_corners {n : ℕ} {C : Set (Fin n → ℝ)} (hC : IsCompact C) :
    {z : Fin n → ℤ | (fun i => (z i:ℝ)) ∈ C}.Finite := by
  obtain ⟨B,hB⟩ := hC.isBounded.exists_norm_le
  apply (Set.finite_Icc (fun _ : Fin n => -⌈B⌉) (fun _ => ⌈B⌉)).subset
  intro z hz
  have hi (i : Fin n) : |(z i:ℝ)| ≤ (⌈B⌉:ℝ) :=
    ((norm_le_pi_norm (fun i => (z i:ℝ)) i).trans (hB _ hz)).trans (Int.le_ceil B)
  exact ⟨fun i => by exact_mod_cast (abs_le.mp (hi i)).1,
         fun i => by exact_mod_cast (abs_le.mp (hi i)).2⟩

theorem finite_strip_over_compact {K : Set (Plane (p+1))} (hK : IsCompact K) :
    {z : Fin (p+1) → ℤ | InStrip (rho (p+1)) z ∧ project (p+1) (fun i => (z i:ℝ)) ∈ K}.Finite := by
  let e := (perronChart p).toContinuousLinearEquiv
  let C := e.symm '' (K ×ˢ Icc (0:ℝ) 1)
  have hc : IsCompact C := (hK.prod isCompact_Icc).image e.symm.continuous
  apply (compact_integer_corners hc).subset
  rintro z ⟨hs,hp⟩
  exact ⟨e (fun i => (z i:ℝ)),⟨hp,hs.1,hs.2.le⟩,e.symm_apply_apply _⟩

/-- A fixed compact displacement from projected strip corners gives a locally
finite family. This applies to the cubical faces and to the full path tiles. -/
theorem locallyFinite_of_compact_displacements {K : Set (Plane (p+1))} (hK : IsCompact K)
    (T : (Fin (p+1) → ℤ) → Set (Plane (p+1)))
    (h : ∀ z y, y ∈ T z → InStrip (rho (p+1)) z ∧
      ∃ q ∈ K, project (p+1) (fun i => (z i:ℝ)) + q = y) : LocallyFinite T := by
  intro y
  refine ⟨Metric.ball y 1,Metric.ball_mem_nhds y zero_lt_one,?_⟩
  let C := Metric.closedBall y 1 - K
  have hC : IsCompact C := by
    dsimp [C]
    rw [← Set.sub_image_prod]
    exact ((isCompact_closedBall y 1).prod hK).image (continuous_fst.sub continuous_snd)
  apply (finite_strip_over_compact hC).subset
  rintro z ⟨v,hv,hvy⟩
  obtain ⟨hs,q,hq,hvq⟩ := h z v hv
  exact ⟨hs, v,Metric.mem_closedBall.mpr (Metric.mem_ball.mp hvy).le,q,hq,
    by change v - q = _; rw [← hvq,add_sub_cancel_right]⟩

#print axioms perronChart
#print axioms finite_strip_over_compact
#print axioms locallyFinite_of_compact_displacements
end
end RauzyNonball.Geometry
