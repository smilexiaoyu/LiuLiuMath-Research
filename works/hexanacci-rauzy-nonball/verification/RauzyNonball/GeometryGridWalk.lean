import RauzyNonball.GeometryStrip
import Mathlib.Analysis.Convex.Topology
import Mathlib.Logic.Relation

/-! Uniform walks of genuine strip states in a bounded neighborhood of any segment. -/

namespace RauzyNonball.Geometry
open Set Relation
open scoped BigOperators

variable {p : ℕ}

def castCorner {n : ℕ} (z : Fin n → ℤ) : Fin n → ℝ := fun i => z i

private def tube (u : Fin p → ℤ) : Set (Fin (p+1) → ℝ) :=
  {x | ∀ i, |x i.succ - (u i:ℝ)| < 1}

private theorem isOpen_tube (u : Fin p → ℤ) : IsOpen (tube u) := by
  unfold tube
  rw [ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (((continuous_apply i.succ).sub continuous_const).abs) continuous_const

private theorem floor_tube (x : Fin (p+1) → ℝ) : x ∈ tube (fun i => ⌊x i.succ⌋) := by
  intro i
  rw [abs_lt]
  exact ⟨by linarith [Int.floor_le (x i.succ)], by linarith [Int.lt_floor_add_one (x i.succ)]⟩

private theorem height_segment {r : ℝ} {u v : Fin (p+1) → ℤ}
    (hu : InStrip r u) (hv : InStrip r v) {x : Fin (p+1) → ℝ}
    (hx : x ∈ segment ℝ (castCorner u) (castCorner v)) : 0 ≤ height r x ∧ height r x < 1 := by
  obtain ⟨a,b,ha,hb,hs,rfl⟩ := hx
  have h : height r (a • castCorner u + b • castCorner v) =
      a * cornerHeight r u + b * cornerHeight r v := by
    simp only [height,cornerHeight,castCorner,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
      Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  refine ⟨add_nonneg (mul_nonneg ha hu.1) (mul_nonneg hb hv.1),?_⟩
  have h₁ := mul_nonneg ha (sub_nonneg.mpr hu.2.le)
  have h₂ := mul_nonneg hb (sub_nonneg.mpr hv.2.le)
  rcases eq_or_lt_of_le ha with he | hap
  · have := mul_pos (show 0 < b by linarith) (sub_pos.mpr hv.2); nlinarith
  · have := mul_pos hap (sub_pos.mpr hu.2); nlinarith

/-- Quantitative error from straight-line interpolation to a nearby strip corner. -/
theorem lift_close_to_real_strip {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {x : Fin (p+1) → ℝ} (hx : 0 ≤ height r x ∧ height r x < 1)
    {u : Fin p → ℤ} (hu : ∀ i, |x i.succ - (u i:ℝ)| < 1) :
    ‖castCorner (stripLift r u)-x‖ ≤ (p:ℝ)+1 := by
  let w := stripLift r u
  have hw := stripLift_mem hroot u
  have hxsum : height r x = x 0 + ∑ i : Fin p, weight r i.succ * x i.succ := by
    simp [height, Fin.sum_univ_succ, weight_zero hroot]
  have hhead : (w 0:ℝ)-x 0 = cornerHeight r w - height r x +
      ∑ i : Fin p, weight r i.succ*(x i.succ-(u i:ℝ)) := by
    rw [cornerHeight_head_tail hroot,hxsum]
    simp only [w,lift_tail,tailHeight,mul_sub,Finset.sum_sub_distrib]
    ring
  have hsum : |∑ i : Fin p, weight r i.succ*(x i.succ-(u i:ℝ))| ≤ p := calc
    _ ≤ ∑ i : Fin p, |weight r i.succ*(x i.succ-(u i:ℝ))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin p, (1:ℝ) := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (weight_pos hr i.succ).le]
      simpa using mul_le_mul (weight_le_one hr.le hroot i.succ) (hu i).le (abs_nonneg _) zero_le_one
    _ = p := by simp
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ (p:ℝ)+1)).mpr
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change |(w 0:ℝ) - x 0| ≤ _
    rw [hhead]
    have h1 : |cornerHeight r w-height r x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [hw.1,hx.2],by linarith [hw.2,hx.1]⟩
    exact (abs_add_le _ _).trans (by linarith)
  · change |((stripLift r u j.succ : ℤ):ℝ) - x j.succ| ≤ _
    rw [lift_tail,abs_sub_comm]
    linarith [hu j, Nat.cast_nonneg (α := ℝ) p]

private theorem walk_inside_tube {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {x : Fin (p+1) → ℝ} {A : (Fin (p+1) → ℤ) → Prop}
    (ok : ∀ u, x ∈ tube u → A (stripLift r u)) {u v : Fin p → ℤ}
    (hu : x ∈ tube u) (hv : x ∈ tube v) :
    ReflTransGen (fun w w' => A w ∧ A w' ∧ nu (w-w') ≤ 1) (stripLift r u) (stripLift r v) := by
  classical
  let mix (s : Finset (Fin p)) (i : Fin p) := if i ∈ s then v i else u i
  have hmix (s : Finset (Fin p)) : x ∈ tube (mix s) := by
    intro i; by_cases h : i ∈ s <;> simp only [mix,h,if_true,if_false]
    · exact hv i
    · exact hu i
  have hwalk (s : Finset (Fin p)) :
      ReflTransGen (fun w w' => A w ∧ A w' ∧ nu (w-w') ≤ 1) (stripLift r u) (stripLift r (mix s)) := by
    induction s using Finset.induction_on with
    | empty => simpa [mix] using (ReflTransGen.refl (r := fun w w' => A w ∧ A w' ∧ nu (w-w') ≤ 1)
                                    (a := stripLift r u))
    | @insert k s hks ih =>
      apply ih.tail
      refine ⟨ok _ (hmix s),ok _ (hmix _),nu_stripLift_unit hr hroot k ?_ ?_⟩
      · intro i hi; simp [mix,hi]
      · simp only [mix,hks,Finset.mem_insert_self,if_false,if_true]
        have hu' := abs_lt.mp (hu k)
        have hv' := abs_lt.mp (hv k)
        have hlo : (-2:ℤ) < u k-v k := by exact_mod_cast
          (show (-2:ℝ) < (u k:ℝ)-(v k:ℝ) by linarith)
        have hhi : u k-v k < (2:ℤ) := by exact_mod_cast
          (show (u k:ℝ)-(v k:ℝ) < 2 by linarith)
        rw [abs_le]; omega
  simpa [mix] using hwalk Finset.univ

/-- Endpoints in the strip are joined by hinge-at-most-one steps; every visited
corner lies within p+1 in sup norm of the straight segment between the endpoints.
The bound is independent of their separation or the size of the lattice coordinates. -/
theorem strip_segment_walk {r : ℝ} (hr : 0 < r) (hroot : partialWeight r (p+1) = 1)
    {u v : Fin (p+1) → ℤ} (hu : InStrip r u) (hv : InStrip r v)
    (A : (Fin (p+1) → ℤ) → Prop)
    (ok : ∀ w, InStrip r w → (∃ x ∈ segment ℝ (castCorner u) (castCorner v),
      ‖castCorner w - x‖ ≤ (p:ℝ)+1) → A w) :
    ReflTransGen (fun w w' => A w ∧ A w' ∧ nu (w-w') ≤ 1) u v := by
  classical
  let S := segment ℝ (castCorner u) (castCorner v)
  let R (w w' : Fin (p+1) → ℤ) := A w ∧ A w' ∧ nu (w-w') ≤ 1
  let good (k : Fin p → ℤ) := ReflTransGen R u (stripLift r k)
  let V (a : Bool) := ⋃ k : {k : Fin p → ℤ // decide (good k) = a}, tube k.val
  have hV (a : Bool) : IsOpen (V a) := isOpen_iUnion fun k => isOpen_tube k.val
  have cover : S ⊆ V true ∪ V false := by
    intro x _
    let k (i : Fin p) := ⌊x i.succ⌋
    cases h : decide (good k) with
    | true => exact Or.inl (mem_iUnion.mpr ⟨⟨k,h⟩,floor_tube x⟩)
    | false => exact Or.inr (mem_iUnion.mpr ⟨⟨k,h⟩,floor_tube x⟩)
  have initial : (S ∩ V true).Nonempty := by
    refine ⟨castCorner u,left_mem_segment _ _ _,mem_iUnion.mpr ⟨⟨fun i => u i.succ,?_⟩,?_⟩⟩
    · apply decide_eq_true
      change ReflTransGen R u (stripLift r (fun i => u i.succ))
      rw [stripLift_tail_eq hroot u hu]
    · intro i; simp [castCorner]
  by_contra hend
  have final : (S ∩ V false).Nonempty := by
    refine ⟨castCorner v,right_mem_segment _ _ _,mem_iUnion.mpr ⟨⟨fun i => v i.succ,?_⟩,?_⟩⟩
    · apply decide_eq_false
      change ¬ ReflTransGen R u (stripLift r (fun i => v i.succ))
      simpa [stripLift_tail_eq hroot v hv] using hend
    · intro i; simp [castCorner]
  obtain ⟨x,hx,h1,h2⟩ := (convex_segment (𝕜 := ℝ) (castCorner u) (castCorner v)).isPreconnected
    _ _ (hV true) (hV false) cover initial final
  obtain ⟨k,hk⟩ := mem_iUnion.mp h1
  obtain ⟨j,hj⟩ := mem_iUnion.mp h2
  have reach : good k.val := of_decide_eq_true k.property
  have step := walk_inside_tube hr hroot (x := x) (A := A) (fun w hw => ok _ (stripLift_mem hroot _)
    ⟨x,hx,lift_close_to_real_strip hr hroot (height_segment hu hv hx) hw⟩) hk hj
  exact (of_decide_eq_false j.property) (reach.trans step)

#print axioms strip_segment_walk
end RauzyNonball.Geometry
