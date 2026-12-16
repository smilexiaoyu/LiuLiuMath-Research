import RauzyNonball.GeometryPerron
import RauzyNonball.GeometryCubical
import Mathlib.Data.Pi.Interval
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.NhdsWithin
import Mathlib.Topology.Order.DenselyOrdered

/-! The actual cubical upper set and its stepped frontier. -/

namespace RauzyNonball.Geometry

open Set Function
open scoped BigOperators Topology

variable {n : ℕ}

noncomputable def floorCorner (x : Fin n → ℝ) : Fin n → ℤ := fun i => ⌊x i⌋
noncomputable def bottomCorner (x : Fin n → ℝ) : Fin n → ℤ := fun i => ⌈x i⌉-1

def upperRegion (r : ℝ) (n : ℕ) : Set (Fin n → ℝ) :=
  {x | 0 ≤ cornerHeight r (floorCorner x)}

theorem cornerHeight_mono {r : ℝ} (hr : 0 < r) {z w : Fin n → ℤ} (hw : z ≤ w) :
    cornerHeight r z ≤ cornerHeight r w := by
  unfold cornerHeight height
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (show (z i:ℝ) ≤ (w i:ℝ) by exact_mod_cast hw i) (weight_pos hr i).le

@[simp] theorem cornerHeight_zero (r : ℝ) : cornerHeight r (0 : Fin n → ℤ) = 0 := by
  simp [cornerHeight, height]

theorem cube_mem_iff_box {z : Fin n → ℤ} {x : Fin n → ℝ} :
    x ∈ cubicalFace z ∅ ↔ bottomCorner x ≤ z ∧ z ≤ floorCorner x := by
  constructor
  · intro hx
    refine ⟨fun i => ?_,fun i => Int.le_floor.mpr (hx i).1⟩
    have h : ⌈x i⌉ ≤ z i+1 := Int.ceil_le.mpr (by exact_mod_cast (hx i).2.1)
    dsimp [bottomCorner]; omega
  · rintro ⟨hl,hu⟩ i
    have hh : ⌈x i⌉ ≤ z i+1 := by have h := hl i; dsimp [bottomCorner] at h; omega
    exact ⟨Int.le_floor.mp (hu i),by exact_mod_cast (Int.ceil_le.mp hh : x i ≤ (z i+1:ℤ)),
      by simp⟩

theorem bottom_le_floor (x : Fin n → ℝ) : bottomCorner x ≤ floorCorner x := by
  intro i
  have := Int.ceil_le_floor_add_one (x i)
  dsimp [bottomCorner,floorCorner]
  omega

theorem upperRegion_eq_cubes {r : ℝ} (hr : 0 < r) :
    upperRegion r n = ⋃ z : {z : Fin n → ℤ // 0 ≤ cornerHeight r z}, cubicalFace z.val ∅ := by
  ext x
  constructor
  · intro hx
    exact mem_iUnion.mpr ⟨⟨floorCorner x,hx⟩,cube_mem_iff_box.mpr ⟨bottom_le_floor x,le_rfl⟩⟩
  · intro hx
    obtain ⟨z,hz⟩ := mem_iUnion.mp hx
    exact z.property.trans (cornerHeight_mono hr (cube_mem_iff_box.mp hz).2)

theorem isClosed_upperRegion {r : ℝ} (hr : 0 < r) : IsClosed (upperRegion r n) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  let U := univ.pi fun i => Iio ((floorCorner x i:ℝ)+1)
  have hu : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Iio
  have hxu : x ∈ U := fun i _ => Int.lt_floor_add_one (x i)
  filter_upwards [hu.mem_nhds hxu] with y hy
  intro hyR
  apply hx
  apply le_trans hyR (cornerHeight_mono hr ?_)
  intro i
  have h : ⌊y i⌋ < floorCorner x i+1 := Int.floor_lt.mpr (by exact_mod_cast hy i (mem_univ i))
  change ⌊y i⌋ ≤ floorCorner x i
  omega

theorem mem_interior_upperRegion {r : ℝ} (hr : 0 < r) {x : Fin n → ℝ} :
    x ∈ interior (upperRegion r n) ↔ 0 ≤ cornerHeight r (bottomCorner x) := by
  constructor
  · intro hx
    let b := bottomCorner x
    let V := univ.pi fun i => Ioo (b i:ℝ) ((b i:ℝ)+1)
    have hcl : x ∈ closure V := by
      rw [show V = univ.pi (fun i => Ioo (b i:ℝ) ((b i:ℝ)+1)) from rfl, closure_pi_set]
      intro i _
      change x i ∈ closure (Ioo (b i:ℝ) ((b i:ℝ)+1))
      rw [closure_Ioo (by linarith)]
      have h := (cube_mem_iff_box.mpr ⟨le_rfl,bottom_le_floor x⟩ : x ∈ cubicalFace b ∅) i
      exact ⟨h.1,h.2.1⟩
    obtain ⟨y,hyI,hyV⟩ := (mem_closure_iff.mp hcl) _ isOpen_interior hx
    have hfloor : floorCorner y = b := by
      funext i
      exact Int.floor_eq_iff.mpr ⟨(hyV i (mem_univ i)).1.le,(hyV i (mem_univ i)).2⟩
    have hy : 0 ≤ cornerHeight r (floorCorner y) := interior_subset (s := upperRegion r n) hyI
    rwa [hfloor] at hy
  · intro hb
    let U := univ.pi fun i => Ioi (bottomCorner x i:ℝ)
    have hu : IsOpen U := isOpen_set_pi finite_univ fun _ _ => isOpen_Ioi
    have hxu : x ∈ U := by
      intro i _
      change ((⌈x i⌉-1:ℤ):ℝ) < x i
      push_cast
      linarith [Int.ceil_lt_add_one (x i)]
    exact mem_interior.mpr ⟨U,fun y hy => hb.trans (cornerHeight_mono hr
      fun i => Int.le_floor.mpr (hy i (mem_univ i)).le),hu,hxu⟩

theorem mem_frontier_upperRegion {r : ℝ} (hr : 0 < r) {x : Fin n → ℝ} :
    x ∈ frontier (upperRegion r n) ↔
      0 ≤ cornerHeight r (floorCorner x) ∧ cornerHeight r (bottomCorner x) < 0 := by
  rw [frontier, (isClosed_upperRegion hr).closure_eq, mem_diff, mem_interior_upperRegion hr, not_le]
  rfl

private theorem height_lower_neighbor (r : ℝ) (z : Fin n → ℤ) (i : Fin n) :
    cornerHeight r (Function.update z i (z i-1)) = cornerHeight r z - weight r i := by
  unfold cornerHeight height
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i),
      ← Finset.sum_erase_add (s := Finset.univ) (a := i) (f := fun j => weight r j * (z j:ℝ))
        (Finset.mem_univ i)]
  simp only [update_self, Int.cast_sub, Int.cast_one]
  have h : (∑ j ∈ Finset.univ.erase i, weight r j * ((update z i (z i-1) j:ℤ):ℝ)) =
      ∑ j ∈ Finset.univ.erase i, weight r j*(z j:ℝ) := by
    apply Finset.sum_congr rfl
    intro j hj
    rw [update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h]
  ring

/-- The stepped lower faces are precisely the frontier of the actual union of cubes. -/
theorem frontier_eq_stepped_faces {r : ℝ} (hr : 0 < r) (x : Fin n → ℝ) :
    x ∈ frontier (upperRegion r n) ↔
      ∃ (z : Fin n → ℤ) (i : Fin n), 0 ≤ cornerHeight r z ∧
        cornerHeight r z < weight r i ∧ x ∈ lowerFace z i := by
  rw [mem_frontier_upperRegion hr]
  constructor
  · rintro ⟨ht,hb⟩
    let a := bottomCorner x
    let b := floorCorner x
    let A := {z : Fin n → ℤ | z ∈ Icc a b ∧ 0 ≤ cornerHeight r z}
    have hf : A.Finite := (Set.finite_Icc a b).subset fun _ h => h.1
    have hne : A.Nonempty := ⟨b,⟨⟨bottom_le_floor x,le_rfl⟩,ht⟩⟩
    obtain ⟨z,hz,hm⟩ := Set.exists_min_image A (cornerHeight r) hf hne
    obtain ⟨⟨haz,hzb⟩,hz0⟩ := hz
    have he : ∃ i, a i < z i := by
      by_contra! h
      have hh : z = a := le_antisymm h haz
      rw [hh] at hz0
      exact hb.not_ge hz0
    obtain ⟨i,hi⟩ := he
    let w := update z i (z i-1)
    have hww : w ≤ z := by intro k; by_cases hk : k=i <;> simp [w,hk]
    have haw : a ≤ w := by
      intro k
      by_cases hk : k=i
      · subst k; simpa [w] using (show a i ≤ z i-1 by omega)
      · simpa [w,hk] using haz k
    have hneg : cornerHeight r w < 0 := by
      by_contra! hn
      have hh := hm w ⟨⟨haw,hww.trans hzb⟩,hn⟩
      rw [show cornerHeight r w = _ from height_lower_neighbor r z i] at hh
      linarith [weight_pos hr i]
    have hi' : ⌈x i⌉ ≤ z i := by change ⌈x i⌉-1 < z i at hi; omega
    have hxi := le_antisymm (Int.ceil_le.mp hi') (Int.le_floor.mp (hzb i))
    have hbox := cube_mem_iff_box.mpr ⟨haz,hzb⟩
    refine ⟨z,i,hz0,?_,fun k => ⟨(hbox k).1,(hbox k).2.1,?_⟩⟩
    · rw [show cornerHeight r w = _ from height_lower_neighbor r z i] at hneg
      linarith
    · intro hk; obtain rfl := Finset.mem_singleton.mp hk; exact hxi
  · rintro ⟨z,i,hz0,hzi,hx⟩
    have hbox := (cube_mem_iff_box (z := z) (x := x)).mp
      (fun k => ⟨(hx k).1,(hx k).2.1,by simp⟩)
    refine ⟨hz0.trans (cornerHeight_mono hr hbox.2), ?_⟩
    have hle : bottomCorner x ≤ update z i (z i-1) := by
      intro k
      by_cases hk : k=i
      · subst k; simp [bottomCorner,(hx i).2.2 (Finset.mem_singleton_self _)]
      · simpa [hk] using hbox.1 k
    have hh := cornerHeight_mono hr hle
    rw [height_lower_neighbor] at hh
    linarith

/-- Strict coordinatewise increase from the upper set lands in its interior. -/
theorem strict_upper_interior {r : ℝ} (hr : 0 < r) {x y : Fin n → ℝ}
    (hx : x ∈ upperRegion r n) (hxy : ∀ i, x i < y i) : y ∈ interior (upperRegion r n) := by
  apply (mem_interior_upperRegion hr).mpr
  apply le_trans hx (cornerHeight_mono hr ?_)
  intro i
  have h := Int.floor_lt_ceil_of_lt (hxy i)
  dsimp [floorCorner,bottomCorner]; omega

/-- Every line in a strictly positive direction crosses the stepped frontier exactly once. -/
theorem existsUnique_line_frontier {r : ℝ} (hr : 0 < r) [Nonempty (Fin n)]
    (x v : Fin n → ℝ) (hv : ∀ i, 0 < v i) :
    ∃! t : ℝ, x + t • v ∈ frontier (upperRegion r n) := by
  let line (t : ℝ) := x + t • v
  let B := ∑ i, (|x i|+1)/v i
  have bound (i : Fin n) : |x i|+1 ≤ B*v i := by
    apply (div_le_iff₀ (hv i)).mp
    exact Finset.single_le_sum (f := fun j => (|x j|+1)/v j) (fun j _ => div_nonneg (by positivity) (hv j).le) (Finset.mem_univ i)
  have htrue : line B ∈ upperRegion r n := by
    change 0 ≤ cornerHeight r (floorCorner (line B))
    rw [← cornerHeight_zero (n := n) r]
    apply cornerHeight_mono hr
    intro i
    apply Int.le_floor.mpr
    simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,Int.cast_zero]
    linarith [bound i, neg_abs_le (x i)]
  have hfalse : line (-B) ∉ upperRegion r n := by
    intro h
    have hn : cornerHeight r (floorCorner (line (-B))) < 0 := by
      unfold cornerHeight height
      apply Finset.sum_neg
      · intro i _
        apply mul_neg_of_pos_of_neg (weight_pos hr i)
        have hlf : ⌊(line (-B)) i⌋ < (0:ℤ) := by
          apply Int.floor_lt.mpr
          simp only [line,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Int.cast_zero,neg_mul]
          linarith [bound i, le_abs_self (x i)]
        change ((floorCorner (line (-B)) i : ℤ) : ℝ) < 0
        exact_mod_cast (show floorCorner (line (-B)) i < 0 from hlf)
      · exact Finset.univ_nonempty
    exact hn.not_ge h
  have hc : Continuous line := by dsimp [line]; fun_prop
  obtain ⟨t,ht⟩ := (nonempty_frontier_iff.mpr
    ⟨⟨B,htrue⟩,fun h => hfalse (show -B ∈ line ⁻¹' upperRegion r n by rw [h]; trivial)⟩ :
      (frontier (line ⁻¹' upperRegion r n)).Nonempty)
  have htf := hc.frontier_preimage_subset _ ht
  refine ⟨t,htf,fun s hs => ?_⟩
  have imp (a b : ℝ) (ha : line a ∈ frontier (upperRegion r n))
      (hb : line b ∈ frontier (upperRegion r n)) : ¬ a < b := by
    intro hh
    have hU := (mem_frontier_upperRegion hr).mp ha
    apply hb.2
    apply strict_upper_interior hr (x := line a) hU.1
    intro i
    change x i+a*v i < x i+b*v i
    linarith [mul_lt_mul_of_pos_right hh (hv i)]
  exact le_antisymm (le_of_not_gt (imp _ _ htf hs)) (le_of_not_gt (imp _ _ hs htf))

#print axioms upperRegion_eq_cubes
#print axioms frontier_eq_stepped_faces
#print axioms existsUnique_line_frontier
end RauzyNonball.Geometry
