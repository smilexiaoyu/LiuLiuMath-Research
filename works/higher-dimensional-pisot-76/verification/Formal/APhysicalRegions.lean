import ALocalOccurrence
import AConcreteCross
import APhysicalBounds

/-! Choose complete copies of the two actual pairs. The point passed to
each region is normalized relative to the specified physical origin `w`. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete.Physical
open Hull.Trial
local notation "Q" => inflate (rule K)

/-- Take a complete level-(7+n) supertile over w. Inside it choose the
two-step AC prefix and then both fifth-level paths. The center and w pull
back to the same parent support at level seven, before the final n steps. -/
theorem paired_occurrence (n : ℕ) (w : P) {a b : P}
    (ha : Path (rule K) AC 5 AC a) (hb : Path (rule K) AC 5 AC b)
    (H : HasInput (rule K)) (U : Hull (rule K)) :
    ∃ s g : P, InBox C g ∧ w + Q n g = s + Q n (a + z) ∧
      CompleteSupertile (rule K) U.1 AC n (s + Q n a) ∧
      CompleteSupertile (rule K) U.1 AC n (s + Q n b) := by
  obtain ⟨i, t, q, hq, hw, hc⟩ := H.realize_at U.2 (7+n) w
  obtain ⟨u, hu⟩ := two_steps_AC K i
  have pa : Path (rule K) i 7 AC (Q 5 u + a) := hu.append ha
  have pb : Path (rule K) i 7 AC (Q 5 u + b) := hu.append hb
  obtain ⟨p, hp, hcenter⟩ := H.path_pull pa z_mem
  refine ⟨t + Q n (Q 5 u), Q 7 p - Q 7 q, center_bound hp hq, ?_, ?_, ?_⟩
  · rw [hw, ← inflate_comp, inflate_sub, hcenter]
    simp only [inflate_add]
    abel
  · intro j d hd
    simpa only [inflate_add, add_assoc] using hc.descend pa hd
  · intro j d hd
    simpa only [inflate_add, add_assoc] using hc.descend pb hd

private theorem region_position {w g s a : P} {n : ℕ}
    (he : w + Q n g = s + Q n (a + z)) (p : P) :
    w + Q n p = s + Q n a + Q n (z + (p - g)) := by
  rw [inflate_add] at he
  rw [show w = s + (Q n a + Q n z) - Q n g from eq_sub_iff_add_eq.mpr he]
  simp only [inflate_add, inflate_sub]
  abel

/-- The first pair has matching descendants throughout its normalized box. -/
theorem good_region (H : HasInput (rule K)) (U : Hull (rule K)) (n : ℕ) (w : P) :
    ∃ g : P, InBox C g ∧ ∀ p, Near (1/2) g p →
      ∃ (i : Label) (x : P), (i, x) ∈ U.1 ∧
        (i, x) ∈ (Hull.act (Q n returnVector) U).1 ∧ InBox 6 (x - (w + Q n p)) := by
  obtain ⟨s, g, hbound, he, ha, hb⟩ :=
    paired_occurrence n w (witness_a K) (witness_b K) H U
  refine ⟨g, hbound, fun p hp => ?_⟩
  obtain ⟨i, d, hd, hd'⟩ := H.descendant (m := AC) n (interior_subset (overlap_core hp).1)
  let a := point 1 (beta+1)
  have hret : point alpha (2*beta+1) = a + returnVector := by
    apply Complex.ext <;> simp [a, returnVector]
    ring
  refine ⟨i, s + Q n a + d, ha hd, ?_, anchor_bound (i := i) ?_⟩
  · rw [Hull.mem_act]
    have h := hb hd
    rw [hret, inflate_add] at h
    rw [show s + Q n a + d + Q n returnVector =
      s + (Q n a + Q n returnVector) + d by abel]
    exact h
  · rw [region_position he p]
    change s + Q n a + Q n (z + (p - g)) - (s + Q n a + d) ∈ K i
    rw [add_sub_add_left_eq_sub]
    exact hd'

/-- If a tile at x has its common interior point inside this complete
supertile, the covering descendant is that very tile, including its label. -/
theorem forced_descendant (H : HasInput (rule K)) (U : Hull (rule K))
    {n : ℕ} {b y x : P} {i : Label}
    (hc : CompleteSupertile (rule K) U.1 AC n b)
    (hx : (i, x) ∈ U.1) (hy : y ∈ K AC) (he : x + zStar = b + Q n y) :
    ∃ d, Path (rule K) AC n i d ∧ x = b + d := by
  obtain ⟨j, d, hd, hd'⟩ := H.descendant (m := AC) n hy
  have htile : (i, x) = (j, b + d) := by
    apply H.forced U.2 hx (hc hd) (x := x + zStar)
    · change x + zStar - x ∈ interior (K i)
      rw [add_sub_cancel_left]
      exact K_common_interior i
    · change x + zStar - (b + d) ∈ K j
      rw [he, add_sub_add_left_eq_sub]
      exact hd'
  obtain ⟨rfl, hx'⟩ := Prod.mk.inj htile
  exact ⟨d, hd, hx'⟩

/-- In the second region, every original anchor whose common interior
point is in the box is absent after the small shift, for every label. -/
theorem bad_region (H : HasInput (rule K)) (U : Hull (rule K)) (n : ℕ) (w : P) :
    ∃ g : P, InBox C g ∧ ∀ p, Near (1/2) g p →
      ∀ i x, (i, x) ∈ U.1 → x + zStar = w + Q n p →
        ∀ j, (j, x) ∉ (Hull.act (Q n returnVector) U).1 := by
  have pc : Path (rule K) AC 5 AC badLeft := witness_c K
  have pd : Path (rule K) AC 5 AC badRight := witness_d K
  obtain ⟨s, g, hbound, he, hc, hd⟩ := paired_occurrence n w pc pd H U
  refine ⟨g, hbound, ?_⟩
  intro p hp i x hx hxz j hj
  rw [Hull.mem_act] at hj
  have hpos := hxz.trans (region_position he p)
  obtain ⟨hleft, hright⟩ := overlap_core hp
  obtain ⟨u, hu, he₁⟩ := forced_descendant H U hc hx (interior_subset hleft) hpos
  have hpos' : x + Q n returnVector + zStar =
      s + Q n badRight + Q n (z + (p - g) - point 1 0) := by
    rw [add_right_comm x, hpos, ← witness_shift]
    simp only [inflate_sub]
    abel
  obtain ⟨v, hv, he₂⟩ := forced_descendant H U hd hj (interior_subset hright) hpos'
  apply permanent_witness hu hv
  apply add_left_cancel (a := s)
  calc
    s + (Q n badRight + v - Q n returnVector) =
        s + Q n badRight + v - Q n returnVector := by abel
    _ = x := by rw [← he₂, add_sub_cancel_right]
    _ = s + (Q n badLeft + u) := by rw [he₁, add_assoc]

end Aperiodic76.Concrete.Physical

#print axioms Aperiodic76.Concrete.Physical.paired_occurrence
#print axioms Aperiodic76.Concrete.Physical.good_region
#print axioms Aperiodic76.Concrete.Physical.forced_descendant
#print axioms Aperiodic76.Concrete.Physical.bad_region
