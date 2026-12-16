import RauzyN4.BingPaidCrossingCells
import Mathlib.Analysis.Normed.Module.Connected

noncomputable section
open Set Metric Topology
open scoped ContinuousMap

namespace RauzyN4.BingLocalUpdateOutside

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (terminal)
open BingTransversePrismPair (Space)
open BingShortAffineSlices (Height)
open BingPaidCrossingCells (Paid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false

private theorem antipode_dist {v : E} (hv : v ∈ A) : dist (-v) v = 2 := by
  have unit : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  rw [dist_comm, dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ v, norm_smul, unit, mul_one]
  norm_num [Real.norm_eq_abs]

/-- An inverse diameter strictly below the antipodal distance leaves a point
of the original sphere fixed by both supported local updates. -/
theorem antipode_survives {S T U : Set E} {H h k : E ≃ₜ E} {v x y : E}
    {ε w : ℝ} {Q : Space ≃ᵃ[ℝ] E} {a b : Height}
    (paid : Paid S T H x y ε Q a b U w) (bound : ε ≤ 8)
    (hv : v ∈ A) (image : H '' A = S) (mark : H v = x) (sep : Disjoint S T)
    (first : EqOn h id Uᶜ) (second : EqOn k id Uᶜ) :
    H (-v) ∈ S \ T ∧ H (-v) ∉ U ∧ (h.trans k) (H (-v)) = H (-v) ∧
      (h.trans k) '' S ≠ T := by
  have unit : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have negative : -v ∈ A := mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans unit)
  have old : H (-v) ∈ S := image.subset (mem_image_of_mem H negative)
  have offTarget : H (-v) ∉ T := Set.disjoint_left.mp sep old
  have xU : x ∈ U := paid.segment_in (left_mem_segment ℝ x y)
  have vU : v ∈ H.symm '' U := ⟨x, xU, (congrArg H.symm mark).symm.trans (H.symm_apply_apply _)⟩
  have offWindow : H (-v) ∉ U := by
    intro bad
    have nU : -v ∈ H.symm '' U := ⟨H (-v), bad, H.symm_apply_apply _⟩
    have impossible :=
      (dist_le_diam_of_mem paid.inverse_bounded nU vU).trans_lt paid.inverse_cost
    rw [antipode_dist hv] at impossible
    linarith
  have fixed : (h.trans k) (H (-v)) = H (-v) := by
    change k (h (H (-v))) = H (-v)
    exact (congrArg k (first offWindow)).trans (second offWindow)
  refine ⟨⟨old, offTarget⟩, offWindow, fixed, ?_⟩
  intro full
  exact offTarget (full.subset ⟨H (-v), old, fixed⟩)

/-- The connected old sphere cannot be covered by pairwise disjoint
open windows whose inverse diameters are strictly less than two. The
index set may be arbitrary. -/
theorem old_sphere_not_covered {ι : Type*} {S : Set E} {H : E ≃ₜ E} {v : E}
    {U : ι → Set E} (hv : v ∈ A) (image : H '' A = S)
    (openU : ∀ i, IsOpen (U i)) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (bounded : ∀ i, Bornology.IsBounded (H.symm '' U i))
    (cost : ∀ i, diam (H.symm '' U i) < 2) : ¬ S ⊆ ⋃ i, U i := by
  intro cover
  have model : IsPreconnected A := by
    apply isPreconnected_sphere
    apply Module.one_lt_rank_of_one_lt_finrank
    change 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
    norm_num [finrank_euclideanSpace_fin]
  have connected : IsPreconnected S :=
    image ▸ model.image H H.continuous.continuousOn
  have old : H v ∈ S := image.subset (mem_image_of_mem H hv)
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover old)
  let rest : Set E := ⋃ j : {j // j ≠ i}, U j.1
  have opRest : IsOpen rest := isOpen_iUnion fun j => openU j.1
  have separated : Disjoint (U i) rest :=
    Set.disjoint_iUnion_right.mpr fun j => apart (Ne.symm j.2)
  have two : S ⊆ U i ∪ rest := by
    intro z hz
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover hz)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  have contained : S ⊆ U i := connected.subset_left_of_subset_union
    (openU i) opRest separated two ⟨H v, old, hi⟩
  have unit : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
  have antipode : -v ∈ A := mem_sphere_zero_iff_norm.mpr ((norm_neg _).trans unit)
  have other : H (-v) ∈ S := image.subset (mem_image_of_mem H antipode)
  have inv₁ : v ∈ H.symm '' U i := ⟨H v, hi, H.symm_apply_apply _⟩
  have inv₂ : -v ∈ H.symm '' U i := ⟨H (-v), contained other, H.symm_apply_apply _⟩
  have distance := (dist_le_diam_of_mem (bounded i) inv₂ inv₁).trans_lt (cost i)
  rw [antipode_dist hv] at distance
  exact (lt_irrefl _) distance

/-- Two updates supported in the union of the same disjoint windows leave
a physical point of the old sphere outside the target sphere. -/
theorem disjoint_open_family_survives {ι : Type*} {S T : Set E} {H h k : E ≃ₜ E} {v : E}
    {U : ι → Set E} (hv : v ∈ A) (image : H '' A = S) (sep : Disjoint S T)
    (openU : ∀ i, IsOpen (U i)) (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (bounded : ∀ i, Bornology.IsBounded (H.symm '' U i))
    (cost : ∀ i, diam (H.symm '' U i) < 2)
    (first : EqOn h id (⋃ i, U i)ᶜ) (second : EqOn k id (⋃ i, U i)ᶜ) :
    ∃ z ∈ S \ T, z ∉ (⋃ i, U i) ∧ (h.trans k) z = z ∧ (h.trans k) '' S ≠ T := by
  obtain ⟨z, old, outside⟩ := Set.not_subset.mp
    (old_sphere_not_covered hv image openU apart bounded cost)
  have offTarget : z ∉ T := Set.disjoint_left.mp sep old
  have fixed : (h.trans k) z = z := (congrArg k (first outside)).trans (second outside)
  refine ⟨z, ⟨old, offTarget⟩, outside, fixed, ?_⟩
  intro eq
  exact offTarget (eq.subset ⟨z, old, fixed⟩)

/-- In particular, arbitrary finite glued families of paid local windows
leave some old sphere point unchanged when the local allowance is at most eight. -/
theorem paid_family_survives {ι : Type*} {S T : Set E} {H h k : E ≃ₜ E} {v : E}
    {U : ι → Set E} {x y : ι → E} {w : ι → ℝ} {Q : ι → (Space ≃ᵃ[ℝ] E)}
    {a b : ι → Height} {ε : ℝ}
    (paid : ∀ i, Paid S T H (x i) (y i) ε (Q i) (a i) (b i) (U i) (w i))
    (bound : ε ≤ 8) (hv : v ∈ A) (image : H '' A = S) (sep : Disjoint S T)
    (apart : Pairwise fun i j => Disjoint (U i) (U j))
    (first : EqOn h id (⋃ i, U i)ᶜ) (second : EqOn k id (⋃ i, U i)ᶜ) :
    ∃ z ∈ S \ T, z ∉ (⋃ i, U i) ∧ (h.trans k) z = z ∧ (h.trans k) '' S ≠ T :=
  disjoint_open_family_survives hv image sep (fun i => (paid i).open_window) apart
    (fun i => (paid i).inverse_bounded)
    (fun i => (paid i).inverse_cost.trans_le (by linarith)) first second

/-- Earlier and later terminal spheres of the actual inside history are
disjoint because the earlier filled ball lies in the later interior. -/
theorem actual_terminals_disjoint {o : E} (ho : o ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {budget : ℕ → ℝ} {F : ℕ → Frame o}
    (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1)))
    {i j : ℕ} (ij : i < j) : Disjoint (terminal s i) (terminal s j) := by
  obtain ⟨D, balls, fr, _, nested⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ho s
  change ∀ n, frontier (D n) = terminal s n at fr
  rw [← fr i, ← fr j]
  exact Set.disjoint_left.mpr fun _ hi hj =>
    hj.2 (nested i j ij ((balls i).isPolyhedron.isClosed.frontier_subset hi))

/-- For the paid cells on the actual nested terminals, the two local disk
updates leave the antipodal physical point of the old terminal unchanged. -/
theorem actual_antipode_survives {o : E} (ho : o ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {budget : ℕ → ℝ} {F : ℕ → Frame o}
    (s : ∀ n, BingLateCrossingMotion.Step o W budget n (F n) (F (n+1)))
    {i j : ℕ} (ij : i < j)
    {U : Set E} {H h k : E ≃ₜ E} {v x y : E} {ε w : ℝ}
    {Q : Space ≃ᵃ[ℝ] E} {a b : Height}
    (paid : Paid (terminal s i) (terminal s j) H x y ε Q a b U w) (bound : ε ≤ 8)
    (hv : v ∈ A) (image : H '' A = terminal s i) (mark : H v = x)
    (first : EqOn h id Uᶜ) (second : EqOn k id Uᶜ) :
    H (-v) ∈ terminal s i \ terminal s j ∧ H (-v) ∉ U ∧
      (h.trans k) (H (-v)) = H (-v) ∧ (h.trans k) '' terminal s i ≠ terminal s j :=
  antipode_survives paid bound hv image mark (actual_terminals_disjoint ho s ij) first second

end RauzyN4.BingLocalUpdateOutside
