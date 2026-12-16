import DifferentialGeometry.Topology.PiecewiseLinear.DiskCrosscut
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic

/-! Whole literal tiles on both sides of a crosscut, and the finite
coordinate choices for all cuts of a staggered rectangular target. -/

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

private theorem whole_tiles_on_side {T : Type*} [Finite T]
    (tile : T → Set (EuclideanSpace ℝ (Fin 2))) {U V A : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsPLBall 2 U) (intersection : U ∩ V = A) (boundary : A ⊆ frontier U)
    (cover : U ⊆ ⋃ i, tile i) (closed : ∀ i, IsClosed (tile i))
    (side : ∀ i, tile i ⊆ U ∨ tile i ⊆ V) :
    U = ⋃ i : {i // tile i ⊆ U}, tile i.1 := by
  classical
  apply Subset.antisymm
  · have hcore : interior U ⊆ ⋃ i : {i // tile i ⊆ U}, tile i.1 := by
      intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp (cover (interior_subset hx))
      rcases side i with left | right
      · exact mem_iUnion.mpr ⟨⟨i, left⟩, hi⟩
      · exact False.elim (disjoint_left.mp disjoint_interior_frontier hx
          (boundary (intersection.subset ⟨interior_subset hx, right hi⟩)))
    exact hU.closure_interior.symm.subset.trans
      (closure_minimal hcore (isClosed_iUnion_of_finite fun i => closed i.1))
  · exact iUnion_subset fun i => i.2

private theorem entire_new_rim {U D A : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : IsPLBall 2 U) (hUD : U ⊆ D) (border : frontier U ⊆ frontier D ∪ A)
    (hA : A ⊆ frontier U) : frontier U = (U ∩ frontier D) ∪ A := by
  apply Subset.antisymm
  · intro x hx
    rcases border hx with hd | ha
    · exact Or.inl ⟨(frontier_subset_closure.trans hU.isPolyhedron.isClosed.closure_eq.subset) hx,
        hd⟩
    · exact Or.inr ha
  · rintro x (hd | ha)
    · by_contra hf
      have hx := (mem_interior_iff_notMem_frontier hd.1).mpr hf
      exact disjoint_left.mp disjoint_interior_frontier (interior_mono hUD hx) hd.2
    · exact hA ha

/-- A proper arc on the drawn skeleton produces two disks. Their complete
rims, their actual whole-tile carriers, and the union of pair intersections
that constitutes the new shared arc are all conclusions. -/
theorem split_disk_into_whole_faces {T : Type*} [Finite T]
    {D A skeleton : Set (EuclideanSpace ℝ (Fin 2))}
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hD : IsPLBall 2 D)
    (arc : IsPLHomeomorphOn γ (Icc 0 1) A) (left : γ 0 ∈ frontier D)
    (right : γ 1 ∈ frontier D) (proper : γ '' Ioo 0 1 ⊆ interior D)
    (onSkeleton : A ⊆ skeleton) (tile : T → Set (EuclideanSpace ℝ (Fin 2)))
    (tileDisk : ∀ i, IsPLBall 2 (tile i)) (cover : (⋃ i, tile i) = D)
    (openTile : ∀ i, Disjoint (interior (tile i)) skeleton) :
    ∃ U V : Set (EuclideanSpace ℝ (Fin 2)),
      IsPLBall 2 U ∧ IsPLBall 2 V ∧ U ∪ V = D ∧ U ∩ V = A ∧
      frontier U = (U ∩ frontier D) ∪ A ∧ frontier V = (V ∩ frontier D) ∪ A ∧
      IsPLBall 1 (U ∩ frontier D) ∧ IsPLBall 1 (V ∩ frontier D) ∧
      (∀ i, tile i ⊆ U ∨ tile i ⊆ V) ∧ (∀ i, ¬(tile i ⊆ U ∧ tile i ⊆ V)) ∧
      U = (⋃ i : {i // tile i ⊆ U}, tile i.1) ∧
      V = (⋃ j : {j // tile j ⊆ V}, tile j.1) ∧
      A = ⋃ i : {i // tile i ⊆ U}, ⋃ j : {j // tile j ⊆ V}, tile i.1 ∩ tile j.1 := by
  classical
  have hA := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn arc
  have cut := arc.isCrosscut_of_image_Ioo_subset_interior hD left right proper
  obtain ⟨U, V, hU, hV, hu, hi, hfU, hfV, hAU, hAV, hrU, hrV, split⟩ :=
    exists_isPLBall_pair_with_boundary_arcs_of_isCrosscut hD hA cut
  have hUD : U ⊆ D := subset_union_left.trans hu.subset
  have hVD : V ⊆ D := subset_union_right.trans hu.subset
  have side (i : T) : tile i ⊆ U ∨ tile i ⊆ V :=
    split (tile i) (tileDisk i) ((subset_iUnion tile i).trans cover.subset)
      ((openTile i).mono_right onSkeleton)
  have uniq (i : T) : ¬(tile i ⊆ U ∧ tile i ⊆ V) := by
    rintro ⟨su, sv⟩
    obtain ⟨x, hx⟩ := (tileDisk i).interior_nonempty
    exact disjoint_left.mp disjoint_interior_frontier (interior_mono su hx)
      (hAU (hi.subset ⟨su (interior_subset hx), sv (interior_subset hx)⟩))
  have cu := whole_tiles_on_side tile hU hi hAU (hUD.trans cover.symm.subset)
    (fun i => (tileDisk i).isPolyhedron.isClosed) side
  have cv := whole_tiles_on_side tile hV ((inter_comm V U).trans hi) hAV
    (hVD.trans cover.symm.subset) (fun i => (tileDisk i).isPolyhedron.isClosed)
    (fun i => (side i).symm)
  refine ⟨U, V, hU, hV, hu, hi, entire_new_rim hU hUD hfU hAU,
    entire_new_rim hV hVD hfV hAV, hrU, hrV, side, uniq, cu, cv, ?_⟩
  ext x
  constructor
  · intro hx
    have hmem := hi.symm.subset hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp (cu.subset hmem.1)
    obtain ⟨j, hjx⟩ := mem_iUnion.mp (cv.subset hmem.2)
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨j, hix, hjx⟩⟩
  · intro hx
    obtain ⟨i, hix⟩ := mem_iUnion.mp hx
    obtain ⟨j, hjx⟩ := mem_iUnion.mp hix
    exact hi.subset ⟨i.2 hjx.1, j.2 hjx.2⟩

private theorem choose_distinct_parameters {L : Type*} [Finite L]
    (lo hi : L → ℝ) (width : ∀ i, lo i < hi i) (avoid : Finset ℝ) :
    ∃ f : L → ℝ, Function.Injective f ∧ ∀ i, f i ∈ Ioo (lo i) (hi i) ∧ f i ∉ avoid := by
  classical
  letI : Fintype L := Fintype.ofFinite L
  have sel (s : Finset L) : ∃ f : L → ℝ,
      (∀ i ∈ s, f i ∈ Ioo (lo i) (hi i) ∧ f i ∉ avoid) ∧ InjOn f (s : Set L) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | @insert i s hout ih =>
      obtain ⟨f, hf, hinj⟩ := ih
      obtain ⟨t, ht, fresh⟩ := (Ioo_infinite (width i)).exists_notMem_finset (avoid ∪ s.image f)
      have hav : t ∉ avoid := fun h => fresh (Finset.mem_union_left _ h)
      have hnew {j : L} (hj : j ∈ s) : t ≠ f j := by
        intro e
        exact fresh (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, e.symm⟩))
      let g (j : L) := if j = i then t else f j
      have gi : g i = t := by simp [g]
      have gs {j : L} (hj : j ∈ s) : g j = f j := by
        have hne : j ≠ i := fun e => hout (e ▸ hj)
        simp [g, hne]
      refine ⟨g, ?_, ?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with e | old
        · subst j
          simpa only [gi] using And.intro ht hav
        · simpa only [gs old] using hf j old
      · intro a ha b hb e
        rcases Finset.mem_insert.mp ha with ea | oa
        · subst a
          rcases Finset.mem_insert.mp hb with eb | ob
          · exact eb.symm
          · exact False.elim (hnew ob (gi.symm.trans (e.trans (gs ob))))
        · rcases Finset.mem_insert.mp hb with eb | ob
          · subst b
            exact False.elim (hnew oa (gi.symm.trans (e.symm.trans (gs oa))))
          · exact hinj oa ob ((gs oa).symm.trans (e.trans (gs ob)))
  obtain ⟨f, hf, hinj⟩ := sel Finset.univ
  exact ⟨f, fun a b h => hinj (Finset.mem_univ a) (Finset.mem_univ b) h,
    fun i => hf i (Finset.mem_univ i)⟩

/-- One vertical-cut label for each interior column and one horizontal-cut
label for each interior row of each strip. -/
abbrev GridCuts (m : ℕ) := Fin (m - 1) ⊕ (Fin m × Fin (m - 1))

def gridBand {m : ℕ} : GridCuts m → ℕ
  | .inl i => i.val + 1
  | .inr p => p.2.val + 1

/-- Choose every cut coordinate for one old face in a single finite
selection. Put in 'avoid' both chart coordinates of all protected points
on its rim, including ports already created by neighboring faces. -/
theorem staggered_grid_parameters (m : ℕ) (hm : 0 < m) (avoid : Finset ℝ) :
    ∃ p : GridCuts m → ℝ, Function.Injective p ∧ ∀ c,
      p c ∈ Ioo (((gridBand c : ℝ) - 1 / 4) / m) (((gridBand c : ℝ) + 1 / 4) / m) ∧
      p c ∉ avoid := by
  apply choose_distinct_parameters
  intro c
  apply (div_lt_div_iff_of_pos_right (by exact_mod_cast hm : 0 < (m : ℝ))).mpr
  linarith

/-- Consecutive choices in adjacent prescribed windows occur in the required
order and give the mesh bound independently of all forbidden parameters. -/
theorem consecutive_window_gap {d k x y : ℝ} (hd : 0 < d)
    (hx : x ∈ Ioo ((k - 1 / 4) / d) ((k + 1 / 4) / d))
    (hy : y ∈ Ioo ((k + 1 - 1 / 4) / d) ((k + 1 + 1 / 4) / d)) :
    x < y ∧ y - x < (3 / 2) / d := by
  have xlo := (div_lt_iff₀ hd).mp hx.1
  have xhi := (lt_div_iff₀ hd).mp hx.2
  have ylo := (div_lt_iff₀ hd).mp hy.1
  have yhi := (lt_div_iff₀ hd).mp hy.2
  constructor
  · by_contra! h
    linarith [mul_le_mul_of_nonneg_right h hd.le]
  · apply (lt_div_iff₀ hd).mpr
    nlinarith

end RauzyN4.PlanarMesh
