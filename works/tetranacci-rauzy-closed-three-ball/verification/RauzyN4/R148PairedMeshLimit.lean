import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NormNum

/-!
A generic bridge from genuinely nested closed relations with full projections
and shrinking fibers to a homeomorphism.  There is no map, chart, disk, sphere,
or homeomorphism in the input.

The finite-cover constructor at the end uses whole closed cells.  Its incidence
and simultaneous parent conditions are explicit assumptions.  This file does
not construct such paired covers for an actual Jordan cell and a standard disk.
-/

noncomputable section

open Set Filter Topology

namespace RauzyN4.R148PairedMeshLimit

set_option autoImplicit false
set_option Elab.async false

section ClosedGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [CompactSpace Y]

/-- A closed single-valued total relation into a compact space defines a
continuous map.  The proof projects closed pieces of the graph. -/
theorem continuous_of_closed_relation_graph (S : Set (X × Y))
    (hS : IsClosed S) (f : X → Y)
    (hgraph : ∀ x y, (x, y) ∈ S ↔ f x = y) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro s hs
  have hpreimage : f ⁻¹' s = Prod.fst '' (S ∩ Prod.snd ⁻¹' s) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨(hgraph x (f x)).mpr rfl, hx⟩, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      have hpy : f p.1 = p.2 := (hgraph p.1 p.2).mp hp.1
      change f x ∈ s
      rw [← hpx, hpy]
      exact hp.2
  rw [hpreimage]
  exact isClosedMap_fst_of_compactSpace _ (hS.inter (hs.preimage continuous_snd))

end ClosedGraph

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Closed relation stages, with full projections, simultaneous nesting, and
arbitrarily small fibers in each coordinate.  The mesh assumption is pointwise
in the fixed coordinate; a uniform mesh is more than sufficient. -/
structure NestedClosedRelationSystem (X Y : Type*) [MetricSpace X] [MetricSpace Y] where
  relation : ℕ → Set (X × Y)
  closed_relation : ∀ n, IsClosed (relation n)
  nested : ∀ n, relation (n + 1) ⊆ relation n
  left_total : ∀ n x, ∃ y, (x, y) ∈ relation n
  right_total : ∀ n y, ∃ x, (x, y) ∈ relation n
  right_fiber_small : ∀ x, ∀ ε > 0, ∃ n, ∀ y y',
    (x, y) ∈ relation n → (x, y') ∈ relation n → dist y y' < ε
  left_fiber_small : ∀ y, ∀ ε > 0, ∃ n, ∀ x x',
    (x, y) ∈ relation n → (x', y) ∈ relation n → dist x x' < ε

namespace NestedClosedRelationSystem

variable (D : NestedClosedRelationSystem X Y)

/-- The relation in which a pair survives every stage. -/
def limitRelation : Set (X × Y) := ⋂ n, D.relation n

theorem closed_limitRelation : IsClosed D.limitRelation :=
  isClosed_iInter D.closed_relation

theorem mem_limitRelation_iff (x : X) (y : Y) :
    (x, y) ∈ D.limitRelation ↔ ∀ n, (x, y) ∈ D.relation n :=
  mem_iInter

/-- Cantor intersection applied to the fiber over a fixed source point. -/
theorem exists_right_limit [CompactSpace Y] (x : X) :
    ∃ y, ∀ n, (x, y) ∈ D.relation n := by
  let F : ℕ → Set Y := fun n => {y | (x, y) ∈ D.relation n}
  have hF : ∀ n, IsClosed (F n) := fun n =>
    (D.closed_relation n).preimage (continuous_const.prodMk continuous_id)
  obtain ⟨y, hy⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n y hy => D.nested n hy) (fun n => D.left_total n x)
      (hF 0).isCompact hF
  exact ⟨y, fun n => mem_iInter.mp hy n⟩

/-- The other full projection gives a surviving pair over every target point. -/
theorem exists_left_limit [CompactSpace X] (y : Y) :
    ∃ x, ∀ n, (x, y) ∈ D.relation n := by
  let F : ℕ → Set X := fun n => {x | (x, y) ∈ D.relation n}
  have hF : ∀ n, IsClosed (F n) := fun n =>
    (D.closed_relation n).preimage (continuous_id.prodMk continuous_const)
  obtain ⟨x, hx⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun n x hx => D.nested n hx) (fun n => D.right_total n y)
      (hF 0).isCompact hF
  exact ⟨x, fun n => mem_iInter.mp hx n⟩

theorem right_limit_unique (x : X) (y y' : Y)
    (hy : ∀ n, (x, y) ∈ D.relation n)
    (hy' : ∀ n, (x, y') ∈ D.relation n) : y = y' := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := D.right_fiber_small x ε hε
  exact (hn y y' (hy n) (hy' n)).le

theorem left_limit_unique (y : Y) (x x' : X)
    (hx : ∀ n, (x, y) ∈ D.relation n)
    (hx' : ∀ n, (x', y) ∈ D.relation n) : x = x' := by
  apply eq_of_forall_dist_le
  intro ε hε
  obtain ⟨n, hn⟩ := D.left_fiber_small y ε hε
  exact (hn x x' (hx n) (hx' n)).le

/-- The intersection is the graph of an actual homeomorphism, and the
homeomorphism respects every original relation stage.  Continuity is derived
from the closed graph; continuity of the inverse uses compact-to-Hausdorff. -/
theorem exists_homeomorph [CompactSpace X] [CompactSpace Y] :
    ∃ e : X ≃ₜ Y,
      (∀ x n, (x, e x) ∈ D.relation n) ∧
      (∀ x y, (∀ n, (x, y) ∈ D.relation n) ↔ e x = y) := by
  classical
  let f : X → Y := fun x => Classical.choose (D.exists_right_limit x)
  have hf : ∀ x n, (x, f x) ∈ D.relation n := fun x =>
    Classical.choose_spec (D.exists_right_limit x)
  have hgraph : ∀ x y, (x, y) ∈ D.limitRelation ↔ f x = y := by
    intro x y
    constructor
    · intro hxy
      exact D.right_limit_unique x (f x) y (hf x)
        ((D.mem_limitRelation_iff x y).mp hxy)
    · intro hxy
      subst y
      exact (D.mem_limitRelation_iff x (f x)).mpr (hf x)
  have hcontinuous : Continuous f :=
    continuous_of_closed_relation_graph D.limitRelation D.closed_limitRelation f hgraph
  have hinjective : Function.Injective f := by
    intro x x' hxx'
    apply D.left_limit_unique (f x) x x' (hf x)
    intro n
    rw [hxx']
    exact hf x' n
  have hsurjective : Function.Surjective f := by
    intro y
    obtain ⟨x, hx⟩ := D.exists_left_limit y
    exact ⟨x, D.right_limit_unique x (f x) y (hf x) hx⟩
  have hh : IsHomeomorph f :=
    isHomeomorph_iff_continuous_bijective.mpr ⟨hcontinuous, hinjective, hsurjective⟩
  refine ⟨hh.homeomorph f, hf, ?_⟩
  intro x y
  exact (D.mem_limitRelation_iff x y).symm.trans (hgraph x y)

/-- The actual limit homeomorphism, selected from the preceding construction. -/
def homeomorph [CompactSpace X] [CompactSpace Y] : X ≃ₜ Y :=
  Classical.choose D.exists_homeomorph

theorem homeomorph_mem [CompactSpace X] [CompactSpace Y] (x : X) (n : ℕ) :
    (x, D.homeomorph x) ∈ D.relation n :=
  (Classical.choose_spec D.exists_homeomorph).1 x n

theorem homeomorph_graph_iff [CompactSpace X] [CompactSpace Y] (x : X) (y : Y) :
    (∀ n, (x, y) ∈ D.relation n) ↔ D.homeomorph x = y :=
  (Classical.choose_spec D.exists_homeomorph).2 x y

theorem limitRelation_eq_graph [CompactSpace X] [CompactSpace Y] :
    D.limitRelation = {p | D.homeomorph p.1 = p.2} := by
  ext p
  rcases p with ⟨x, y⟩
  exact (D.mem_limitRelation_iff x y).trans (D.homeomorph_graph_iff x y)

theorem homeomorph_symm_mem [CompactSpace X] [CompactSpace Y] (y : Y) (n : ℕ) :
    (D.homeomorph.symm y, y) ∈ D.relation n := by
  simpa using D.homeomorph_mem (D.homeomorph.symm y) n

/-- Every map respecting all the stages agrees with the constructed limit. -/
theorem eq_homeomorph_of_mem [CompactSpace X] [CompactSpace Y]
    (g : X → Y) (hg : ∀ x n, (x, g x) ∈ D.relation n) :
    g = D.homeomorph := by
  funext x
  exact D.right_limit_unique x (g x) (D.homeomorph x) (hg x) (D.homeomorph_mem x)

/-- Boundary compatibility is proved pointwise on the WHOLE supplied subset.
No extension of this boundary map to the interior is an input. -/
theorem homeomorph_agrees_on_subset [CompactSpace X] [CompactSpace Y]
    (A : Set X) (g : A → Y)
    (hg : ∀ a : A, ∀ n, ((a : X), g a) ∈ D.relation n) :
    ∀ a : A, D.homeomorph (a : X) = g a := by
  intro a
  exact (D.homeomorph_graph_iff (a : X) (g a)).mp (hg a)

/-- Uniform two-sided fiber bounds by a positive real sequence tending to zero
give the pointwise shrinking assumptions required above. -/
def ofVanishingBounds (R : ℕ → Set (X × Y)) (δ : ℕ → ℝ)
    (_hδpos : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hclosed : ∀ n, IsClosed (R n)) (hnested : ∀ n, R (n + 1) ⊆ R n)
    (hleft : ∀ n x, ∃ y, (x, y) ∈ R n)
    (hright : ∀ n y, ∃ x, (x, y) ∈ R n)
    (hsameFirst : ∀ n x y y',
      (x, y) ∈ R n → (x, y') ∈ R n → dist y y' ≤ δ n)
    (hsameSecond : ∀ n y x x',
      (x, y) ∈ R n → (x', y) ∈ R n → dist x x' ≤ δ n) :
    NestedClosedRelationSystem X Y where
  relation := R
  closed_relation := hclosed
  nested := hnested
  left_total := hleft
  right_total := hright
  right_fiber_small := by
    intro x ε hε
    obtain ⟨n, hn⟩ := (hδlim.eventually_lt_const hε).exists
    exact ⟨n, fun y y' hy hy' => lt_of_le_of_lt (hsameFirst n x y y' hy hy') hn⟩
  left_fiber_small := by
    intro y ε hε
    obtain ⟨n, hn⟩ := (hδlim.eventually_lt_const hε).exists
    exact ⟨n, fun x x' hx hx' => lt_of_le_of_lt (hsameSecond n y x x' hx hx') hn⟩

end NestedClosedRelationSystem

/-- An unbundled version of the generic bridge, for direct use with quantitative
mesh bounds.  In particular, its input does not contain a function. -/
theorem exists_homeomorph_of_vanishing_bounds [CompactSpace X] [CompactSpace Y]
    (R : ℕ → Set (X × Y)) (δ : ℕ → ℝ)
    (hδpos : ∀ n, 0 < δ n) (hδlim : Tendsto δ atTop (𝓝 0))
    (hclosed : ∀ n, IsClosed (R n)) (hnested : ∀ n, R (n + 1) ⊆ R n)
    (hleft : ∀ n x, ∃ y, (x, y) ∈ R n)
    (hright : ∀ n y, ∃ x, (x, y) ∈ R n)
    (hsameFirst : ∀ n x y y',
      (x, y) ∈ R n → (x, y') ∈ R n → dist y y' ≤ δ n)
    (hsameSecond : ∀ n y x x',
      (x, y) ∈ R n → (x', y) ∈ R n → dist x x' ≤ δ n) :
    ∃ e : X ≃ₜ Y,
      (∀ x n, (x, e x) ∈ R n) ∧
      (∀ x y, (∀ n, (x, y) ∈ R n) ↔ e x = y) :=
  (NestedClosedRelationSystem.ofVanishingBounds R δ hδpos hδlim
    hclosed hnested hleft hright hsameFirst hsameSecond).exists_homeomorph

/-- The dyadic mesh used by the preceding actual-mesh construction is an
explicit instance of the vanishing-bounds bridge. -/
theorem exists_homeomorph_of_dyadic_bounds [CompactSpace X] [CompactSpace Y]
    (R : ℕ → Set (X × Y))
    (hclosed : ∀ n, IsClosed (R n)) (hnested : ∀ n, R (n + 1) ⊆ R n)
    (hleft : ∀ n x, ∃ y, (x, y) ∈ R n)
    (hright : ∀ n y, ∃ x, (x, y) ∈ R n)
    (hsameFirst : ∀ n x y y',
      (x, y) ∈ R n → (x, y') ∈ R n → dist y y' ≤ (1 / 2 : ℝ) ^ n)
    (hsameSecond : ∀ n y x x',
      (x, y) ∈ R n → (x', y) ∈ R n → dist x x' ≤ (1 / 2 : ℝ) ^ n) :
    ∃ e : X ≃ₜ Y,
      (∀ x n, (x, e x) ∈ R n) ∧
      (∀ x y, (∀ n, (x, y) ∈ R n) ↔ e x = y) := by
  exact exists_homeomorph_of_vanishing_bounds R (fun n => (1 / 2 : ℝ) ^ n)
    (fun n => pow_pos (by norm_num) n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    hclosed hnested hleft hright hsameFirst hsameSecond

/-- Paired finite covers by whole closed cells.  The two incidence implications
are needed when a point belongs to several cells.  Children have one common
paired parent, so the union-of-products relations genuinely nest. -/
structure PairedFiniteClosedCovers (X Y : Type*) [MetricSpace X] [MetricSpace Y]
    (ι : ℕ → Type*) [∀ n, Finite (ι n)] where
  leftCell : (n : ℕ) → ι n → Set X
  rightCell : (n : ℕ) → ι n → Set Y
  left_closed : ∀ n i, IsClosed (leftCell n i)
  right_closed : ∀ n i, IsClosed (rightCell n i)
  left_nonempty : ∀ n i, (leftCell n i).Nonempty
  right_nonempty : ∀ n i, (rightCell n i).Nonempty
  left_cover : ∀ n x, ∃ i, x ∈ leftCell n i
  right_cover : ∀ n y, ∃ i, y ∈ rightCell n i
  parent : ∀ n (i : ι (n + 1)), ∃ j : ι n,
    leftCell (n + 1) i ⊆ leftCell n j ∧ rightCell (n + 1) i ⊆ rightCell n j
  incidence_to_right : ∀ n (i j : ι n),
    (leftCell n i ∩ leftCell n j).Nonempty →
    (rightCell n i ∩ rightCell n j).Nonempty
  incidence_to_left : ∀ n (i j : ι n),
    (rightCell n i ∩ rightCell n j).Nonempty →
    (leftCell n i ∩ leftCell n j).Nonempty
  mesh : ℕ → ℝ
  mesh_pos : ∀ n, 0 < mesh n
  mesh_tendsto : Tendsto mesh atTop (𝓝 0)
  left_mesh : ∀ n i a a',
    a ∈ leftCell n i → a' ∈ leftCell n i → dist a a' ≤ mesh n
  right_mesh : ∀ n i b b',
    b ∈ rightCell n i → b' ∈ rightCell n i → dist b b' ≤ mesh n

namespace PairedFiniteClosedCovers

variable {ι : ℕ → Type*} [∀ n, Finite (ι n)]
  (D : PairedFiniteClosedCovers X Y ι)

/-- Relations are formed from the full products of the paired whole cells. -/
def relation (n : ℕ) : Set (X × Y) :=
  ⋃ i : ι n, D.leftCell n i ×ˢ D.rightCell n i

theorem mem_relation_iff (n : ℕ) (x : X) (y : Y) :
    (x, y) ∈ D.relation n ↔ ∃ i, x ∈ D.leftCell n i ∧ y ∈ D.rightCell n i := by
  simp only [relation, mem_iUnion, mem_prod]

theorem closed_relation (n : ℕ) : IsClosed (D.relation n) :=
  isClosed_iUnion_of_finite (fun i => (D.left_closed n i).prod (D.right_closed n i))

theorem nested_relation (n : ℕ) : D.relation (n + 1) ⊆ D.relation n := by
  rintro ⟨x, y⟩ hxy
  obtain ⟨i, hx, hy⟩ := (D.mem_relation_iff (n + 1) x y).mp hxy
  obtain ⟨j, hjx, hjy⟩ := D.parent n i
  exact (D.mem_relation_iff n x y).mpr ⟨j, hjx hx, hjy hy⟩

theorem left_total_relation (n : ℕ) (x : X) : ∃ y, (x, y) ∈ D.relation n := by
  obtain ⟨i, hx⟩ := D.left_cover n x
  obtain ⟨y, hy⟩ := D.right_nonempty n i
  exact ⟨y, (D.mem_relation_iff n x y).mpr ⟨i, hx, hy⟩⟩

theorem right_total_relation (n : ℕ) (y : Y) : ∃ x, (x, y) ∈ D.relation n := by
  obtain ⟨i, hy⟩ := D.right_cover n y
  obtain ⟨x, hx⟩ := D.left_nonempty n i
  exact ⟨x, (D.mem_relation_iff n x y).mpr ⟨i, hx, hy⟩⟩

/-- Common source membership forces target-cell incidence.  Two whole-cell
mesh estimates then control the full target fiber, including multiple cells. -/
theorem same_first_bound (n : ℕ) (x : X) (y y' : Y)
    (hxy : (x, y) ∈ D.relation n) (hxy' : (x, y') ∈ D.relation n) :
    dist y y' ≤ 2 * D.mesh n := by
  obtain ⟨i, hxi, hyi⟩ := (D.mem_relation_iff n x y).mp hxy
  obtain ⟨j, hxj, hy'j⟩ := (D.mem_relation_iff n x y').mp hxy'
  obtain ⟨z, hzi, hzj⟩ := D.incidence_to_right n i j ⟨x, hxi, hxj⟩
  calc
    dist y y' ≤ dist y z + dist z y' := dist_triangle y z y'
    _ ≤ D.mesh n + D.mesh n :=
      add_le_add (D.right_mesh n i y z hyi hzi) (D.right_mesh n j z y' hzj hy'j)
    _ = 2 * D.mesh n := (two_mul (D.mesh n)).symm

theorem same_second_bound (n : ℕ) (y : Y) (x x' : X)
    (hxy : (x, y) ∈ D.relation n) (hx'y : (x', y) ∈ D.relation n) :
    dist x x' ≤ 2 * D.mesh n := by
  obtain ⟨i, hxi, hyi⟩ := (D.mem_relation_iff n x y).mp hxy
  obtain ⟨j, hx'j, hyj⟩ := (D.mem_relation_iff n x' y).mp hx'y
  obtain ⟨z, hzi, hzj⟩ := D.incidence_to_left n i j ⟨y, hyi, hyj⟩
  calc
    dist x x' ≤ dist x z + dist z x' := dist_triangle x z x'
    _ ≤ D.mesh n + D.mesh n :=
      add_le_add (D.left_mesh n i x z hxi hzi) (D.left_mesh n j z x' hzj hx'j)
    _ = 2 * D.mesh n := (two_mul (D.mesh n)).symm

/-- Derives all relation hypotheses from paired finite whole-cell covers. -/
def toRelationSystem : NestedClosedRelationSystem X Y :=
  NestedClosedRelationSystem.ofVanishingBounds D.relation (fun n => 2 * D.mesh n)
    (fun n => mul_pos (by norm_num) (D.mesh_pos n))
    (by simpa only [mul_zero] using D.mesh_tendsto.const_mul (2 : ℝ))
    D.closed_relation D.nested_relation D.left_total_relation D.right_total_relation
    D.same_first_bound D.same_second_bound

/-- An actual homeomorphism derived from the paired whole-cell covers. -/
def homeomorph [CompactSpace X] [CompactSpace Y] : X ≃ₜ Y :=
  D.toRelationSystem.homeomorph

theorem homeomorph_mem_cells [CompactSpace X] [CompactSpace Y] (n : ℕ) (x : X) :
    ∃ i, x ∈ D.leftCell n i ∧ D.homeomorph x ∈ D.rightCell n i :=
  (D.mem_relation_iff n x (D.homeomorph x)).mp (D.toRelationSystem.homeomorph_mem x n)

theorem homeomorph_symm_mem_cells [CompactSpace X] [CompactSpace Y] (n : ℕ) (y : Y) :
    ∃ i, D.homeomorph.symm y ∈ D.leftCell n i ∧ y ∈ D.rightCell n i :=
  (D.mem_relation_iff n (D.homeomorph.symm y) y).mp
    (D.toRelationSystem.homeomorph_symm_mem y n)

theorem homeomorph_graph_iff [CompactSpace X] [CompactSpace Y] (x : X) (y : Y) :
    (∀ n, ∃ i, x ∈ D.leftCell n i ∧ y ∈ D.rightCell n i) ↔ D.homeomorph x = y := by
  simp only [← D.mem_relation_iff]
  exact D.toRelationSystem.homeomorph_graph_iff x y

/-- The eventual whole-cell correspondence retains a given entire boundary
map whenever that map respects every paired finite cover. -/
theorem homeomorph_agrees_on_subset [CompactSpace X] [CompactSpace Y]
    (A : Set X) (g : A → Y)
    (hg : ∀ a : A, ∀ n, ∃ i,
      (a : X) ∈ D.leftCell n i ∧ g a ∈ D.rightCell n i) :
    ∀ a : A, D.homeomorph (a : X) = g a := by
  intro a
  exact (D.homeomorph_graph_iff (a : X) (g a)).mp (hg a)

end PairedFiniteClosedCovers

end RauzyN4.R148PairedMeshLimit
