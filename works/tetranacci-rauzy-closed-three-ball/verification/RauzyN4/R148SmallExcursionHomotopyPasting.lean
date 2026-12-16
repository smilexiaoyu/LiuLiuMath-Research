import Mathlib.Topology.Homotopy.Path

/-!
Finite truncations of arbitrary disjoint excursion strips converge uniformly
to an actual endpoint-fixed path homotopy. No continuity of the glued map,
finite-exception certificate, or open-cover Lebesgue number is assumed.

This is the pasting core of the written E1 proof, not yet the complete E1
theorem: the local strips and their geometric smallness still have to be
constructed from compact LC1 and compact contact LPC.
-/

noncomputable section
open Set Filter Topology
open scoped unitInterval

namespace RauzyN4.R148SmallExcursionHomotopyPasting

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

private def midpoint {J : Type*} (l r : J → I) (j : J) : ℝ :=
  ((l j : ℝ) + (r j : ℝ)) / 2

private theorem separated_midpoints {J : Type*} (l r : J → I)
    (hlt : ∀ j, l j < r j)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))))
    (ε : ℝ) {i j : J} (hne : i ≠ j)
    (hi : ε ≤ (r i : ℝ) - (l i : ℝ))
    (hj : ε ≤ (r j : ℝ) - (l j : ℝ)) :
    ε ≤ dist (midpoint l r i) (midpoint l r j) := by
  have hmin : min (r i) (r j) ≤ max (l i) (l j) :=
    Set.Ioo_disjoint_Ioo.mp (hdisj hne)
  have hsep : r i ≤ l j ∨ r j ≤ l i := by
    by_cases hl : l i ≤ l j
    · rw [max_eq_right hl] at hmin
      rcases min_le_iff.mp hmin with h | h
      · exact Or.inl h
      · exact False.elim ((hlt j).not_ge h)
    · rw [max_eq_left (le_of_not_ge hl)] at hmin
      rcases min_le_iff.mp hmin with h | h
      · exact False.elim ((hlt i).not_ge h)
      · exact Or.inr h
  rw [Real.dist_eq]
  rcases hsep with h | h
  · have h' : (r i : ℝ) ≤ (l j : ℝ) := h
    have habs := neg_le_abs (midpoint l r i - midpoint l r j)
    dsimp [midpoint] at habs ⊢
    linarith
  · have h' : (r j : ℝ) ≤ (l i : ℝ) := h
    have habs := le_abs_self (midpoint l r i - midpoint l r j)
    dsimp [midpoint] at habs ⊢
    linarith

/-- Finiteness of the long intervals is proved from their actual
disjointness and the compact parameter interval, before choosing fillings. -/
theorem disjoint_intervals_long_finite {J : Type*} (l r : J → I)
    (hlt : ∀ j, l j < r j)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))))
    (ε : ℝ) (hε : 0 < ε) :
    {j : J | ε ≤ (r j : ℝ) - (l j : ℝ)}.Finite := by
  classical
  let S : Set J := {j | ε ≤ (r j : ℝ) - (l j : ℝ)}
  have hm (j : J) : midpoint l r j ∈ Icc (0 : ℝ) 1 := by
    have hl0 := unitInterval.nonneg (l j)
    have hr0 := unitInterval.nonneg (r j)
    have hl1 := unitInterval.le_one (l j)
    have hr1 := unitInterval.le_one (r j)
    constructor <;> dsimp [midpoint] <;> linarith
  obtain ⟨T, _hTsub, hTfinite, hTcover⟩ :=
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1)).finite_cover_balls
      (e := ε / 4) (by linarith)
  have hchoice (j : J) (_hj : j ∈ S) :
      ∃ c : ℝ, c ∈ T ∧ dist (midpoint l r j) c < ε / 4 := by
    obtain ⟨c, hc, hball⟩ := Set.mem_iUnion₂.mp (hTcover (hm j))
    exact ⟨c, hc, hball⟩
  let c : J → ℝ := fun j => if hj : j ∈ S then Classical.choose (hchoice j hj) else 0
  have hc (j : J) (hj : j ∈ S) :
      c j ∈ T ∧ dist (midpoint l r j) (c j) < ε / 4 := by
    dsimp [c]
    rw [dif_pos hj]
    exact Classical.choose_spec (hchoice j hj)
  apply Set.Finite.of_injOn (f := c) (s := S) (t := T)
      (fun j hj => (hc j hj).1) ?_ hTfinite
  intro i hi j hj he
  by_contra hne
  have hsep := separated_midpoints l r hlt hdisj ε hne hi hj
  have hi' := (hc i hi).2
  have hj' : dist (c i) (midpoint l r j) < ε / 4 := by
    rw [he, dist_comm]
    exact (hc j hj).2
  have htriangle := dist_triangle (midpoint l r i) (c i) (midpoint l r j)
  linarith

private def patching {D J X : Type*} (U : J → Set D)
    (f : D → X) (g : J → D → X) (s : Set J) (z : D) : X := by
  classical
  exact if h : ∃ j ∈ s, z ∈ U j then g (Classical.choose h) z else f z

private theorem patching_eq_base {D J X : Type*} (U : J → Set D)
    (f : D → X) (g : J → D → X) (s : Set J) (z : D)
    (hz : ∀ j ∈ s, z ∉ U j) : patching U f g s z = f z := by
  classical
  have hn : ¬ ∃ j ∈ s, z ∈ U j := by
    rintro ⟨j, hj, hU⟩
    exact hz j hj hU
  exact dif_neg hn

private theorem patching_eq_piece {D J X : Type*} (U : J → Set D)
    (f : D → X) (g : J → D → X) (s : Set J)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    {j : J} (hj : j ∈ s) {z : D} (hz : z ∈ U j) :
    patching U f g s z = g j z := by
  classical
  have h : ∃ k ∈ s, z ∈ U k := ⟨j, hj, hz⟩
  have he : Classical.choose h = j := by
    by_contra hne
    exact (Set.disjoint_left.mp (hdisj hne)) (Classical.choose_spec h).2 hz
  unfold patching
  rw [dif_pos h, he]

open scoped Classical in
private theorem patching_insert {D J X : Type*} (U : J → Set D)
    (f : D → X) (g : J → D → X) (s : Set J) (j : J)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j))) :
    patching U f g (insert j s) =
      fun z => if z ∈ U j then g j z else patching U f g s z := by
  classical
  funext z
  by_cases hj : z ∈ U j
  · rw [if_pos hj]
    exact patching_eq_piece U f g (insert j s) hdisj (Set.mem_insert j s) hj
  · rw [if_neg hj]
    by_cases hs : ∃ k ∈ s, z ∈ U k
    · obtain ⟨k, hk, hzk⟩ := hs
      rw [patching_eq_piece U f g (insert j s) hdisj (Set.mem_insert_of_mem j hk) hzk,
        patching_eq_piece U f g s hdisj hk hzk]
    · have hbase : ∀ k ∈ s, z ∉ U k := by
        intro k hk hzk
        exact hs ⟨k, hk, hzk⟩
      rw [patching_eq_base U f g s z hbase]
      apply patching_eq_base U f g (insert j s) z
      intro k hk
      rcases Set.mem_insert_iff.mp hk with hkj | hks
      · subst k
        exact hj
      · exact hbase k hks

private theorem patching_finite_continuous {D J X : Type*}
    [TopologicalSpace D] [TopologicalSpace X]
    (U : J → Set D) (f : D → X) (g : J → D → X)
    (hopen : ∀ j, IsOpen (U j))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hf : Continuous f) (hg : ∀ j, Continuous (g j))
    (hfrontier : ∀ j z, z ∈ frontier (U j) → g j z = f z)
    (s : Finset J) : Continuous (patching U f g (↑s : Set J)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hempty : patching U f g (∅ : Set J) = f := by
        funext z
        exact patching_eq_base U f g ∅ z (fun _ hj => False.elim hj)
      rw [Finset.coe_empty, hempty]
      exact hf
  | @insert j s hj ih =>
      have hs : (↑(insert j s) : Set J) = insert j (↑s : Set J) := by
        apply Set.ext
        intro k
        simp
      rw [hs, patching_insert U f g (↑s : Set J) j hdisj]
      apply (hg j).if ?_ ih
      intro z hz
      have hnomem : ∀ k ∈ (↑s : Set J), z ∉ U k := by
        intro k hk hzk
        have hne : j ≠ k := by
          intro he
          subst k
          exact hj hk
        exact (Set.disjoint_left.mp ((hdisj hne).frontier_left (hopen k))) hz hzk
      rw [patching_eq_base U f g (↑s : Set J) z hnomem]
      exact hfrontier j z hz

private theorem patching_uniformly_close {D J X : Type*} [MetricSpace X]
    (U : J → Set D) (f : D → X) (g : J → D → X)
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (s : Set J) (ε : ℝ) (hε : 0 < ε)
    (hsmall : ∀ j, j ∉ s → ∀ z ∈ U j, dist (g j z) (f z) < ε) (z : D) :
    dist (patching U f g Set.univ z) (patching U f g s z) < ε := by
  by_cases hz : ∃ j : J, z ∈ U j
  · obtain ⟨j, hj⟩ := hz
    rw [patching_eq_piece U f g Set.univ hdisj (Set.mem_univ j) hj]
    by_cases hjs : j ∈ s
    · rw [patching_eq_piece U f g s hdisj hjs hj, dist_self]
      exact hε
    · have hnomem : ∀ k ∈ s, z ∉ U k := by
        intro k hk hzk
        have hne : j ≠ k := by
          intro he
          subst k
          exact hjs hk
        exact (Set.disjoint_left.mp (hdisj hne)) hj hzk
      rw [patching_eq_base U f g s z hnomem]
      exact hsmall j hjs z hj
  · have hnomem : ∀ j : J, z ∉ U j := by
      intro j hj
      exact hz ⟨j, hj⟩
    rw [patching_eq_base U f g Set.univ z (fun j _ => hnomem j),
      patching_eq_base U f g s z (fun j _ => hnomem j), dist_self]
    exact hε

private theorem patching_continuous {D J X : Type*}
    [MetricSpace D] [MetricSpace X]
    (U : J → Set D) (f : D → X) (g : J → D → X)
    (hopen : ∀ j, IsOpen (U j))
    (hdisj : Pairwise (fun i j => Disjoint (U i) (U j)))
    (hf : Continuous f) (hg : ∀ j, Continuous (g j))
    (hfrontier : ∀ j z, z ∈ frontier (U j) → g j z = f z)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ s : Set J, s.Finite ∧
      ∀ j, j ∉ s → ∀ z ∈ U j, dist (g j z) (f z) < ε) :
    Continuous (patching U f g Set.univ) := by
  classical
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have he : 0 < ε / 3 := by linarith
  obtain ⟨s, hs, htail⟩ := hsmall (ε / 3) he
  have hcont : Continuous (patching U f g s) := by
    have hset : (↑hs.toFinset : Set J) = s := by
      apply Set.ext
      intro j
      exact hs.mem_toFinset
    rw [← hset]
    exact patching_finite_continuous U f g hopen hdisj hf hg hfrontier hs.toFinset
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (ε / 3) he
  refine ⟨δ, hδ, ?_⟩
  intro y hy
  have hy' := patching_uniformly_close U f g hdisj s (ε / 3) he htail y
  have hx' : dist (patching U f g s x) (patching U f g Set.univ x) < ε / 3 := by
    rw [dist_comm]
    exact patching_uniformly_close U f g hdisj s (ε / 3) he htail x
  have hmid := hclose hy
  have htri₁ := dist_triangle (patching U f g Set.univ y)
    (patching U f g s y) (patching U f g Set.univ x)
  have htri₂ := dist_triangle (patching U f g s y)
    (patching U f g s x) (patching U f g Set.univ x)
  linarith

/-- Actual endpoint-fixed pasting on all disjoint excursion intervals.

The inputs describe only the already chosen local continuous strips and
their geometric vanishing bound. Their finiteness above each threshold and
the continuity of the globally chosen homotopy are proved here.
`hsmall` controls the ENTIRE closed interval and every homotopy time.
-/
theorem exists_endpoint_fixed_excursion_homotopy {X J : Type*} [MetricSpace X]
    {a b : X} (p : Path a b) (l r : J → I)
    (hlt : ∀ j, l j < r j)
    (hdisj : Pairwise (fun i j => Disjoint (Ioo (l i) (r i)) (Ioo (l j) (r j))))
    (H : J → C(I × I, X))
    (hleft : ∀ j u, H j (l j, u) = p (l j))
    (hright : ∀ j u, H j (r j, u) = p (r j))
    (hbottom : ∀ j, ∀ t ∈ Icc (l j) (r j), H j (t, 0) = p t)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ τ : ℝ, 0 < τ ∧
      ∀ j, (r j : ℝ) - (l j : ℝ) < τ →
        ∀ t ∈ Icc (l j) (r j), ∀ u, dist (H j (t, u)) (p t) < ε) :
    ∃ q : Path a b, ∃ F : p.Homotopy q,
      (∀ j, ∀ t ∈ Ioo (l j) (r j), ∀ u, F (u, t) = H j (t, u)) ∧
      (∀ t, (∀ j, t ∉ Ioo (l j) (r j)) → ∀ u, F (u, t) = p t) := by
  classical
  let U : J → Set (I × I) := fun j => Prod.fst ⁻¹' Ioo (l j) (r j)
  let f : I × I → X := fun z => p z.1
  let g : J → I × I → X := fun j z => H j z
  have hopen : ∀ j, IsOpen (U j) := fun j => isOpen_Ioo.preimage continuous_fst
  have hd : Pairwise (fun i j => Disjoint (U i) (U j)) :=
    fun i j hij => (hdisj hij).preimage Prod.fst
  have hf : Continuous f := p.continuous.comp continuous_fst
  have hg : ∀ j, Continuous (g j) := fun j => (H j).continuous
  have hfrontier : ∀ j z, z ∈ frontier (U j) → g j z = f z := by
    intro j z hz
    have hz' : z.1 ∈ frontier (Ioo (l j) (r j)) :=
      continuous_fst.frontier_preimage_subset (Ioo (l j) (r j)) hz
    rw [frontier_Ioo (hlt j)] at hz'
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz'
    rcases hz' with h | h
    · change H j (z.1, z.2) = p z.1
      rw [h]
      exact hleft j z.2
    · change H j (z.1, z.2) = p z.1
      rw [h]
      exact hright j z.2
  have htail : ∀ ε : ℝ, 0 < ε → ∃ s : Set J, s.Finite ∧
      ∀ j, j ∉ s → ∀ z ∈ U j, dist (g j z) (f z) < ε := by
    intro ε hε
    obtain ⟨τ, hτ, hτsmall⟩ := hsmall ε hε
    refine ⟨{j | τ ≤ (r j : ℝ) - (l j : ℝ)},
      disjoint_intervals_long_finite l r hlt hdisj τ hτ, ?_⟩
    intro j hj z hz
    have hj' : (r j : ℝ) - (l j : ℝ) < τ := lt_of_not_ge hj
    exact hτsmall j hj' z.1 ⟨hz.1.le, hz.2.le⟩ z.2
  let G : C(I × I, X) :=
    ⟨patching U f g Set.univ, patching_continuous U f g hopen hd hf hg hfrontier htail⟩
  have Gzero (t : I) : G (t, 0) = p t := by
    by_cases ht : ∃ j : J, t ∈ Ioo (l j) (r j)
    · obtain ⟨j, hj⟩ := ht
      change patching U f g Set.univ (t, 0) = p t
      rw [patching_eq_piece U f g Set.univ hd (Set.mem_univ j) hj]
      exact hbottom j t ⟨hj.1.le, hj.2.le⟩
    · change patching U f g Set.univ (t, 0) = p t
      exact patching_eq_base U f g Set.univ (t, 0) (fun j _ hj => ht ⟨j, hj⟩)
  have Gfixed (t : I) (ht : t = 0 ∨ t = 1) (u : I) : G (t, u) = p t := by
    have hnot : ∀ j : J, t ∉ Ioo (l j) (r j) := by
      intro j hj
      rcases ht with h | h
      · subst t
        exact (not_lt_of_ge (unitInterval.nonneg' (t := l j))) hj.1
      · subst t
        exact (not_lt_of_ge (unitInterval.le_one' (t := r j))) hj.2
    exact patching_eq_base U f g Set.univ (t, u) (fun j _ => hnot j)
  let q : Path a b :=
    { toFun := fun t => G (t, 1)
      continuous_toFun := G.continuous.comp (continuous_id.prodMk continuous_const)
      source' := (Gfixed 0 (Or.inl rfl) 1).trans p.source
      target' := (Gfixed 1 (Or.inr rfl) 1).trans p.target }
  let F : p.Homotopy q :=
    { toFun := fun z => G (z.2, z.1)
      continuous_toFun := G.continuous.comp (continuous_snd.prodMk continuous_fst)
      map_zero_left := Gzero
      map_one_left := fun _ => rfl
      prop' := by
        intro u t ht
        change G (t, u) = p t
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        exact Gfixed t ht u }
  refine ⟨q, F, ?_, ?_⟩
  · intro j t ht u
    change patching U f g Set.univ (t, u) = H j (t, u)
    exact patching_eq_piece U f g Set.univ hd (Set.mem_univ j) ht
  · intro t ht u
    change patching U f g Set.univ (t, u) = p t
    exact patching_eq_base U f g Set.univ (t, u) (fun j _ => ht j)

end RauzyN4.R148SmallExcursionHomotopyPasting
