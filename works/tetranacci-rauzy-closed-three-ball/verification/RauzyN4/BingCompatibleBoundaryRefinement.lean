import RauzyN4.BingOriginalDenseMarks
import RauzyN4.BingFreshSpherePoints
import RauzyN4.BingRelativePointMotion
import RauzyN4.BingOriginalSphereThreeColorCover

/-! Three-color interpolation on the fixed-word boundary. A whole batch of
new prescribed points costs at most one window diameter per color. -/
noncomputable section
open Set Metric Filter Topology
open scoped ContinuousMap
namespace RauzyN4.BingCompatibleBoundaryRefinement
open BingOriginalDenseMarks BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev A := sphere (0 : E) 1

private def LocalAction {ι : Type*} (U : ι → Set E) (g : E ≃ₜ E) : Prop :=
  ∀ x, g x = x ∨ ∃ i, x ∈ U i ∧ g x ∈ U i

private theorem local_trans {ι : Type*} {U : ι → Set E}
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    {g h : E ≃ₜ E} (hg : LocalAction U g) (hh : LocalAction U h) :
    LocalAction U (g.trans h) := by
  intro x
  change h (g x) = x ∨ ∃ i, x ∈ U i ∧ h (g x) ∈ U i
  rcases hg x with hx | ⟨i, hi, hi'⟩
  · simpa only [hx] using hh x
  · rcases hh (g x) with hfix | ⟨j, hj, hj'⟩
    · exact Or.inr ⟨i, hi, by simpa only [hfix] using hi'⟩
    · have hij : i = j := by
        by_contra hne
        exact Set.disjoint_left.mp (hd hne) hi' hj
      exact Or.inr ⟨i, hi, by simpa only [hij] using hj'⟩

private theorem local_of_ball {ι : Type*} {U : ι → Set E} (i : ι)
    {p : E} {r : ℝ} {g : E ≃ₜ E} (hsub : ball p r ⊆ U i)
    (hfix : EqOn g id (ball p r)ᶜ) : LocalAction U g := by
  intro x
  by_cases hx : x ∈ ball p r
  · have hgx : g x ∈ ball p r := by
      by_contra h
      have hf : g (g x) = g x := hfix h
      exact h (by simpa only [g.injective hf] using hx)
    exact Or.inr ⟨i, hsub hx, hsub hgx⟩
  · exact Or.inl (hfix hx)

private theorem fresh (H : E ≃ₜ E) (F : Finset E) {p a : E} {r : ℝ}
    (ha : a ∈ H '' A) (hab : a ∈ ball p r) :
    ∃ x ∈ H '' A, x ∈ ball p r ∧ x ∉ F := by
  classical
  obtain ⟨z, hz, hza⟩ := ha
  let f : ↥A → E := fun q => H q.val
  have hf : Continuous f := H.continuous.comp continuous_subtype_val
  have hinj : Function.Injective f := H.injective.comp Subtype.val_injective
  have hfin : (f ⁻¹' (F : Set E)).Finite := F.finite_toSet.preimage hinj.injOn
  have hv : f ⁻¹' ball p r ∈ 𝓝 (⟨z,hz⟩ : ↥A) :=
    (isOpen_ball.preimage hf).mem_nhds (by change H z ∈ ball p r; rwa [hza])
  obtain ⟨w, hw, hwF⟩ := BingFreshSpherePoints.exists_fresh_parameter
    (⟨z,hz⟩ : ↥A) hv hfin.toFinset
  exact ⟨f w, ⟨w.val, w.property, rfl⟩, hw, fun h => hwF (hfin.mem_toFinset.mpr h)⟩

private theorem one_color {ι : Type*} (U : ι → Set E)
    (hd : Pairwise fun i j => Disjoint (U i) (U j))
    (H : E ≃ₜ E) (Q F S : Finset E) (hQ : ∀ x ∈ S, x ∉ Q) (hF : ∀ x ∈ F, x ∈ H '' A)
    (hS : ∀ p ∈ S, ∃ (i : ι) (r : ℝ), 0 < r ∧ ball p r ⊆ U i ∧
      ∃ a ∈ F, a ∈ ball p r) :
    ∃ k : E ≃ₜ E, LocalAction U k ∧ (∀ x ∈ Q, k x = x) ∧ (∀ x ∈ F, k x = x) ∧
      ∀ x ∈ F ∪ S, x ∈ (H.trans k) '' A := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨Homeomorph.refl E, fun _ => Or.inl rfl, fun _ _ => rfl, fun _ _ => rfl, by simpa using hF⟩
  | @insert p S hp ih =>
    obtain ⟨k, hk, hkQ, hfix, him⟩ := ih (fun q hq => hQ q (Finset.mem_insert_of_mem hq)) (fun q hq => hS q (Finset.mem_insert_of_mem hq))
    by_cases hhit : p ∈ (H.trans k) '' A
    · refine ⟨k, hk, hkQ, hfix, ?_⟩
      intro x hx
      rw [Finset.mem_union, Finset.mem_insert] at hx
      rcases hx with hx | hxp | hx
      · exact him x (Finset.mem_union_left _ hx)
      · simpa only [hxp] using hhit
      · exact him x (Finset.mem_union_right _ hx)
    · obtain ⟨i,r,hr,hsub,a,ha,hab⟩ := hS p (Finset.mem_insert_self _ _)
      have haim := him a (Finset.mem_union_left _ ha)
      obtain ⟨z, ⟨v, hv, hvz⟩, hzb, hzF⟩ := fresh (H.trans k) (Q ∪ (F ∪ S)) haim hab
      obtain ⟨g, hmove, hgout, hgfix⟩ := BingRelativePointMotion.exists_in_ball_avoiding
        p r (Q ∪ (F ∪ S)) hzb (mem_ball_self hr) hzF (by
          intro hm
          rcases Finset.mem_union.mp hm with hq | hf
          · exact hQ p (Finset.mem_insert_self _ _) hq
          · exact hhit (him p hf))
      have keep (x : E) (hx : x ∈ F ∪ S) : x ∈ (H.trans (k.trans g)) '' A := by
        obtain ⟨v, hv, heq⟩ := him x hx
        exact ⟨v, hv, (congrArg g heq).trans (hgfix x (Finset.mem_union_right _ hx))⟩
      refine ⟨k.trans g, local_trans hd hk (local_of_ball i hsub hgout), ?_, ?_, ?_⟩
      · intro x hx
        change g (k x) = x
        rw [hkQ x hx, hgfix x (Finset.mem_union_left _ hx)]
      · intro x hx
        change g (k x) = x
        rw [hfix x hx, hgfix x (Finset.mem_union_right _ (Finset.mem_union_left _ hx))]
      · intro x hx
        rw [Finset.mem_union, Finset.mem_insert] at hx
        rcases hx with hx | hxp | hx
        · exact keep x (Finset.mem_union_left _ hx)
        · subst x
          exact ⟨v, hv, (congrArg g hvz).trans hmove⟩
        · exact keep x (Finset.mem_union_right _ hx)

private theorem run_color {ι : Type*} (U : ι → Set E)
    (hd : Pairwise fun i j => Disjoint (U i) (U j)) {ε : ℝ} (hε : 0 < ε)
    (hsmall : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε)
    (H : E ≃ₜ E) (Q F S : Finset E) (hQ : ∀ x ∈ S, x ∉ Q) (hF : ∀ x ∈ F, x ∈ H '' A)
    (hS : ∀ p ∈ S, ∃ (i : ι) (r : ℝ), 0 < r ∧ ball p r ⊆ U i ∧
      ∃ a ∈ F, a ∈ ball p r) :
    ∃ k : E ≃ₜ E, LocalAction U k ∧ (∀ x, dist (k x) x ≤ ε) ∧ (∀ x ∈ Q, k x = x) ∧ (∀ x ∈ F, k x = x) ∧
      ∀ x ∈ F ∪ S, x ∈ (H.trans k) '' A := by
  obtain ⟨k, hl, hq, hf, him⟩ := one_color U hd H Q F S hQ hF hS
  refine ⟨k, hl, ?_, hq, hf, him⟩
  intro x
  rcases hl x with hx | ⟨i, hi, hi'⟩
  · simpa only [hx, dist_self] using hε.le
  · exact (hsmall i _ hi' _ hi).le

/-- Pick the mesh radius before the current ambient parametrization and before
both prefix lengths. Once the protected prefix is a net at this radius, any
new finite prefix can be included in the sphere with a three-window budget. -/
theorem exists_guarded_refinement_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : E ≃ₜ E) (N L : ℕ) (Q : Finset E),
      (∀ x ∈ Q, x ∉ fixedWordBoundary) →
      (∀ i < N, (mark i : E) ∈ H '' A) →
      (∀ x ∈ fixedWordBoundary, ∃ i < N, dist x (mark i : E) < δ) →
      ∃ k : E ≃ₜ E,
        (∀ i < N, k (mark i : E) = (mark i : E)) ∧
        (∀ i < L, (mark i : E) ∈ (H.trans k) '' A) ∧
        (∀ x, dist (k x) x ≤ 3 * ε) ∧
        (∀ x, dist (k.symm x) x ≤ 3 * ε) ∧
        EqOn k id (thickening ε fixedWordBoundary)ᶜ ∧ (∀ x ∈ Q, k x = x) := by
  classical
  obtain ⟨n, color, C, U, hCU, hcover, hdis⟩ :=
    BingOriginalSphereThreeColorCover.exists_original_three_color_compact_open_cover
      boundaryEmbedding boundaryEmbedding_isClosedEmbedding.isEmbedding (Homeomorph.refl E) hε
  have hcov : fixedWordBoundary ⊆ ⋃ i, U i := by
    rw [fixedWordBoundary_eq_embedding_range, hcover]
    exact iUnion_mono fun i => (hCU i).2.2.1
  obtain ⟨δ, hδ, hLeb⟩ := lebesgue_number_lemma_of_metric fixedWordBoundary_isCompact
    (fun i => (hCU i).2.2.2.1) hcov
  let tag (x : E) : Fin n := if hx : x ∈ fixedWordBoundary then (hLeb x hx).choose
    else (hLeb _ (mark 0).property).choose
  have htag (x : E) (hx : x ∈ fixedWordBoundary) : ball x δ ⊆ U (tag x) := by
    simpa only [tag, dif_pos hx] using (hLeb x hx).choose_spec
  refine ⟨δ, hδ, ?_⟩
  intro H N L Q hQ hN hnet
  let F := prefixMarks N
  let P := prefixMarks L
  let before (t : ℕ) := F ∪ P.filter (fun p => (color (tag p)).val < t)
  let batch (t : ℕ) := P.filter (fun p => (color (tag p)).val = t)
  have hFP (p : E) (hp : p ∈ P) : p ∈ fixedWordBoundary := by
    obtain ⟨i, _, rfl⟩ := mem_prefixMarks.mp hp
    exact (mark i).property
  have hbefore (t : ℕ) : before (t+1) = before t ∪ batch t := by
    ext x
    simp only [before, batch, Finset.mem_union, Finset.mem_filter]
    rw [Nat.lt_succ_iff_lt_or_eq]
    tauto
  have hsub (t : ℕ) {x : E} (hx : x ∈ F) : x ∈ before t := Finset.mem_union_left _ hx
  let tube := thickening ε fixedWordBoundary
  have build (t : ℕ) : ∃ k : E ≃ₜ E, (∀ x ∈ F, k x = x) ∧
      (∀ x ∈ before t, x ∈ (H.trans k) '' A) ∧ (∀ x, dist (k x) x ≤ (t : ℝ)*ε) ∧ EqOn k id tubeᶜ ∧ (∀ x ∈ Q, k x = x) := by
    induction t with
    | zero =>
      refine ⟨Homeomorph.refl E, fun _ _ => rfl, ?_, fun x => by simp, fun _ _ => rfl, fun _ _ => rfl⟩
      intro x hx
      have hf : x ∈ F := by simpa [before] using hx
      obtain ⟨i, hi, rfl⟩ := mem_prefixMarks.mp hf
      exact hN i hi
    | succ t ih =>
      obtain ⟨k, hfix, him, hcost, kout, kQ⟩ := ih
      let I := {i : Fin n // (color i).val = t}
      let W (j : I) := U j.val ∩ tube
      have hd : Pairwise fun i j => Disjoint (W i) (W j) := by
        intro i j hij
        exact (hdis i.val j.val (fun h => hij (Subtype.ext h)) (Fin.ext (i.property.trans j.property.symm))).mono inter_subset_left inter_subset_left
      have hdia (j : I) (x : E) (hx : x ∈ W j) (y : E) (hy : y ∈ W j) :=
        ((hCU j.val).2.2.2.2.2.2 x hx.1 y hy.1).1
      have htarget (p : E) (hp : p ∈ batch t) : ∃ (j : I) (r : ℝ),
          0 < r ∧ ball p r ⊆ W j ∧ ∃ a ∈ before t, a ∈ ball p r := by
        obtain ⟨hpP, hcol⟩ := Finset.mem_filter.mp hp
        have hpB := hFP p hpP
        obtain ⟨j, hj, hjp⟩ := hnet p hpB
        have hpt : p ∈ U (tag p) := htag p hpB (mem_ball_self hδ)
        have inside (x : E) (hx : x ∈ ball p δ) : x ∈ W ⟨tag p, hcol⟩ := by
          have hu := htag p hpB hx
          exact ⟨hu, mem_thickening_iff.mpr ⟨p, hpB, ((hCU (tag p)).2.2.2.2.2.2 x hu p hpt).1⟩⟩
        exact ⟨⟨tag p,hcol⟩, δ, hδ, (fun _ hx => inside _ hx), (mark j : E),
          hsub t (mem_prefixMarks.mpr ⟨j,hj,rfl⟩), mem_ball'.mpr hjp⟩
      obtain ⟨g, hgact, hgc, hgQ, hgf, hgi⟩ := run_color W hd hε hdia (H.trans k)
        Q (before t) (batch t) (fun x hx hxQ => hQ x hxQ (hFP x (Finset.mem_filter.mp hx).1)) him htarget
      refine ⟨k.trans g, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        change g (k x) = x
        rw [hfix x hx, hgf x (hsub t hx)]
      · intro x hx
        rw [hbefore] at hx
        exact hgi x hx
      · intro x
        change dist (g (k x)) x ≤ ((t+1 : ℕ) : ℝ)*ε
        calc
          dist (g (k x)) x ≤ dist (g (k x)) (k x) + dist (k x) x := dist_triangle _ _ _
          _ ≤ ε + (t : ℝ)*ε := add_le_add (hgc _) (hcost _)
          _ = ((t+1 : ℕ) : ℝ)*ε := by push_cast; ring
      · intro x hx
        change g (k x) = x
        rw [show k x = x from kout hx]
        rcases hgact x with heq | ⟨i, hi, _⟩
        · exact heq
        · exact (hx hi.2).elim
      · intro x hx
        change g (k x) = x
        rw [kQ x hx, hgQ x hx]
  obtain ⟨k, hk, him, hcost, kout, kQ⟩ := build 3
  have hcost' (x : E) : dist (k x) x ≤ 3 * ε := by simpa using hcost x
  refine ⟨k, fun i hi => hk _ (mem_prefixMarks.mpr ⟨i, hi, rfl⟩), ?_, hcost', ?_, kout, kQ⟩
  · intro i hi
    apply him
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨mem_prefixMarks.mpr ⟨i, hi, rfl⟩, (color (tag (mark i : E))).isLt⟩)
  · intro x
    simpa only [Homeomorph.apply_symm_apply, dist_comm x] using hcost' (k.symm x)

theorem exists_supported_refinement_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : E ≃ₜ E) (N L : ℕ),
      (∀ i < N, (mark i : E) ∈ H '' A) →
      (∀ x ∈ fixedWordBoundary, ∃ i < N, dist x (mark i : E) < δ) →
      ∃ k : E ≃ₜ E,
        (∀ i < N, k (mark i : E) = (mark i : E)) ∧
        (∀ i < L, (mark i : E) ∈ (H.trans k) '' A) ∧
        (∀ x, dist (k x) x ≤ 3 * ε) ∧
        (∀ x, dist (k.symm x) x ≤ 3 * ε) ∧
        EqOn k id (thickening ε fixedWordBoundary)ᶜ := by
  obtain ⟨δ, hδ, run⟩ := exists_guarded_refinement_radius hε
  refine ⟨δ, hδ, ?_⟩
  intro H N L hN hnet
  obtain ⟨k, hk, him, hfor, hinv, hout, _⟩ := run H N L ∅ (by simp) hN hnet
  exact ⟨k, hk, him, hfor, hinv, hout⟩

theorem exists_refinement_radius {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (H : E ≃ₜ E) (N L : ℕ),
      (∀ i < N, (mark i : E) ∈ H '' A) →
      (∀ x ∈ fixedWordBoundary, ∃ i < N, dist x (mark i : E) < δ) →
      ∃ k : E ≃ₜ E,
        (∀ i < N, k (mark i : E) = (mark i : E)) ∧
        (∀ i < L, (mark i : E) ∈ (H.trans k) '' A) ∧
        (∀ x, dist (k x) x ≤ 3 * ε) ∧
        (∀ x, dist (k.symm x) x ≤ 3 * ε) := by
  obtain ⟨δ, hδ, run⟩ := exists_supported_refinement_radius hε
  refine ⟨δ, hδ, ?_⟩
  intro H N L hN hnet
  obtain ⟨k, hk, him, hfor, hinv, _⟩ := run H N L hN hnet
  exact ⟨k, hk, him, hfor, hinv⟩

end RauzyN4.BingCompatibleBoundaryRefinement
