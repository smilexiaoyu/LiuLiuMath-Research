/- Adapted independently from read-only planar-three-cubic 0977629191c0d639cada9054209cd03645e5d51d. Only four-label generic tiling topology; no spectral conclusion or coincidence is an input. -/
import ATopology

/-! Compactness by centering at one tile and stabilizing bounded windows along
an ultrafilter. Only the positions of the centering tiles have to converge
in the plane. The labels and all relative anchors stabilize exactly. -/
noncomputable section
open Set Filter Topology
namespace Aperiodic76
namespace Input
open Hull
variable (S : Input)

theorem legal_of_windows {W : Patch} (h : ∀ R : ℝ, ∃ T : Hull S.toRule, Agree W T.1 R) :
    Legal S.toRule W where
  cover x := by
    obtain ⟨C,_,hb⟩ := S.bound
    obtain ⟨T,ht⟩ := h (‖x‖+C)
    obtain ⟨d,hd,hx⟩ := T.2.cover x
    have he : ‖d.2‖ ≤ ‖x‖+C := by
      simpa using norm_sub_le_of_le (le_refl ‖x‖) (hb _ _ hx)
    exact ⟨d,(ht _ _ he).mpr hd,hx⟩
  separate a ha b hb x hx hy := by
    obtain ⟨T,ht⟩ := h (max ‖a.2‖ ‖b.2‖)
    exact T.2.separate a ((ht _ _ (le_max_left _ _)).mp ha)
      b ((ht _ _ (le_max_right _ _)).mp hb) x hx hy
  language F hf hs := by
    obtain ⟨R,hR⟩ := (hf.image (fun d : Tile => ‖d.2‖)).bddAbove
    obtain ⟨T,ht⟩ := h R
    exact T.2.language F hf fun d hd => (ht _ _ (hR (mem_image_of_mem _ hd))).mp (hs hd)

/-- A centered family takes values in a finite set of placements on each
bounded window, by realization of legal pairs in a single FLC tiling. -/
theorem centered_finite (R : ℝ) :
    {d : Tile | ‖d.2‖ ≤ R ∧ ∃ T : Hull S.toRule, (∃ i, (i,0) ∈ T.1) ∧ d ∈ T.1}.Finite := by
  refine ((finite_univ (α := Label)).prod (S.finite_differences R)).subset ?_
  rintro d ⟨hd,T,⟨i,hi⟩,hm⟩
  exact ⟨mem_univ _,hd,T.1,T.2,(i,0),hi,d,hm,by simp⟩

theorem centered_limit {ι : Type*} (f : Ultrafilter ι) (Z : ι → Hull S.toRule)
    (hZ : ∀ k, ∃ i, (i,0) ∈ (Z k).1) :
    ∃ V : Hull S.toRule, Tendsto Z (f : Filter ι) (𝓝 V) := by
  let W := {d : Tile | ∀ᶠ k in (f : Filter ι), d ∈ (Z k).1}
  have stab (d : Tile) : ∀ᶠ k in (f : Filter ι), d ∈ W ↔ d ∈ (Z k).1 := by
    by_cases hd : d ∈ W
    · exact (show ∀ᶠ k in (f : Filter ι), d ∈ (Z k).1 from hd).mono
        fun k hk => iff_of_true hd hk
    · exact (Ultrafilter.eventually_not.mpr hd).mono fun k hk => iff_of_false hd hk
  have agree (R : ℝ) : ∀ᶠ k in (f : Filter ι), Agree W (Z k).1 R := by
    filter_upwards [(S.centered_finite R).eventually_all.mpr (fun d _ => stab d)] with k hk
    intro i a ha
    by_cases h : ∃ j, (i,a) ∈ (Z j).1
    · obtain ⟨j,hj⟩ := h
      exact hk (i,a) ⟨ha,Z j,hZ j,hj⟩
    · exact iff_of_false (fun hw => h (Filter.Eventually.exists
        (show ∀ᶠ j in (f : Filter ι), (i,a) ∈ (Z j).1 from hw))) (fun hk => h ⟨k,hk⟩)
  have hw : Legal S.toRule W := S.legal_of_windows fun R => by
    obtain ⟨k,hk⟩ := (agree R).exists
    exact ⟨Z k,hk⟩
  refine ⟨⟨W,hw⟩,Hull.tendsto_iff.mpr fun R ε hε => ?_⟩
  filter_upwards [agree R] with k hk
  exact ⟨0,by simpa using hε,by simpa [Agree,shift] using hk⟩

theorem compact_hull : CompactSpace (Hull S.toRule) := by
  apply isCompact_univ_iff.mp
  refine isCompact_iff_ultrafilter_le_nhds'.mpr fun f _ => ?_
  obtain ⟨C,_,hb⟩ := S.bound
  choose d hd he using (fun T : Hull S.toRule => T.2.cover 0)
  let p (T : Hull S.toRule) := (d T).2
  have hm : Metric.closedBall (0 : P) C ∈ f.map p := by
    rw [Ultrafilter.mem_map]
    apply Filter.univ_mem' (f := (f : Filter (Hull S.toRule)))
    intro T
    simpa [p,Metric.mem_closedBall] using hb _ _ (he T)
  obtain ⟨x,_,hlim⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (isCompact_closedBall (0 : P) C) (f.map p) hm
  rw [Ultrafilter.coe_map] at hlim
  have hp : Tendsto p (f : Filter (Hull S.toRule)) (𝓝 x) := hlim
  let Z (T : Hull S.toRule) := act (p T) T
  obtain ⟨V,hV⟩ := S.centered_limit f Z fun T =>
    ⟨(d T).1,by simpa [Z,p] using hd T⟩
  refine ⟨act (-x) V,mem_univ _,tendsto_id'.mp ?_⟩
  have heq : id = fun T : Hull S.toRule => act (-(p T)) (Z T) := by
    funext T
    simp [Z,← act_add]
  rw [heq]
  exact ((continuous_act S.toRule).tendsto (-x,V)).comp (hp.neg.prodMk_nhds hV)

private theorem included_of_inseparable (U V : Hull S.toRule)
    (h : ∀ R ε : ℝ, 0 < ε → ∃ W, Match U W R ε ∧ Match V W R ε) : U.1 ⊆ V.1 := by
  rintro ⟨i,a⟩ ha
  let F := {x : P | (i,x) ∈ V.1 ∧ ‖x-a‖ ≤ 1}
  have hf : F.Finite := by
    refine ((S.finite_patch V.2 a 1).image Prod.snd).subset ?_
    rintro x ⟨hx,hr⟩
    exact ⟨(i,x),⟨hx,hr⟩,rfl⟩
  suffices a ∈ closure F from (show a ∈ F from hf.isClosed.closure_eq ▸ this).1
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨W,⟨s,hs,hu⟩,⟨t,ht,hv⟩⟩ := h (‖a‖+1) (min ε 1/2)
    (half_pos (lt_min hε zero_lt_one))
  have hst : ‖s-t‖ < min ε 1 := (norm_sub_le _ _).trans_lt (by linarith)
  have hle := hst.le.trans (min_le_right _ _)
  refine ⟨a+(s-t),⟨(hv i _ (norm_add_le_of_le le_rfl hle)).mpr ?_,by simpa using hle⟩,?_⟩
  · change (i,a+(s-t)+t) ∈ W.1
    rw [add_assoc,sub_add_cancel]
    exact (hu i a (by linarith)).mp ha
  · rw [dist_comm,dist_eq_norm,add_sub_cancel_left]
    exact hst.trans_le (min_le_left _ _)

theorem hausdorff_hull : T2Space (Hull S.toRule) := by
  rw [t2Space_iff]
  intro U V hne
  by_contra h
  have hm (R ε : ℝ) (hε : 0 < ε) : ∃ W, Match U W R ε ∧ Match V W R ε := by
    by_contra hn
    exact h ⟨_,_,isOpen_match U R ε,isOpen_match V R ε,Match.refl U R hε,Match.refl V R hε,
      disjoint_left.mpr fun W h₁ h₂ => hn ⟨W,h₁,h₂⟩⟩
  apply hne
  exact Subtype.ext (Subset.antisymm (S.included_of_inseparable U V hm)
    (S.included_of_inseparable V U fun R ε he => by
      obtain ⟨W,h₁,h₂⟩ := hm R ε he
      exact ⟨W,h₂,h₁⟩))

end Input
end Aperiodic76

namespace Aperiodic76
open Hull

theorem Hull.Match.common {r : Rule} {U V W : Hull r} {R B ε δ : ℝ}
    (h : Match U V B δ) (h' : Match U W B δ)
    (hB : R + δ ≤ B) (hε : δ+δ ≤ ε) : Match V W R ε := by
  obtain ⟨s,hs,ha⟩ := h
  obtain ⟨t,ht,hb⟩ := h'
  refine ⟨t-s,(norm_sub_le _ _).trans_lt ((add_lt_add ht hs).trans_le hε),?_⟩
  intro i a h
  have hle := (norm_sub_le_of_le h hs.le).trans hB
  have he := (ha i (a-s) hle).symm.trans (hb i (a-s) hle)
  change (i,a-s+s) ∈ V.1 ↔ (i,a-s+t) ∈ W.1 at he
  rw [sub_add_cancel,show a-s+t = a+(t-s) by abel] at he
  exact he

namespace Input
variable (S : Input)

theorem second_countable_hull : SecondCountableTopology (Hull S.toRule) := by
  let := S.compact_hull
  let δ (p : ℕ × ℕ) : ℝ := min 1 (1/((p.2 : ℝ)+1))
  have hδ (p : ℕ × ℕ) : 0 < δ p := by unfold δ; positivity
  let B (p : ℕ × ℕ) (U : Hull S.toRule) := {V | Match U V (p.1 : ℝ) (δ p)}
  have cov (p : ℕ × ℕ) : ∃ s : Finset (Hull S.toRule), univ ⊆ ⋃ U ∈ s, B p U :=
    isCompact_univ.elim_finite_subcover (B p) (fun U => isOpen_match U _ _)
      (fun U _ => mem_iUnion.mpr ⟨U,Match.refl U _ (hδ p)⟩)
  choose s hs using cov
  let base := ⋃ p, B p '' (s p : Set (Hull S.toRule))
  have hc : base.Countable := countable_iUnion fun p =>
    ((s p).finite_toSet.image (B p)).countable
  refine TopologicalSpace.IsTopologicalBasis.secondCountableTopology
    (TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_) hc
  · intro v hv
    obtain ⟨p,U,_,rfl⟩ := mem_iUnion.mp hv
    exact isOpen_match U _ _
  · intro U u hu ho
    obtain ⟨R,ε,hε,h⟩ := ho U hu
    obtain ⟨n,hn⟩ := exists_nat_gt (R+1)
    obtain ⟨m,hm⟩ := exists_nat_one_div_lt (half_pos hε)
    let p := (n,m)
    obtain ⟨V,hV,hm'⟩ := mem_iUnion₂.mp (hs p (mem_univ U))
    have h₁ : R+δ p ≤ (p.1 : ℝ) :=
      (add_le_add le_rfl (min_le_left _ _)).trans hn.le
    have h₂ : δ p + δ p ≤ ε := by
      have he : δ p ≤ ε/2 := (min_le_right _ _).trans hm.le
      linarith
    exact ⟨B p V,mem_iUnion.mpr ⟨p,V,hV,rfl⟩,hm',
      fun W hw => h W (Hull.Match.common hm' hw h₁ h₂)⟩

theorem metrizable_hull : TopologicalSpace.MetrizableSpace (Hull S.toRule) := by
  let := S.compact_hull
  let := S.hausdorff_hull
  let := S.second_countable_hull
  exact TopologicalSpace.metrizableSpace_of_t3_secondCountable _

/-- Compactness turns continuity into uniform control by an exact window,
for every continuous complex observable on the full legal hull. -/
theorem observable_window (f : C(Hull S.toRule, ℂ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, 0 < R ∧ ∀ U V : Hull S.toRule,
      Agree U.1 V.1 R → ‖f U - f V‖ < ε := by
  let := S.compact_hull
  have localBound (U : Hull S.toRule) : ∃ R δ : ℝ, 0 < δ ∧
      ∀ V, Match U V R δ → V ∈ f ⁻¹' Metric.ball (f U) (ε/2) :=
    (Metric.isOpen_ball.preimage f.continuous) U (show f U ∈ Metric.ball (f U) (ε/2) from Metric.mem_ball_self (half_pos hε))
  choose R δ hδ h using localBound
  let B (U : Hull S.toRule) := {V | Match U V (R U) (δ U)}
  obtain ⟨s,hs⟩ := isCompact_univ.elim_finite_subcover B
    (fun U => isOpen_match U _ _) (fun U _ => mem_iUnion.mpr ⟨U,Match.refl U _ (hδ U)⟩)
  obtain ⟨D,hD⟩ := (s.finite_toSet.image (fun U => R U + δ U)).bddAbove
  refine ⟨max 1 D,zero_lt_one.trans_le (le_max_left _ _),?_⟩
  intro V W hw
  obtain ⟨U,hu,hv⟩ := mem_iUnion₂.mp (hs (mem_univ V))
  have hV : dist (f V) (f U) < ε/2 := h U V hv
  have hW : dist (f W) (f U) < ε/2 := by
    apply Metric.mem_ball.mp
    apply h U
    obtain ⟨t,ht,ht'⟩ := hv
    refine ⟨t,ht,fun i a ha => (ht' i a ha).trans (hw i (a+t) ?_)⟩
    exact (norm_add_le_of_le ha ht.le).trans
      ((hD (mem_image_of_mem _ hu)).trans (le_max_right _ _))
  rw [← dist_eq_norm]
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add hV hW).trans_eq (add_halves ε))

end Input
#print axioms Input.compact_hull
#print axioms Input.metrizable_hull
#print axioms Input.observable_window
end Aperiodic76
