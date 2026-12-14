/-
Released under Apache 2.0 license as described in the file LICENSE.
Adapted locally from the proof sources in formal-papers, revision
7faea02fcf16f3606d55a368a55ecb6b64fcd8d5, under Apache-2.0.
Sources include OverlapCoincidence, NativePacketRank and SpectralDiscrepancy.
History and cycle arguments use the pinned NativeHistoryRank and GeneralConjecture proofs.
Only the pinned public library is imported.
-/
module

public import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFast
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.ProjectedPacketRegular
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFibres
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.CycleComparisonGrowth
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeIndependent
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativeFiniteComparison
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.SpectralDiscrepancy
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePhaseOffsets
import PaperLib.Dynamics.SymbolicDynamics.PisotSubstitution.PureDiscreteSpectrum.NativePerronExistence

/-!
# Common positioned descendants for every positive overlap

The pinned history construction gives regular packets of positive rank.
Extracting the slow cycle before the comparison with a disjoint pair
retains a cycle even in rank one. This yields a positioned coincidence
for every positive overlap, including overlaps for a prescribed return.
The stable row estimate bounds all the relevant population offsets.
-/

namespace Papers.periodic_ar_algebraic_transcendence.BalancedPairs

public section
noncomputable section

open PaperLib.Pisot PaperLib.Pisot.Native PaperLib.Pisot.Geometry PaperLib.Pisot.Observation
open Set Function Filter MeasureTheory TopologicalSpace
open scoped Topology Matrix

variable {alphabetCard : ℕ} [AlphabetSize alphabetCard]

private theorem exists_small_cycle_of_regular_packets [Nat.AtLeastTwo AlphabetSize.card]
    {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G]
    [TopologicalSpace.MetrizableSpace G] [MeasurableSpace G] [BorelSpace G]
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ) (hprim : IsPrimitive σ)
    (hP : IsIrreduciblePisot σ β) (hlen : IsPerronLength σ β ℓ)
    (d : NativeTorusLift σ β ℓ) (π : C(X, Suspension σ ℓ)) (φ : Flow ℝ X)
    (hπflow : ∀ t x, π (φ t x) = translate σ ℓ t (π x))
    (p : C(X, G)) (ρ : ℝ →+ G) (hρ : Continuous ρ) (hd : DenseRange ρ)
    (hequiv : ∀ t z, p (φ t z) = ρ t + p z)
    (hfiner : ∀ x y, p x = p y → d.phase (π x) = d.phase (π y))
    (F : C(X, X)) (A : C(G, G)) (hF : Bijective F) (hA : Injective A)
    (hs : Semiconj p F A) (hπ : Semiconj π F (nativeInflation σ β ℓ hprim.nonerasing hlen))
    (m : ProbabilityMeasure G) [Measure.IsAddHaarMeasure (m : Measure G)] (c : ℕ)
    (hcard : ∀ᵐ g ∂(m : Measure G), (p ⁻¹' {g}).encard = c)
    (hdis : RegularRowsTileDisjoint p c π) (hpos : 0 < c) :
    (regularEnumerations p c).Nonempty ∧
      ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
        Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hdense : Dense {g : G | (p ⁻¹' {g}).encard = c} := (m : Measure G).dense_of_ae hcard
  obtain ⟨P,Q,hPQ,i,u,_,hneq⟩ := exists_projected_complete_packets_unequal_tile_multiplicity
    σ β hprim hP ℓ hlen.left d π φ hπflow p ρ hρ hequiv hfiner hpos hdense 1 zero_lt_one
  have hreg : (regularEnumerations p c).Nonempty := by
    by_contra! h
    have hx := P.property
    simp [completePackets_def,h] at hx
  let : CompactSpace (completePackets p c) :=
    isCompact_iff_compactSpace.mp (isClosed_closure (s := regularEnumerations p c)).isCompact
  let Y := samePhasePairs (packetPhase p c)
  let : CompactSpace Y := isCompact_iff_compactSpace.mp (isClosed_samePhasePairs (packetPhase p
      c)).isCompact
  let ψ : Flow ℝ G :=
    { toFun := fun t g ↦ ρ t+g
      cont' := (hρ.comp continuous_fst).add continuous_snd
      map_add' := fun t s g ↦ by simp [add_assoc]
      map_zero' := fun g ↦ by simp }
  have hψ (t : ℝ) : Semiconj p (φ t) (ψ t) := hequiv t
  let flow := samePhaseFlow (packetPhase p c) (completePacketFlow p c φ ψ hψ) ψ
    (packetPhase_semiconj p c φ ψ hψ)
  let L (w : Y) := π ∘ w.val.fst.val.snd
  let R (w : Y) := π ∘ w.val.snd.val.snd
  have hL (j : Fin c) : Continuous (fun w ↦ L w j) := by
    dsimp only [L, Function.comp_apply]
    fun_prop
  have hR (j : Fin c) : Continuous (fun w ↦ R w j) := by
    dsimp only [R, Function.comp_apply]
    fun_prop
  have hphase (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w)) :
      ∃ x, π x=T ∧ p x=w.val.fst.val.fst := by
    rcases hT with ⟨j,rfl⟩ | ⟨j,rfl⟩
    · exact ⟨_,rfl,completePacket_row_phase w.val.fst j⟩
    · exact ⟨_,rfl,(completePacket_row_phase w.val.snd j).trans w.property.symm⟩
  have hcom (w : Y) (T : Suspension σ ℓ) (hT : T ∈ range (L w) ∪ range (R w))
      (U : Suspension σ ℓ) (hU : U ∈ range (L w) ∪ range (R w)) : d.phase T = d.phase U := by
    obtain ⟨x,rfl,hx⟩ := hphase w T hT
    obtain ⟨y,rfl,hy⟩ := hphase w U hU
    exact hfiner _ _ (hx.trans hy.symm)
  obtain ⟨δ,hδ,hsep⟩ := projected_regular_row_separation d hlen.left π p hfiner hdis
  obtain ⟨B,hB,hnull,hdet⟩ := exists_closed_null_native_packet_event flow d hlen.left L R hL hR hcom
    (fun μ hμ ↦ invariant_ae_permuted_projected_rows p c π φ ψ hψ hd (fun _ _ ↦ rfl)
      m hcard hδ hsep μ hμ)
  let w : Y := ⟨(P,Q),hPQ⟩
  let pair := projectedPacketImageIterate p c F A hF hA hs w
  have hi (n : ℕ) (j : Fin c) := projectedPacketImageIterate_rows p c F A hF hA hs π
    (nativeInflation σ β ℓ hprim.nonerasing hlen) hπ w n j
  refine ⟨hreg, ?_⟩
  exact exists_small_cycle_of_observed_packet_pair flow hB hnull σ β ℓ hprim
    hP hlen d hpos (L w) (R w)
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inl (mem_range_self j)))
    (fun j ↦ hcom w _ (Or.inl (mem_range_self _)) _ (Or.inr (mem_range_self j)))
    u i hneq L R pair (fun t y j ↦ hπflow t (y.val.fst.val.snd j))
    (fun t y j ↦ hπflow t (y.val.snd.val.snd j))
    (fun n j ↦ (hi n j).left) (fun n j ↦ (hi n j).right) hdet

section History

private theorem history_small_cycle [Nat.AtLeastTwo AlphabetSize.card]
    {σ : Substitution} {β : ℝ} {ℓ : Letter → ℝ}
    {hp : IsPrimitive σ} {hl : IsPerronLength σ β ℓ}
    (d : NativeTorusLift σ β ℓ)
    [MeasurableSpace d.historyGroup] [BorelSpace d.historyGroup]
    (hP : IsIrreduciblePisot σ β) (o : NativeHistory hp hl) :
    ∃ C : Chain, C ≠ 0 ∧ boundary C = 0 ∧
      Tendsto (fun n : ℕ ↦ Strip.chainL1 ((edgeSubstitution σ)^[n] C) / β ^ n) atTop (𝓝 0) := by
  let : MeasurableSpace (NativeHistory hp hl) := borel _
  let : BorelSpace (NativeHistory hp hl) := ⟨rfl⟩
  let hb := (zero_lt_one.trans hP.2.1).ne'
  let p := d.historyFactor hb o
  let u : C(NativeHistory hp hl,Suspension σ ℓ) :=
    ⟨fun x => x.val 0,NativeHistory.continuous_level 0⟩
  let φ := NativeHistory.flow hp hl hb
  let F : C(NativeHistory hp hl,NativeHistory hp hl) :=
    ⟨NativeHistory.inflation hp hl,(NativeHistory.inflation hp hl).continuous⟩
  let A : C(d.historyGroup,d.historyGroup) :=
    ⟨d.affineInflation hb o,(d.affineInflation hb o).continuous⟩
  have hfiner (x y : NativeHistory hp hl) (h : p x=p y) :
      d.phase (u x)=d.phase (u y) := (d.historyFactor_eq_iff hb o x y).mp h 0
  obtain ⟨c,hc,hcard,hgood⟩ := d.exists_dense_disjoint_history_fibres hP.2.1 o
  have hdis : RegularRowsTileDisjoint p c u := by
    intro w hw j k hjk
    exact ((d.regularEnumerations_subset_disjointPacketSet p u c hfiner hgood hw).2 j k hjk).2
  exact (exists_small_cycle_of_regular_packets σ β ℓ hp hP hl d u φ
    (fun t x => by change translate σ ℓ (t/β^0) (x.val 0) = _; simp [u])
    p d.historyRotation d.continuous_historyRotation d.denseRange_historyRotation
    (d.historyFactor_flow hb o) hfiner F A
    (NativeHistory.inflation hp hl).bijective (d.affineInflation hb o).injective
    (d.historyFactor_inflation hb o) (fun x => rfl)
    d.historyHaar c hcard hdis hc).2

end History

private theorem native_cycleNormComparison
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hP : IsIrreduciblePisot σ β) (hℓ : IsPerronLength σ β ℓ) : CycleNormComparison σ := by
  intro C D hne hC hD
  have hsize : Fintype.card Letter - 1 + 1 = Fintype.card Letter := by
    have hcard : 0 < Fintype.card Letter := Fintype.card_pos
    omega
  exact native_cycle_comparison_from_finite_independence σ β ℓ hP hℓ
    (Fintype.card Letter - 1) hsize C D hC hD
    (native_initial_iterates_fraction_independent σ β ℓ hP hℓ C hne)

private theorem incidence_power_on_population (σ : Substitution) (n : ℕ) (d : Population) :
    (((incidence σ).map (Int.castRingHom ℝ)) ^ n).mulVec (fun i ↦ (d i : ℝ)) =
      fun i ↦ (((pushPopulation σ)^[n] d) i : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Function.iterate_succ_apply']
    exact funext (fun i ↦ ((Int.castRingHom ℝ).map_mulVec (incidence σ) _ i).symm)

private theorem physicalHeight_eq_dotProduct (q : Letter → ℝ) (v : Population) :
    physicalHeight q v = q ⬝ᵥ (fun i ↦ (v i : ℝ)) := by
  simp [physicalHeight_def, Perron.populationHeight_def, dotProduct, Rat.smul_def, mul_comm]

/-- Let `σ` be an irreducible Pisot substitution with eigenvalue `β`, and let `f ≠ 0` be
a right `β`-eigenvector of its incidence matrix. If `q ⬝ᵥ f = 0`, each finite set of populations
`D` admits a nonnegative summable majorant `b` such that
`|physicalHeight q ((pushPopulation σ)^[n] d)| ≤ b n` for every `n` and every `d ∈ D`. -/
private theorem stable_population_majorant (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f) (hq : q ⬝ᵥ f = 0)
    (D : Finset Population) :
    ∃ b : ℕ → ℝ, (∀ n, 0 ≤ b n) ∧ Summable b ∧
      ∀ n d, d ∈ D → |physicalHeight q ((pushPopulation σ)^[n] d)| ≤ b n := by
  let b (n : ℕ) := ∑ d ∈ D, |physicalHeight q ((pushPopulation σ)^[n] d)|
  refine ⟨b, fun n ↦ Finset.sum_nonneg (fun _ _ ↦ abs_nonneg _), ?_, ?_⟩
  · apply summable_sum
    intro d _
    simpa only [physicalHeight_eq_dotProduct, incidence_power_on_population] using
      summable_stable_row_mulVec σ β hP f q hf0 hf hq (fun i ↦ (d i : ℝ))
  · intro n d hd
    exact Finset.single_le_sum (f := fun v ↦ |physicalHeight q ((pushPopulation σ)^[n] v)|)
      (fun _ _ ↦ abs_nonneg _) hd

/-- On a one-letter alphabet a nonzero integral displacement moves a tile by at least
its own length, precluding positive overlap. -/
private theorem offset_eq_zero_of_subsingleton [Subsingleton Letter] (ℓ : Letter → ℝ)
    (i : Letter) (z : Population) (hi : 0 < ℓ i) (ho : PositiveParentOverlap ℓ i i z) :
    z = 0 := by
  obtain ⟨a, b, hab, ha, hb, hza, hbz⟩ := ho
  have hh : physicalHeight ℓ z = ℓ i * (z i : ℝ) := by
    rw [physicalHeight_eq_int_dot, dotProduct]
    apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
    intro j _ hj
    exact (hj (Subsingleton.elim j i)).elim
  have hup : z i < 1 := by
    by_contra! h
    have h' : (1 : ℝ) ≤ z i := by exact_mod_cast h
    have hle : ℓ i ≤ physicalHeight ℓ z := by
      rw [hh]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h' hi.le
    exact hab.not_ge (hb.trans (hle.trans hza))
  have hlo : -1 < z i := by
    by_contra! h
    have h' : (z i : ℝ) ≤ -1 := by exact_mod_cast h
    have hle : physicalHeight ℓ z ≤ -ℓ i := by
      rw [hh]
      simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left h' hi.le
    have hn : physicalHeight ℓ z + ℓ i ≤ 0 := by
      simpa only [neg_add_cancel] using add_le_add hle (le_refl (ℓ i))
    exact hab.not_ge (hbz.trans (hn.trans ha))
  funext j
  rw [Subsingleton.elim j i, Pi.zero_apply]
  omega

/-- For a primitive irreducible Pisot substitution `σ` with eigenvalue `β` and Perron lengths
`ℓ`, two parents with `PositiveParentOverlap ℓ i j z` share a positioned descendant at a common
inflation depth `n`. On a one-letter alphabet the parents already coincide at depth zero. -/
theorem exists_common_descendant_of_overlap
    (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hl : IsPerronLength σ β ℓ)
    (i j : Letter) (z : Population) (ho : PositiveParentOverlap ℓ i j z) :
    ∃ (n : ℕ) (e : PositionedLetter), e ∈ occurrences 0 (iterWord σ n [i]) ∧
      e ∈ occurrences ((pushPopulation σ)^[n] z) (iterWord σ n [j]) := by
  by_cases htwo : 2 ≤ AlphabetSize.card
  · let : Nat.AtLeastTwo AlphabetSize.card := ⟨htwo⟩
    obtain ⟨d⟩ := exists_native_torus_lift σ β ℓ hp hP hl
    let : MeasurableSpace d.historyGroup := borel _
    let : BorelSpace d.historyGroup := ⟨rfl⟩
    obtain ⟨o⟩ := NativeHistory.nonempty hp hl (zero_lt_one.trans hP.right.left).ne'
    obtain ⟨C, hne, hcl, hsmall⟩ := history_small_cycle d hP o
    exact exists_common_descendant_of_small_cycle σ β ℓ hP hl
      (native_cycleNormComparison σ β ℓ hP hl) C hne hcl hsmall i j z ho
  have : Subsingleton Letter := ⟨fun a b ↦ Fin.ext (by omega)⟩
  have hij : j = i := Subsingleton.elim _ _
  subst j
  have hz := offset_eq_zero_of_subsingleton ℓ i z (hl.left i) ho
  subst z
  refine ⟨0, (0, i), ?_⟩
  simp [iterWord_zero, occurrences_cons]

private theorem prefix_bound (σ : Substitution) (β : ℝ)
    (hP : IsIrreduciblePisot σ β) (f q : Letter → ℝ) (hf0 : f ≠ 0)
    (hf : ((incidence σ).map (Int.castRingHom ℝ)).mulVec f = β • f)
    (hq : q ⬝ᵥ f = 0) (w : Word) :
    ∃ K : ℝ, ∀ (n : ℕ) (p : Word) (i : Letter) (r : Word), iterWord σ n w = p ++ i :: r →
      |physicalHeight q (population p)| ≤ K := by
  classical
  let D := properPrefixDigits σ ∪
    (Finset.range (w.length + 1)).image (fun i ↦ population (w.take i))
  obtain ⟨b, hb, hs, hd⟩ := stable_population_majorant σ β hP f q hf0 hf hq D
  refine ⟨∑' j, b j, ?_⟩
  have digits (n : ℕ) (p : Word) (i : Letter) (r : Word)
      (he : iterWord σ n w = p ++ i :: r) :
      ∃ v : Fin (n + 1) → Population, (∀ j, v j ∈ D) ∧
        population p = ∑ j, (pushPopulation σ)^[j.val] (v j) := by
    induction n generalizing p i r with
    | zero =>
      rw [iterWord_zero] at he
      refine ⟨fun _ ↦ population p, fun _ ↦ Finset.mem_union_right _ ?_, by simp⟩
      refine Finset.mem_image.mpr ⟨p.length, Finset.mem_range.mpr ?_, ?_⟩
      · rw [he, List.length_append]; omega
      · rw [he, List.take_left]
    | succ n ih =>
      obtain ⟨t, a, s, d, ht, hmem, heq⟩ := remove_last_prefix_digit σ (iterWord σ n w) p i r he
      obtain ⟨v, hv, hv'⟩ := ih t a s ht
      refine ⟨Fin.cons d v, fun j ↦ Fin.cases (Finset.mem_union_left _ hmem) hv j, ?_⟩
      rw [Fin.sum_univ_succ, heq, hv', map_sum]
      simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ,
        Function.iterate_zero_apply, Function.iterate_succ_apply']
      exact add_comm _ _
  intro n p i r he
  obtain ⟨v, hv, heq⟩ := digits n p i r he
  rw [heq, map_sum]
  calc
    _ ≤ ∑ j : Fin (n + 1), |physicalHeight q ((pushPopulation σ)^[j.val] (v j))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (n + 1), b j.val := Finset.sum_le_sum (fun j _ ↦ hd _ _ (hv j))
    _ = ∑ j ∈ Finset.range (n + 1), b j := Fin.sum_univ_eq_sum_range b _
    _ ≤ ∑' j, b j := hs.sum_le_tsum _ (fun j _ ↦ hb j)

/-- For a primitive irreducible Pisot substitution `σ` with eigenvalue `β` and arbitrary
positive lengths `ℓ`, one finite set `D` contains every proper prefix difference
`population q - population p` of absolute physical height at most `R`, uniformly over all
inflation depths `n` of the two fixed words `v` and `w`. -/
theorem finite_prefix_offsets (σ : Substitution) (β : ℝ) (ℓ : Letter → ℝ)
    (hp : IsPrimitive σ) (hP : IsIrreduciblePisot σ β) (hℓ : ∀ i, 0 < ℓ i)
    (v w : Word) (R : ℝ) :
    ∃ D : Set Population, D.Finite ∧
      ∀ (n : ℕ) (p q : Word) (i j : Letter) (r s : Word),
        iterWord σ n v = p ++ i :: r → iterWord σ n w = q ++ j :: s →
        |physicalHeight ℓ (population q - population p)| ≤ R →
        population q - population p ∈ D := by
  classical
  obtain ⟨f, hf, _, he⟩ := exists_native_perron_frequency σ β hp hP
  have hf0 : f ≠ 0 := fun h ↦ (hf 0).ne' (congrFun h 0)
  have hm : 0 < ℓ ⬝ᵥ f := Finset.sum_pos (fun i _ ↦ mul_pos (hℓ i) (hf i))
    Finset.univ_nonempty
  let c (i : Letter) := f i / (ℓ ⬝ᵥ f)
  let row (i j : Letter) := (if i = j then (1 : ℝ) else 0) - c i * ℓ j
  have evalRow (i : Letter) (x : Letter → ℝ) :
      row i ⬝ᵥ x = x i - c i * (ℓ ⬝ᵥ x) := by
    simp [dotProduct, row, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hr (i : Letter) : row i ⬝ᵥ f = 0 := by
    rw [evalRow]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hm.ne', sub_self]
  choose A hA using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) v
  choose B hB using fun i ↦ prefix_bound σ β hP f (row i) hf0 he (hr i) w
  choose N hN using fun i ↦ exists_nat_gt (B i + A i + |c i| * R)
  refine ⟨Set.univ.pi (fun i ↦ Icc (-(N i : ℤ)) (N i : ℤ)),
    Set.Finite.pi (fun i ↦ finite_Icc _ _), ?_⟩
  intro n p q i j r s hv hw hR a _
  let z := population q - population p
  have hz : (z a : ℝ) = physicalHeight (row a) z + c a * physicalHeight ℓ z := by
    rw [physicalHeight_eq_int_dot, physicalHeight_eq_int_dot, evalRow, sub_add_cancel]
  have ha : |(z a : ℝ)| ≤ N a := by
    rw [hz]
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ ?_) (hN a).le)
    · dsimp only [z]
      rw [map_sub]
      exact (abs_sub _ _).trans (add_le_add (hB a n q j s hw) (hA a n p i r hv))
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hR (abs_nonneg _)
  obtain ⟨hlo, hhi⟩ := abs_le.mp ha
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩

end

end

end Papers.periodic_ar_algebraic_transcendence.BalancedPairs
