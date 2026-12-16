import RauzyN4.OriginalRootPunctureSmallCoverBoundaryCompatibility
import RauzyN4.OriginalRootPunctureCompactSmallFill
import RauzyN4.OriginalRootPunctureHitSingularChains

/-! Uniform smallness for all actual generator realizations of a finite stage.
Carriers are collected BEFORE sums, so cancellation does not erase support.
The prescribed lower depth is numerical, not a claim that covers are nested. -/
noncomputable section
open Set Filter Topology Metric CategoryTheory CategoryTheory.Limits
open AlgebraicTopology ContinuousMap Module
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.UniformStage
open RauzyN4.Coloured.Common.OriginalLC1
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {r : Fin 12} {x : rootContact r}

theorem compact_cover_at_least
    (K : Set (Puncture r x)) (hK : IsCompact K) (floor : ℕ) :
    ∃ D : CompactAvoidingCofaceCover K, floor ≤ D.depth := by
  classical
  obtain ⟨ε, hε, hmargin⟩ := rootPuncture_compact_uniform_avoidance K hK
  have htend : Tendsto (fun m : ℕ => 36 * (1 / 9 : ℝ)^m)
      atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1 / 9 : ℝ)| < 1)
    simpa [mul_comm] using h.mul_const 36
  obtain ⟨m, hmFloor, hm⟩ :=
    ((eventually_ge_atTop floor).and
      (htend.eventually (Iio_mem_nhds hε))).exists
  let U : RootCovers.Label r (16 * m) → Set (Puncture r x) :=
    fun B => punctureOpenLabel r x (16 * m) B
  have hopen : ∀ B, IsOpen (U B) := fun B => punctureOpenLabel_isOpen r x _ B
  have hcover : (Set.univ : Set (Puncture r x)) ⊆ ⋃ B, U B := by
    intro y _
    obtain ⟨B, hB⟩ := RauzyN4.Coface.labels_cover
      (RootCovers.piece r (16 * m)) (RootCovers.piece_cover r (16 * m)) y.val
    exact Set.mem_iUnion.mpr ⟨B, hB⟩
  obtain ⟨T, hT⟩ := hK.elim_finite_subcover U hopen
    ((Set.subset_univ K).trans hcover)
  let T' := T.filter (fun B => ∃ y ∈ K,
    y.val ∈ RootCovers.openLabel r (16 * m) B)
  refine ⟨⟨m, T', ?_, ?_⟩, hmFloor⟩
  · intro y hy
    obtain ⟨B, hBT, hyB⟩ := Set.mem_iUnion₂.mp (hT hy)
    apply Set.mem_iUnion₂.mpr
    refine ⟨B, ?_, hyB⟩
    simp only [T', Finset.mem_filter]
    exact ⟨hBT, y, hy, hyB⟩
  · intro B hB hxB
    obtain ⟨_, y, hyK, hyB⟩ := Finset.mem_filter.mp hB
    have hyE := RootCovers.open_in_envelope r (16 * m) B hyB
    have hd := RootCovers.envelope_diameter r m B hyE hxB
    have hlower := hmargin y hyK
    linarith

theorem chainsIn_mono (n : ℕ) {A B : Set (Puncture r x)} (hAB : A ⊆ B) :
    integralSingularChainsIn n A ≤ integralSingularChainsIn n B := by
  rw [integralSingularChainsIn_eq_span_basis, integralSingularChainsIn_eq_span_basis]
  apply Submodule.span_mono
  rintro z ⟨σ, hσ, rfl⟩
  exact ⟨σ, hσ.trans hAB, rfl⟩

theorem finite_family_compact_carrier {ι : Type} [Finite ι]
    (degree : ι → ℕ)
    (c : (i : ι) → (integralSingularChains (Puncture r x)).X (degree i)) :
    ∃ K : Set (Puncture r x), IsCompact K ∧
      ∀ i, c i ∈ integralSingularChainsIn (degree i) K := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  choose K hK hc using
    (fun i => exists_isCompact_integralSingularChainsIn (degree i) (c i))
  refine ⟨⋃ i, K i, isCompact_iUnion hK, ?_⟩
  intro i
  exact chainsIn_mono (degree i) (Set.subset_iUnion K i) (hc i)

structure UniformSmallFamily {ι : Type}
    (degree : ι → ℕ)
    (c : (i : ι) → (integralSingularChains (Puncture r x)).X (degree i))
    (floor : ℕ) where
  carrier : Set (Puncture r x)
  compact : IsCompact carrier
  carried : ∀ i, c i ∈ integralSingularChainsIn (degree i) carrier
  coverData : CompactAvoidingCofaceCover carrier
  depth_ge : floor ≤ coverData.depth
  threshold : ℕ
  small : ∀ k ≥ threshold, ∀ i,
    integralSingularSubdivisionIterate (degree i) k (c i) ∈
      integralSingularSmallChains (degree i) coverData.openSet

theorem uniformSmallFamily_nonempty {ι : Type} [Finite ι]
    (degree : ι → ℕ)
    (c : (i : ι) → (integralSingularChains (Puncture r x)).X (degree i))
    (floor : ℕ) : Nonempty (UniformSmallFamily degree c floor) := by
  classical
  letI : Fintype ι := Fintype.ofFinite ι
  obtain ⟨K, hK, hc⟩ := finite_family_compact_carrier degree c
  obtain ⟨D, hD⟩ := compact_cover_at_least K hK floor
  let E (i : ι) : ChainAvoidingCofaceCarrier (degree i) (c i) := ⟨K, hK, hc i, D⟩
  have hsmall (i : ι) : ∃ N : ℕ, ∀ k ≥ N,
      integralSingularSubdivisionIterate (degree i) k (c i) ∈
        integralSingularSmallChains (degree i) D.openSet :=
    (E i).exists_ambient_subdivision_small
  choose N hN using hsmall
  let Nmax := Finset.univ.sup N
  refine ⟨⟨K, hK, hc, D, hD, Nmax, ?_⟩⟩
  intro k hk i
  have hi : N i ≤ Nmax := Finset.le_sup (Finset.mem_univ i)
  exact hN i k (hi.trans hk)

def uniformSmallFamily {ι : Type} [Finite ι]
    (degree : ι → ℕ)
    (c : (i : ι) → (integralSingularChains (Puncture r x)).X (degree i))
    (floor : ℕ) : UniformSmallFamily degree c floor :=
  Classical.choice (uniformSmallFamily_nonempty degree c floor)

theorem linear_image_mem_from_basis {I M : Type}
    [AddCommGroup M] [Module ℤ M]
    (f : (I →₀ ℤ) →ₗ[ℤ] M) (S : Submodule ℤ M)
    (h : ∀ i, f (Finsupp.single i 1) ∈ S) (c : I →₀ ℤ) : f c ∈ S := by
  let q : (I →₀ ℤ) →ₗ[ℤ] M ⧸ S := S.mkQ.comp f
  have hq : q = 0 := by
    apply Finsupp.lhom_ext'
    intro i
    apply LinearMap.ext_ring
    change S.mkQ (f (Finsupp.single i 1)) = 0
    exact (Submodule.Quotient.mk_eq_zero S).mpr (h i)
  have hc := LinearMap.congr_fun hq c
  change S.mkQ (f c) = 0 at hc
  exact (Submodule.Quotient.mk_eq_zero S).mp hc

abbrev StageGenerator (r : Fin 12) (x : rootContact r) (n : ℕ) :=
  HitVertex r x n ⊕
    (DowkerOne.Edge (HitRelation r x n) ⊕ DowkerOne.Triangle (HitRelation r x n))

instance stageGeneratorFinite (r : Fin 12) (x : rootContact r) (n : ℕ) :
    Finite (StageGenerator r x n) := by
  letI : Finite (DowkerOne.Edge (HitRelation r x n)) := DowkerOne.finite_edges _
  letI : Finite (DowkerOne.Triangle (HitRelation r x n)) := DowkerOne.finite_triangles _
  infer_instance

def generatorDegree {r : Fin 12} {x : rootContact r} {n : ℕ} :
    StageGenerator r x n → ℕ
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

def realizedGenerator {r : Fin 12} {x : rootContact r} {n : ℕ} :
    (g : StageGenerator r x n) →
      (integralSingularChains (Puncture r x)).X (generatorDegree g)
  | .inl v => hitVertexChainValue v
  | .inr (.inl e) => hitEdgeChainValue e
  | .inr (.inr t) => hitTriangleFillChain t

abbrev StageData (r : Fin 12) (x : rootContact r) (n floor : ℕ) :=
  UniformSmallFamily (generatorDegree (r := r) (x := x) (n := n)) realizedGenerator floor

def stageData (r : Fin 12) (x : rootContact r) (n floor : ℕ) :
    StageData r x n floor := uniformSmallFamily generatorDegree realizedGenerator floor

def stageDataWithExtras {J : Type} [Finite J]
    (r : Fin 12) (x : rootContact r) (n floor : ℕ)
    (extraDegree : J → ℕ)
    (extra : (j : J) → (integralSingularChains (Puncture r x)).X (extraDegree j)) :
    UniformSmallFamily
      (Sum.elim (generatorDegree (r := r) (x := x) (n := n)) extraDegree)
      (fun g => match g with
        | .inl i => realizedGenerator i
        | .inr j => extra j) floor := uniformSmallFamily _ _ floor

def forgetStageExtras {J : Type}
    (r : Fin 12) (x : rootContact r) (n floor : ℕ)
    (extraDegree : J → ℕ)
    (extra : (j : J) → (integralSingularChains (Puncture r x)).X (extraDegree j))
    (E : UniformSmallFamily
      (Sum.elim (generatorDegree (r := r) (x := x) (n := n)) extraDegree)
      (fun g => match g with
        | .inl i => realizedGenerator i
        | .inr j => extra j) floor) : StageData r x n floor where
  carrier := E.carrier
  compact := E.compact
  carried i := E.carried (.inl i)
  coverData := E.coverData
  depth_ge := E.depth_ge
  threshold := E.threshold
  small k hk i := E.small k hk (.inl i)

end RauzyN4.PunctureGeometry.UniformStage
