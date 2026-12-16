import RauzyN4.OriginalRootPunctureLocalLC1
import RauzyN4.OriginalRootCofaceNeighborhoods
import RauzyN4.OriginalRootLC1FromAtlas

/-! Every continuous based loop in an actual punctured original root admits a finite
cover by original positive coface neighborhoods whose ENTIRE envelopes avoid the
deleted point. Moreover, every loop contained in one such envelope contracts in
that same punctured envelope. This is the finite geometric input for the remaining
global punctured-root H1 calculation; it does not itself prove the finite nerve is
acyclic or that punctured H1 vanishes. -/

noncomputable section
open Set Filter Topology Metric
namespace RauzyN4.PunctureGeometry
open RauzyN4.Coloured.Common.OriginalLC1

def punctureOpenLabel (r : Fin 12) (x : rootContact r) (n : ℕ)
    (B : RootCovers.Label r n) : Set (Puncture r x) :=
  Subtype.val ⁻¹' RootCovers.openLabel r n B

def punctureEnvelope (r : Fin 12) (x : rootContact r) (n : ℕ)
    (B : RootCovers.Label r n) : Set (Puncture r x) :=
  Subtype.val ⁻¹' RootCovers.envelope r n B

theorem punctureOpenLabel_isOpen (r : Fin 12) (x : rootContact r) (n : ℕ)
    (B : RootCovers.Label r n) : IsOpen (punctureOpenLabel r x n B) := by
  exact (RauzyN4.Coface.openSet_isOpen (RootCovers.piece r n)
    (RootCovers.piece_closed r n) B.val).preimage continuous_subtype_val

theorem punctureOpenLabel_subset_envelope (r : Fin 12) (x : rootContact r)
    (n : ℕ) (B : RootCovers.Label r n) :
    punctureOpenLabel r x n B ⊆ punctureEnvelope r x n B := by
  intro y hy
  exact RootCovers.open_in_envelope r n B hy

theorem punctureEnvelope_loops_fill
    (r : Fin 12) (x : rootContact r) (n : ℕ)
    (B : RootCovers.Label r n)
    (havoid : x ∉ RootCovers.envelope r n B)
    {a : Puncture r x} (p : Path a a)
    (hp : ∀ t, p t ∈ punctureEnvelope r x n B) :
    ∃ H : p.Homotopy (Path.refl a),
      ∀ z : AllLoopFill.Square, H z ∈ punctureEnvelope r x n B := by
  let q : Path a.val a.val := p.map continuous_subtype_val
  have hq : ∀ t, q t ∈ RootCovers.envelope r n B := fun t => hp t
  obtain ⟨H,hH⟩ := RootCovers.envelope_loops_fill
    Coloured.Common.UnionGraphs.Finite.expanded r n B q hq
  have havoidH : ∀ z, H z ≠ x := by
    intro z hz
    apply havoid
    rw [← hz]
    exact hH z
  have hrmap : (Path.refl a).map continuous_subtype_val=Path.refl a.val := by
    apply Path.ext
    funext t
    rfl
  let Hroot : (p.map continuous_subtype_val).Homotopy
      ((Path.refl a).map continuous_subtype_val) := H.cast rfl hrmap.symm
  have havoidRoot : ∀ z, Hroot z ≠ x := fun z => havoidH z
  let HL := liftAvoidingHomotopy (p:=p) (q:=Path.refl a) Hroot havoidRoot
  refine ⟨HL,?_⟩
  intro z
  exact hH z

theorem rootPuncture_loop_uniform_avoidance
    {r : Fin 12} {x : rootContact r} {a : Puncture r x}
    (p : Path a a) :
    ∃ ε > 0, ∀ t : unitInterval, ε ≤ dist (p t).val x := by
  let f : unitInterval → ℝ := fun t => dist (p t).val x
  have hf : Continuous f :=
    (continuous_subtype_val.comp p.continuous).dist continuous_const
  obtain ⟨t0,_,hmin⟩ := isCompact_univ.exists_isMinOn
    (Set.univ_nonempty) hf.continuousOn
  have hpos : 0 < f t0 := dist_pos.mpr (p t0).property
  refine ⟨f t0 / 2, div_pos hpos (by norm_num),?_⟩
  intro t
  have hle : f t0 ≤ f t := hmin (Set.mem_univ t)
  dsimp [f]
  dsimp [f] at hle
  linarith

theorem rootPuncture_loop_avoiding_coface_cover
    {r : Fin 12} {x : rootContact r} {a : Puncture r x}
    (p : Path a a) :
    ∃ m : ℕ, ∃ T : Finset (RootCovers.Label r (16*m)),
      Set.range p ⊆ ⋃ B ∈ T, punctureOpenLabel r x (16*m) B ∧
      ∀ B ∈ T, x ∉ RootCovers.envelope r (16*m) B := by
  classical
  obtain ⟨ε,hε,hmargin⟩ := rootPuncture_loop_uniform_avoidance p
  have htend : Tendsto (fun m : ℕ => 36*(1/9 : ℝ)^m) atTop (𝓝 (0 : ℝ)) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (by norm_num : |(1/9 : ℝ)|<1)
    simpa [mul_comm] using h.mul_const 36
  obtain ⟨m,hm⟩ := (htend.eventually (Iio_mem_nhds hε)).exists
  let U : RootCovers.Label r (16*m) → Set (Puncture r x) :=
    fun B => punctureOpenLabel r x (16*m) B
  have hopen : ∀ B, IsOpen (U B) := fun B => punctureOpenLabel_isOpen r x _ B
  have hcoverAll : (Set.univ : Set (Puncture r x)) ⊆ ⋃ B, U B := by
    intro y _
    obtain ⟨B,hB⟩ := RauzyN4.Coface.labels_cover
      (RootCovers.piece r (16*m)) (RootCovers.piece_cover r (16*m)) y.val
    exact Set.mem_iUnion.mpr ⟨B,hB⟩
  have hcompact : IsCompact (Set.range p) := isCompact_range p.continuous
  obtain ⟨T,hT⟩ := hcompact.elim_finite_subcover U hopen
    ((Set.subset_univ _).trans hcoverAll)
  let T' : Finset (RootCovers.Label r (16*m)) :=
    T.filter (fun B => ∃ t : unitInterval,
      (p t).val ∈ RootCovers.openLabel r (16*m) B)
  refine ⟨m,T',?_,?_⟩
  · intro y hy
    obtain ⟨t,rfl⟩ := hy
    have hpT := hT (Set.mem_range_self t)
    obtain ⟨B,hB,hpB⟩ := Set.mem_iUnion₂.mp hpT
    apply Set.mem_iUnion₂.mpr
    refine ⟨B,?_,hpB⟩
    simp only [T', Finset.mem_filter]
    exact ⟨hB,⟨t,hpB⟩⟩
  · intro B hB hxB
    have hB' : B ∈ T.filter (fun B => ∃ t : unitInterval,
        (p t).val ∈ RootCovers.openLabel r (16*m) B) := by
      simpa only [T'] using hB
    obtain ⟨hBT, t, hpt⟩ := Finset.mem_filter.mp hB' 
    have hptE : (p t).val ∈ RootCovers.envelope r (16*m) B :=
      RootCovers.open_in_envelope r (16*m) B hpt
    have hd := RootCovers.envelope_diameter r m B hptE hxB
    have hlower := hmargin t
    linarith

end RauzyN4.PunctureGeometry
