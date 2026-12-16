import RauzyN4.OriginalCofaceContractionTransport

/-! All arbitrary original loops in a positive small coface envelope admit a
based continuous contraction inside that SAME envelope. The neighborhood is
not replaced by a graph image or a finite approximation. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1.RootCovers
open Cofaces Cofaces.Faces
set_option maxHeartbeats 5000000

variable (E : ∀ i : CoId,Expanded i)

theorem envelope_affine (r : Fin 12) (n : ℕ) (B : Label r n) :
    ∃ i : CoId,∃ b : Z4,Subtype.val '' envelope r n B=affineCarrier i n b := by
  obtain ⟨i,b,he⟩ := cells_recognized r n B
  refine ⟨i,b,?_⟩
  rw [envelope_image,carrier_same he,carrier_shift,image_image]
  rfl

include E in
/-- Every point of the resulting square is controlled, not just its circle. -/
theorem envelope_loops_fill (r : Fin 12) (n : ℕ) (B : Label r n)
    {a : rootContact r} (p : Path a a) (hp : ∀ t,p t ∈ envelope r n B) :
    ∃ H : p.Homotopy (Path.refl a),∀ t : AllLoopFill.Square,H t ∈ envelope r n B := by
  obtain ⟨i,b,he⟩ := envelope_affine r n B
  have image_root : affineCarrier i n b ⊆ rootContact r := by
    intro y hy
    rw [← he] at hy
    obtain ⟨z,hz,hzy⟩ := hy
    rw [← hzy]
    exact z.property
  let intoRoot : C(affineCarrier i n b,rootContact r) :=
    ⟨fun y => ⟨y.val,image_root y.property⟩,continuous_subtype_val.subtype_mk _⟩
  have intoEnvelope (y : affineCarrier i n b) : intoRoot y ∈ envelope r n B := by
    have hy : y.val ∈ Subtype.val '' envelope r n B :=
      Eq.mpr (congrArg (fun A : Set R4 => y.val ∈ A) he) y.property
    obtain ⟨z,hz,hzy⟩ := hy
    have hz' : z=intoRoot y := Subtype.ext hzy
    rwa [← hz']
  have p_mem (t : unitInterval) : (p t).val ∈ affineCarrier i n b := by
    rw [← he]
    exact ⟨p t,hp t,rfl⟩
  have ha : a.val ∈ affineCarrier i n b := by
    have h := p_mem 0
    simpa only [Path.source] using h
  let q : Path (⟨a.val,ha⟩ : affineCarrier i n b) ⟨a.val,ha⟩ := {
    toFun t := ⟨(p t).val,p_mem t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun x : rootContact r => x.val) p.source)
    target' := Subtype.ext (congrArg (fun x : rootContact r => x.val) p.target) }
  have hq := affine_loops_null E i n b q
  let H := (Classical.choice hq).map intoRoot
  have hpEq : q.map intoRoot.continuous=p := by
    apply Path.ext
    funext t
    rfl
  have hrEq : (Path.refl (⟨a.val,ha⟩ : affineCarrier i n b)).map intoRoot.continuous=Path.refl a := by
    apply Path.ext
    funext t
    rfl
  exact ⟨H.cast hpEq hrEq,fun t => intoEnvelope ((Classical.choice hq) t)⟩

include E in
/-- Uniform epsilon-delta LC1 on the actual complete original root. The
center, basepoint, and arbitrary continuous loop are all universally quantified. -/
theorem uniform_original_root_LC1 (r : Fin 12) :
    ∀ ε>0,∃ δ>0,δ≤ε ∧ ∀ x a : rootContact r,∀ p : Path a a,
      (∀ t : unitInterval,dist (p t) x<δ) →
      ∃ H : p.Homotopy (Path.refl a),∀ t : AllLoopFill.Square,dist (H t) x<ε := by
  intro ε hε
  have ht : Tendsto (fun m : ℕ => 36*(1/9:ℝ)^m) atTop (𝓝 0) := by
    have hp := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by norm_num : |(1/9:ℝ)|<1)
    simpa using hp.const_mul 36
  obtain ⟨m,hm⟩ := (ht.eventually (Iio_mem_nhds hε)).exists
  obtain ⟨η,hη,hcover⟩ := lebesgue r (16*m)
  refine ⟨min η ε,lt_min hη hε,min_le_right _ _,?_⟩
  intro x a p hp
  obtain ⟨B,hB⟩ := hcover x
  have hx : x ∈ envelope r (16*m) B := open_in_envelope r (16*m) B (hB (Metric.mem_ball_self hη))
  have hloop : ∀ t,p t ∈ envelope r (16*m) B := fun t =>
    open_in_envelope r (16*m) B (hB (lt_of_lt_of_le (hp t) (min_le_left _ _)))
  obtain ⟨H,hH⟩ := envelope_loops_fill E r (16*m) B p hloop
  exact ⟨H,fun t => lt_of_le_of_lt (envelope_diameter r m B (hH t) hx) hm⟩

end RauzyN4.Coloured.Common.OriginalLC1.RootCovers
