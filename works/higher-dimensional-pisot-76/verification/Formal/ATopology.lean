/- Adapted independently from read-only planar-three-cubic 0977629191c0d639cada9054209cd03645e5d51d. Only four-label generic tiling topology; no spectral conclusion or coincidence is an input. -/
import ATopologyLanguage
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.Metrizable.Urysohn

/-! The local matching topology on the actual full hull. The definition uses
one common small translation on a closed anchor window, as in the generic
matching argument of Baseline/KSpectraTiling. -/
noncomputable section
open Set Filter Topology
namespace Aperiodic76
namespace Hull
variable {r : Rule}

/-- Exact agreement of labelled anchors. -/
def Agree (U V : Patch) (R : ℝ) : Prop :=
  ∀ i (a : P), ‖a‖ ≤ R → ((i,a) ∈ U ↔ (i,a) ∈ V)

/-- No label-dependent shifts are allowed. -/
def Match (U V : Hull r) (R ε : ℝ) : Prop :=
  ∃ t : P, ‖t‖ < ε ∧ Agree U.1 (shift t V.1) R

theorem Match.mono {U V : Hull r} {R B ε δ : ℝ}
    (h : Match U V R ε) (hB : B ≤ R) (hδ : ε ≤ δ) : Match U V B δ := by
  obtain ⟨t,ht,he⟩ := h
  exact ⟨t,ht.trans_le hδ,fun i a ha => he i a (ha.trans hB)⟩

theorem Match.refl (U : Hull r) (R : ℝ) {ε : ℝ} (hε : 0 < ε) : Match U U R ε :=
  ⟨0,by simpa using hε,by simp [Agree,shift]⟩

instance instTopology (r : Rule) : TopologicalSpace (Hull r) where
  IsOpen s := ∀ U ∈ s, ∃ R ε : ℝ, 0 < ε ∧ ∀ V, Match U V R ε → V ∈ s
  isOpen_univ := fun _ _ => ⟨0,1,zero_lt_one,fun _ _ => mem_univ _⟩
  isOpen_inter := by
    intro s t hs ht U hU
    obtain ⟨R,ε,hε,he⟩ := hs U hU.1
    obtain ⟨B,δ,hδ,hd⟩ := ht U hU.2
    exact ⟨max R B,min ε δ,lt_min hε hδ,fun V m =>
      ⟨he V (m.mono (le_max_left _ _) (min_le_left _ _)),
       hd V (m.mono (le_max_right _ _) (min_le_right _ _))⟩⟩
  isOpen_sUnion := by
    intro s hs U hU
    obtain ⟨t,ht,hu⟩ := mem_sUnion.mp hU
    obtain ⟨R,ε,hε,he⟩ := hs t ht U hu
    exact ⟨R,ε,hε,fun V h => mem_sUnion.mpr ⟨t,ht,he V h⟩⟩

instance instMeasurable (r : Rule) : MeasurableSpace (Hull r) := borel _
instance instBorel (r : Rule) : BorelSpace (Hull r) := ⟨rfl⟩

theorem isOpen_match (U : Hull r) (R ε : ℝ) :
    IsOpen {V | Match U V R ε} := by
  rintro V ⟨t,ht,he⟩
  refine ⟨R+‖t‖,ε-‖t‖,sub_pos.mpr ht,?_⟩
  rintro W ⟨s,hs,hf⟩
  refine ⟨t+s,(norm_add_le _ _).trans_lt (by linarith),?_⟩
  intro i a ha
  change (i,a) ∈ U.1 ↔ (i,a+(t+s)) ∈ W.1
  rw [← add_assoc]
  exact (he i a ha).trans (hf i (a+t) (norm_add_le_of_le ha le_rfl))

theorem match_mem_nhds (U : Hull r) (R ε : ℝ) (hε : 0 < ε) :
    {V | Match U V R ε} ∈ 𝓝 U :=
  (isOpen_match U R ε).mem_nhds (Match.refl U R hε)

theorem tendsto_iff {ι : Type*} {l : Filter ι} {f : ι → Hull r} {U : Hull r} :
    Tendsto f l (𝓝 U) ↔ ∀ R ε : ℝ, 0 < ε → ∀ᶠ n in l, Match U (f n) R ε := by
  refine ⟨fun ht R ε hε => ht (match_mem_nhds U R ε hε), ?_⟩
  intro h s hs
  obtain ⟨V,hV,ho,hw⟩ := mem_nhds_iff.mp hs
  obtain ⟨R,ε,hε,he⟩ := ho U hw
  exact (h R ε hε).mono fun i hi => hV (he (f i) hi)

/-- Positive action parameter t subtracts t from every anchor. -/
def act (t : P) (U : Hull r) : Hull r := ⟨shift t U.1,U.2.shift t⟩

@[simp] theorem mem_act (t : P) (U : Hull r) (i : Label) (a : P) :
    (i,a) ∈ (act t U).1 ↔ (i,a+t) ∈ U.1 := Iff.rfl

@[simp] theorem act_zero (U : Hull r) : act 0 U = U := by
  apply Subtype.ext
  ext ⟨i,a⟩
  simp

theorem act_add (s t : P) (U : Hull r) : act (s+t) U = act s (act t U) := by
  apply Subtype.ext
  ext ⟨i,a⟩
  simp [add_assoc]

theorem continuous_act (r : Rule) :
    Continuous (Function.uncurry (act (r := r))) := by
  refine continuous_iff_continuousAt.mpr fun ⟨t,U⟩ => tendsto_iff.mpr ?_
  intro R ε hε
  have ht : ∀ᶠ z : P × Hull r in 𝓝 (t,U), dist z.1 t < ε/2 :=
    (continuous_fst.tendsto (t,U)).eventually (Metric.ball_mem_nhds _ (half_pos hε))
  have hU : ∀ᶠ z : P × Hull r in 𝓝 (t,U), Match U z.2 (R+‖t‖) (ε/2) :=
    (continuous_snd.tendsto (t,U)).eventually (match_mem_nhds U _ _ (half_pos hε))
  filter_upwards [ht,hU] with z hz hm
  obtain ⟨s,hs,ha⟩ := hm
  rw [dist_comm,dist_eq_norm] at hz
  refine ⟨s+(t-z.1),(norm_add_le _ _).trans_lt (by linarith),?_⟩
  intro i a h
  change (i,a+t) ∈ U.1 ↔ (i,a+(s+(t-z.1))+z.1) ∈ z.2.1
  rw [show a+(s+(t-z.1))+z.1 = a+t+s by abel]
  exact ha i (a+t) (norm_add_le_of_le h le_rfl)

def ofRealPlane : (ℝ × ℝ) ≃L[ℝ] P := Complex.equivRealProdCLM.symm

def actReal (t : ℝ × ℝ) (U : Hull r) := act (ofRealPlane t) U

theorem actReal_anchor (t : ℝ × ℝ) (U : Hull r) (i : Label) (a : P) :
    (i,a) ∈ (actReal t U).1 ↔ (i,a+ofRealPlane t) ∈ U.1 := Iff.rfl

theorem continuous_actReal (r : Rule) :
    Continuous (Function.uncurry (actReal (r := r))) :=
  (continuous_act r).comp ((ofRealPlane.continuous.comp continuous_fst).prodMk continuous_snd)

end Hull

namespace Input
open Hull
variable (S : Input)

/-- By regular closedness, a covering tile meeting the interior of a second
tile in the same tiling must be the second tile. -/
theorem forced {T : Patch} (h : Legal S.toRule T) {a b : Tile}
    (ha : a ∈ T) (hb : b ∈ T) {x : P}
    (hx : x-a.2 ∈ interior (S.K a.1)) (hy : x-b.2 ∈ S.K b.1) : a = b := by
  let U := (fun y : P => y + b.2 - a.2) ⁻¹' interior (S.K a.1)
  have ho : IsOpen U := isOpen_interior.preimage
    ((continuous_id.add continuous_const).sub continuous_const)
  rw [← S.regular] at hy
  obtain ⟨w,hw,hw'⟩ := mem_closure_iff.mp hy U ho (by simpa [U] using hx)
  exact h.separate a ha b hb (w+b.2) hw (by simpa using hw')

theorem exact_window (U V : Hull S.toRule) (R : ℝ) :
    ∃ t : P, Agree V.1 (act t U).1 R := by
  obtain ⟨C,hC,hb⟩ := S.bound
  let F := {d ∈ V.1 | ‖d.2-0‖ ≤ (R+C)+C}
  obtain ⟨t,ht⟩ := S.realize_finite U.2
    (V.2.language F (S.finite_patch V.2 _ _) (fun _ h => h.1))
  have sub : F ⊆ (act t U).1 := fun d h => ht d h
  refine ⟨t,?_⟩
  intro i a ha
  refine ⟨fun h => sub ⟨h,by dsimp; rw [sub_zero]; linarith⟩,fun h => ?_⟩
  obtain ⟨x,hx⟩ := S.inside i
  obtain ⟨d,hd,hd'⟩ := V.2.cover (a+x)
  have hF : d ∈ F := by
    refine ⟨hd,?_⟩
    rw [sub_zero]
    simpa using norm_sub_le_of_le
      (norm_add_le_of_le ha (hb _ _ (interior_subset hx))) (hb _ _ hd')
  have he := S.forced (act t U).2 h (sub hF) (x := a+x) (by simpa using hx) hd'
  exact he.symm ▸ hd

theorem dense_orbit (U : Hull S.toRule) : DenseRange fun t => act t U := by
  intro V
  apply mem_closure_iff.mpr
  intro s hs hv
  obtain ⟨R,ε,hε,h⟩ := hs V hv
  obtain ⟨t,ht⟩ := S.exact_window U V R
  exact ⟨_,h (act t U) ⟨0,by simpa using hε,by simpa [Agree,shift,act] using ht⟩,
    mem_range_self t⟩

theorem dense_orbit_real (U : Hull S.toRule) : DenseRange fun t => actReal t U := by
  apply (S.dense_orbit U).mono
  rintro _ ⟨z,rfl⟩
  obtain ⟨t,rfl⟩ := ofRealPlane.surjective z
  exact ⟨t,rfl⟩

end Input
#print axioms Hull.continuous_actReal
#print axioms Input.dense_orbit_real
end Aperiodic76
