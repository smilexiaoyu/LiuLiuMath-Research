import LiuLiuMath.CRC.MaximalRank
import LiuLiuMath.CRC.MinimumPower

/-! # The maximal equicontinuous kernel is invariant under recognisable inflation -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set Filter Topology

variable {Y G : Type} [MetricSpace Y] [CompactSpace Y] [MetricSpace G] [CompactSpace G]
  {u : Flow ℝ Y} {v : Flow ℝ G} {g : Y → G}

theorem IsMaximalEquicontinuous.kernel (h : IsMaximalEquicontinuous u v g) (x y : Y) :
    g x = g y ↔ UnitMEF.MEF u.toFun x y := by
  refine ⟨?_, UnitMEF.mef_le_factor h.1 h.2.1⟩
  intro he
  let Z := UnitMEF.Factor u
  let : UniformSpace Z := UnitMEF.factorUniformSpace u
  let : T2Space Z := UnitMEF.factor_t2 u
  obtain ⟨f,⟨_,hf⟩,_⟩ := h.2.2 Z (UnitMEF.factorFlow u) (UnitMEF.project u)
    (UnitMEF.project_semiconjugacy u) (UnitMEF.factor_equicontinuous u)
  exact (UnitMEF.project_eq_iff _ _ _).mp ((hf x).symm.trans ((congrArg f he).trans (hf y)))

omit [CompactSpace Y] in
lemma rescaled_mef (p : Y → Y) (hp : Continuous p) (s : ℝ → ℝ)
    (hs : ∀ t x, p (u t x) = u (s t) (p x)) {x y : Y}
    (h : UnitMEF.MEF u.toFun x y) : UnitMEF.MEF u.toFun (p x) (p y) := by
  intro f hf
  apply h (f.comp ⟨p,hp⟩)
  change Equicontinuous (fun t z => f (p (u t z)))
  simp only [hs]
  have eq := UnitMEF.equicontinuous_pullback hf hp
  intro z U hU
  filter_upwards [eq z U hU] with w hw t
  exact hw (s t)

theorem IsMaximalEquicontinuous.rescale (h : IsMaximalEquicontinuous u v g)
    (p : Y ≃ₜ Y) {r : ℝ} (hr : 0 < r)
    (hs : ∀ t x, p (u t x) = u (r*t) (p x)) (x y : Y) :
    g (p x) = g (p y) ↔ g x = g y := by
  rw [h.kernel,h.kernel]
  refine ⟨?_,rescaled_mef p p.continuous (fun t => r*t) hs⟩
  have hi (t : ℝ) (x : Y) : p.symm (u t x) = u (t/r) (p.symm x) := by
    apply p.injective
    rw [p.apply_symm_apply,hs,mul_div_cancel₀ _ hr.ne',p.apply_symm_apply]
  intro he
  simpa using rescaled_mef p.symm p.symm.continuous (fun t => t/r) hi he

variable {A : Type*} {S : RealSubstitution A} {T : S.Charts Y} {D : Phase G}

/-- Concrete action laws imply the fibre transport used in the Baire argument.
The remaining vertex hypothesis is a consequence of strong regional proximality. -/
theorem IsMaximalEquicontinuous.physical (h : IsMaximalEquicontinuous u v g)
    (metric : T.PatchMetric) (act : T.move = u.toFun) (rot : D.move = v.toFun)
    (recognize : ∀ n, ∃ p : Y ≃ₜ Y, T.inflate n = p ∧
      ∀ t x, p (u t x) = u (S.ρ^n*t) (p x))
    (vertex : ∀ x y, g x = g y → T.JointVertex x y) :
    RealSubstitution.PhysicalFactor T D g where
  metric := metric
  moves t := by
    rw [act]
    have back (a : ℝ) (y : Y) : u (-a) (u a y) = y := by
      rw [← u.map_add,neg_add_cancel,u.map_zero_apply]
    exact ⟨Function.LeftInverse.injective (back t),
      fun y => ⟨u (-t) y,by rw [← u.map_add,add_neg_cancel,u.map_zero_apply]⟩⟩
  infl n := by
    obtain ⟨p,hp,_⟩ := recognize n
    rw [hp]
    exact p.bijective
  cont := h.1.cont
  equiv x t := by
    rw [act,rot]
    exact h.1.semiconj t x
  respect n := by
    obtain ⟨p,hp,hs⟩ := recognize n
    rw [hp]
    exact h.rescale p (pow_pos S.positive _) hs
  vertex := vertex

end LiuLiuMath.CRC
