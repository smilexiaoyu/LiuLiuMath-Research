import LiuLiuMath.CRC.Regional
import LiuLiuMath.CRC.ReturnWindow

/-! # From ordinary regional proximality to exact joint vertices -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology MeasureTheory
variable {A : Type*} {Y : Type} [MetricSpace Y] [CompactSpace Y] {S : RealSubstitution A}
  (T : S.Charts Y)

/-- Nearby tilings have nearby vertices, uniformly in the centre. -/
lemma near_vertex (ε : ℝ) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x y, dist x y < δ →
      ∃ u v a b, T.occ x u a ∧ T.occ y v b ∧ |u-v| < ε := by
  by_contra! h
  choose x y hd hn using fun n : ℕ => h (1/((n:ℝ)+1)) (by positivity)
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq x
  have dh : Tendsto (fun n => dist (x n) (y n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => dist_nonneg) (fun i => (hd i).le) tendsto_one_div_add_atTop_nhds_zero_nat
  have hy : Tendsto (y ∘ φ) atTop (𝓝 z) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    have h' := (dh.comp hφ.tendsto_atTop).add (tendsto_iff_dist_tendsto_zero.mp hz)
    rw [zero_add] at h'
    exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
      exact (dist_triangle (y (φ n)) (x (φ n)) z).trans (by
        rw [dist_comm (y (φ n))];exact le_rfl)) h'
  obtain ⟨u,a,hx,_,_⟩ := T.center z
  have hs := T.localMatch hx (ε/2) (half_pos he)
  obtain ⟨n,⟨v,hv,hv'⟩,w,hw,hw'⟩ := ((hz.eventually hs).and (hy.eventually hs)).exists
  have small : |v-w| < ε := by
    obtain ⟨hv'l,hv'r⟩ := abs_lt.mp hv'
    obtain ⟨hw'l,hw'r⟩ := abs_lt.mp hw'
    rw [abs_lt]
    constructor <;> linarith
  exact (hn (φ n) v w a a hv hw).not_gt small

variable [Finite A] [Nonempty A] [MeasurableSpace Y] [BorelSpace Y]
  (μ : Measure Y) [IsFiniteMeasure μ] [Measure.Regular μ] [μ.IsOpenPosMeasure]
  {A₀ : Flow ℝ Y}

theorem joint (prim : Primitive S.σ) (pis : S.Conjugates) (lang : T.LegalPairs)
    (move : T.move = A₀.toFun) (inv : ∀ t, MeasurePreserving (A₀ t) μ μ)
    (minimal : ∀ x, DenseRange (fun t => A₀ t x))
    {x y : Y} (he : UnitMEF.MEF A₀ x y) : T.JointVertex x y := by
  intro u a v b hx hy
  let V : Set ℝ := {d | ∃ x' y' w z i j,
    T.occ x' u a ∧ T.occ y' v b ∧ T.occ x' w i ∧ T.occ y' z j ∧ d = (u-w)-(v-z)}
  have sub : V ⊆ T.differences := by
    rintro d ⟨x',y',w,z,i,j,h₁,h₂,h₃,h₄,hd⟩
    exact ⟨_,⟨x',u,a,w,i,h₁,h₃,rfl⟩,_,⟨y',v,b,z,j,h₂,h₄,rfl⟩,hd⟩
  have h : u-v ∈ V := by
    apply T.attained prim pis lang _ V sub
    intro ε hε
    have pos : 0 < ε/3 := by linarith
    obtain ⟨δ,hδ,close⟩ := T.near_vertex _ pos
    obtain ⟨x',⟨p,hp,hp'⟩,y',⟨q,hq,hq'⟩,t,ht⟩ :=
      regional μ A₀ inv minimal he _ hδ (T.localMatch hx _ pos) (T.localMatch hy _ pos)
    obtain ⟨w,z,i,j,hi,hj,hw⟩ := close _ _ ht
    have back {X : Y} {l : ℝ} {k : A} (ho : T.occ (A₀ t X) l k) :
        T.occ X (l- -t) k := by
      have e := T.moved ho (-t)
      rwa [move,← A₀.map_add,neg_add_cancel,A₀.map_zero_apply] at e
    refine ⟨_,⟨_,_,_,_,i,j,?_,?_,T.moved (back hi) (p-u),T.moved (back hj) (q-v),rfl⟩,?_⟩
    · simpa only [sub_sub_cancel] using T.moved hp (p-u)
    · simpa only [sub_sub_cancel] using T.moved hq (q-v)
    · obtain ⟨hp'l,hp'r⟩ := abs_lt.mp hp'
      obtain ⟨hq'l,hq'r⟩ := abs_lt.mp hq'
      obtain ⟨hwl,hwr⟩ := abs_lt.mp hw
      rw [abs_lt]
      constructor <;> linarith
  obtain ⟨x',y',w,z,i,j,h₁,h₂,h₃,h₄,hd⟩ := h
  have eq : w = z := by linarith
  exact ⟨x',y',w,i,j,h₁,h₂,h₃,eq.symm ▸ h₄⟩

end LiuLiuMath.CRC.RealSubstitution.Charts
