/- Reproducible assembly of four frozen logical sources.
   Every original post-import body is retained byte-for-byte.
   Only the import header is consolidated and each open anonymous
   noncomputable section receives its closing end. -/
import RauzyN4.BingWeightedLocalCell
import DifferentialGeometry.Topology.PiecewiseLinear.Prism
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection


/- BEGIN ORIGINAL BODY: RauzyN4.BingRenewableFacePush -/

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRenewableFacePush
open BingOriginalSphereRetraction BingStableChartCorrection R148ActualEuclideanBoundarySphere
open BingWeightedLocalCell

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

private theorem descent {x y v : E} {s : ℝ}
    (hs : 0 ≤ s) (hs1 : s ≤ 1) (hnear : ‖(y-x)-v‖ ≤ ‖v‖/4) :
    dist (x+s • v) y + s*(‖v‖/2) ≤ dist x y := by
  have hnorm : ‖v‖ ≤ dist x y + ‖(y-x)-v‖ := by
    have h := norm_sub_le (y-x) ((y-x)-v)
    rw [show (y-x)-((y-x)-v) = v by abel] at h
    rw [dist_comm x y,dist_eq_norm]
    exact h
  have hgap : ‖v‖/2 ≤ dist x y - ‖(y-x)-v‖ := by linarith
  let z := x+s • (y-x)
  have hid : z-y = (1-s) • (x-y) := by dsimp [z]; module
  have htarget : dist z y = (1-s)*dist x y := by
    rw [dist_eq_norm,hid,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hs1),dist_eq_norm]
  have herr : dist (x+s • v) z = s*‖(y-x)-v‖ := by
    dsimp [z]
    rw [dist_add_left,dist_smul₀,Real.norm_of_nonneg hs]
    congr 1
    rw [dist_comm,dist_eq_norm]
  have htri := dist_triangle (x+s • v) z y
  rw [herr,htarget] at htri
  nlinarith only [htri,mul_le_mul_of_nonneg_left hgap hs]

/-- The actual ambient push is a strict partial translation near its marked point. -/
def LocallyTranslates (P : E ≃ₜ E) (x y : E) : Prop :=
  ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ ∀ᶠ z in 𝓝 x, P z = z + τ • (y-x)

/-- One small inverse cell near the marked image suffices for an actual, fixed
positive forward gain. No reference ambient chart or forward modulus is used.
The very same PL change works for every chart satisfying the two local tests. -/
theorem fixed_push_with_plateau (p₀ : S2) {x₀ : E} (hx : x₀ ∈ euclideanInside)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ ρ > 0, ∀ V ∈ 𝓝 x₀,
    ∃ (P : E ≃ₜ E) (R δ b : ℝ), 0 < R ∧ 0 < δ ∧ δ ≤ R ∧ 0 < b ∧
      ball x₀ R ⊆ V ∧ IsPLHomeomorphOn P univ univ ∧ EqOn P id (ball x₀ R)ᶜ ∧ MovesToward P x₀ (e p₀) ∧ LocallyTranslates P x₀ (e p₀) ∧
      ∀ F : E ≃ₜ E, F p₀.val ∈ ball x₀ δ → MapsTo F.symm (ball x₀ R) (ball p₀.val ρ) →
        (∀ x, dist ((F.trans P) x) (F x) < α) ∧
        (∀ y, dist ((F.trans P).symm y) (F.symm y) < β) ∧
        (∀ p : S2, dist ((F.trans P) p.val) (e p) ≤ dist (F p.val) (e p)) ∧
        dist ((F.trans P) p₀.val) (e p₀) + b ≤ dist (F p₀.val) (e p₀) := by
  let v := e p₀-x₀
  let c := ‖v‖
  have hc : 0 < c := by
    apply norm_pos_iff.mpr
    intro hz
    have he : e p₀ = x₀ := sub_eq_zero.mp hz
    exact actualComplementPair.left_subset_compl (he.symm ▸ hx)
      (boundaryEmbedding_range.subset (mem_range_self p₀))
  obtain ⟨r₀,hr₀,near⟩ := Metric.continuousAt_iff.mp e.continuous.continuousAt (c/8) (by positivity)
  let ρ := min r₀ (β/4)
  have hρ : 0 < ρ := lt_min hr₀ (by positivity)
  refine ⟨ρ,hρ,?_⟩
  intro V hV
  obtain ⟨R₀,hR₀,hRV⟩ := Metric.mem_nhds_iff.mp hV
  let R := min R₀ (min (α/4) (c/8))
  have hR : 0 < R := lt_min hR₀ (lt_min (by positivity) (by positivity))
  have hRα : R ≤ α/4 := (min_le_right ..).trans (min_le_left ..)
  have hRc : R ≤ c/8 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨f,k,hpl,hlip,hbound,hone,hoff⟩ := exists_piecewiseAffine_lipschitz_cutoff_at (ball_mem_nhds x₀ hR)
  obtain ⟨t₀,ht₀,hk₀⟩ := exists_pos_mul_lt (a := (1:ℝ)) zero_lt_one ((k:ℝ)*‖v‖)
  let t := min t₀ (1/2)
  have ht : 0 < t := lt_min ht₀ (by norm_num)
  have htHalf : t ≤ 1/2 := min_le_right ..
  have ht1 : t ≤ 1 := htHalf.trans (by norm_num)
  let w := t • v
  let move (x : E) := f x • w
  have hmove : IsPiecewiseAffineOn move univ :=
    hpl.affine_comp (LinearMap.toSpanSingleton ℝ E w).toAffineMap
  have hLip : LipschitzWith (k*‖w‖₊) move := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change dist (f x • w) (f y • w) ≤ ((k:ℝ)*‖w‖)*dist x y
    rw [dist_eq_norm,← sub_smul,norm_smul]
    have hh := hlip.dist_le_mul x y
    rw [dist_eq_norm] at hh
    exact (mul_le_mul_of_nonneg_right hh (norm_nonneg w)).trans_eq (by ring)
  have hsmall : k*‖w‖₊ < 1 := by
    change (k:ℝ)*‖t • v‖ < 1
    rw [norm_smul,Real.norm_of_nonneg ht.le]
    calc (k:ℝ)*(t*‖v‖) = ((k:ℝ)*‖v‖)*t := by ring
      _ ≤ ((k:ℝ)*‖v‖)*t₀ := mul_le_mul_of_nonneg_left (min_le_left ..) (by positivity)
      _ < 1 := hk₀
  have hpa := isPLHomeomorphOn_id_add_of_lipschitz hmove hLip hsmall
  let P := (Homeomorph.Set.univ E).symm.trans (hpa.homeomorph.trans (Homeomorph.Set.univ E))
  have form (x : E) : P x = x+(f x*t) • v := by
    change x+f x • (t • v) = _ 
    rw [smul_smul]
  have hfix : EqOn P id (ball x₀ R)ᶜ := by
    intro x hx
    rw [form,hoff hx,zero_mul,zero_smul,add_zero,id_eq]
  have hi : EqOn P.symm id (ball x₀ R)ᶜ := fun x hx => P.symm_apply_eq.mpr (hfix hx).symm
  obtain ⟨ζ,hζ,hζf⟩ := Metric.mem_nhds_iff.mp hone
  let δ := min ζ R
  have hδ : 0 < δ := lt_min hζ hR
  have hδR : δ ≤ R := min_le_right ..
  have hδζ : δ ≤ ζ := min_le_left ..
  refine ⟨P,R,δ,t*(c/2),hR,hδ,hδR,mul_pos ht (half_pos hc),
    (ball_subset_ball (min_le_left ..)).trans hRV,hpa,hfix,?_,?_,?_⟩
  · have hcenter : f x₀ = 1 := hζf (mem_ball_self hζ)
    refine ⟨fun x => f x*t,fun z => mul_nonneg (hbound z).1 ht.le,?_,form⟩
    simpa only [hcenter,one_mul] using ht
  · refine ⟨t,ht,lt_of_le_of_lt htHalf (by norm_num),?_⟩
    filter_upwards [hone] with z hz
    rw [form,hz,one_mul]
  intro F hF hcell
  have small (p : S2) (hp : F p.val ∈ ball x₀ R) : ‖(e p-F p.val)-v‖ ≤ c/4 := by
    have hp' := hcell hp
    rw [F.symm_apply_apply] at hp'
    have hd : dist p p₀ < r₀ := (mem_ball.mp hp').trans_le (min_le_left ..)
    have he := near hd
    have hy := (mem_ball.mp hp).trans_le hRc
    rw [show (e p-F p.val)-v = (e p-e p₀)+(x₀-F p.val) by dsimp [v]; abel]
    have hnorm := norm_add_le (e p-e p₀) (x₀-F p.val)
    rw [← dist_eq_norm,← dist_eq_norm,dist_comm x₀] at hnorm
    linarith
  refine ⟨?_,?_,?_,?_⟩
  · intro z
    change dist (P (F z)) (F z) < α
    by_cases h : F z ∈ ball x₀ R
    · have h' := mem_ball.mp (stays P hfix h)
      exact (dist_triangle_right (P (F z)) (F z) x₀).trans_lt (by linarith [mem_ball.mp h])
    · rw [hfix h,id_eq,dist_self]
      exact hα
  · intro z
    change dist (F.symm (P.symm z)) (F.symm z) < β
    by_cases hz : z ∈ ball x₀ R
    · have h0 := mem_ball.mp (hcell (stays P.symm hi hz))
      have h1 := mem_ball.mp (hcell hz)
      have hb : ρ ≤ β/4 := min_le_right ..
      exact (dist_triangle_right (F.symm (P.symm z)) (F.symm z) p₀.val).trans_lt (by linarith)
    · rw [hi hz,id_eq,dist_self]
      exact hβ
  · intro p
    change dist (P (F p.val)) (e p) ≤ dist (F p.val) (e p)
    by_cases hp : F p.val ∈ ball x₀ R
    · have hu : 0 ≤ f (F p.val)*t := mul_nonneg (hbound _).1 ht.le
      have hu1 : f (F p.val)*t ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hbound _).2 ht.le).trans (by simpa using ht1)
      have hh := descent (x := F p.val) (y := e p) (v := v) hu hu1 (small p hp)
      rw [form]
      exact (le_add_of_nonneg_right (mul_nonneg hu (half_pos hc).le)).trans hh
    · rw [hfix hp,id_eq]
  · have hO := ball_subset_ball hδR hF
    have hOne := hζf (ball_subset_ball hδζ hF)
    change dist (P (F p₀.val)) (e p₀)+t*(c/2) ≤ dist (F p₀.val) (e p₀)
    rw [form,hOne,one_mul]
    exact descent ht.le ht1 (small p₀ hO)

end RauzyN4.BingRenewableFacePush


end
/- END ORIGINAL BODY: RauzyN4.BingRenewableFacePush -/

/- BEGIN ORIGINAL BODY: RauzyN4.BingRenewableFace -/

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRenewableFace
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection BingWeightedLocalCell
open BingWeightedStageCore BingWeightedGreedyChain BingWeightedBoundaryEnergy
open BingOriginalDenseMarks (sphereParameter)
open BingRenewableFacePush
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- The fixed marked-cell change and the real inverse correction retain both
coordinates of all protected physical data. This gives a competitor in the
original weighted class without any assumption on forward equicontinuity. -/
private theorem local_competitor {a x : E} {Ω Z : Set E} (hΩ : IsOpen Ω)
    (heΩ : range e ⊆ Ω) (hZ : IsClosed Z) (heZ : Disjoint (range e) Z)
    (i : ℕ) (hx : x ∈ euclideanInside \ ({a} ∪ Z)) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ ρ > 0, ∀ V ∈ 𝓝 x, ∃ (P : E ≃ₜ E) (R δ d : ℝ),
      0 < R ∧ 0 < δ ∧ δ ≤ R ∧ 0 < d ∧ ball x R ⊆ V ∧
      IsPLHomeomorphOn P univ univ ∧ EqOn P id (ball x R)ᶜ ∧ MovesToward P x (e (sphereParameter i)) ∧ LocallyTranslates P x (e (sphereParameter i)) ∧
      ∀ s : Stage {a} univ, s.chart (sphereParameter i).val ∈ ball x δ →
        MapsTo s.chart.symm (ball x R) (ball (sphereParameter i).val ρ) →
        ∃ t : Stage {a} univ, WeakAdvance Ω s t α β ∧ Gain s t d ∧
          t.carrier = P '' s.carrier ∧ EqOn t.chart (s.chart.trans P) (closedBall (0:E) 1) ∧
          EqOn t.chart.symm s.chart.symm Z ∧ EqOn t.chart s.chart (s.chart ⁻¹' Z) := by
  let V₀ := euclideanInside \ ({a} ∪ Z)
  let Ω₀ := Ω \ Z
  have hV₀ : IsOpen V₀ := euclideanInside_isOpen.sdiff (isClosed_singleton.union hZ)
  have hΩ₀ : IsOpen Ω₀ := hΩ.sdiff hZ
  have he₀ : range e ⊆ Ω₀ := fun y hy => ⟨heΩ hy, fun hz => disjoint_left.mp heZ hy hz⟩
  obtain ⟨ρ,hρ,push⟩ := BingRenewableFacePush.fixed_push_with_plateau (sphereParameter i) hx.1 (half_pos hα) (half_pos hβ)
  refine ⟨ρ,hρ,?_⟩
  intro V hV
  obtain ⟨P,R,δ,b,hR,hδ,hδR,hb,hsub,hP,hfix,hdir,htrans,action⟩ :=
    push (V ∩ V₀) (inter_mem hV (hV₀.mem_nhds hx))
  refine ⟨P,R,δ,BingWeightedBoundaryEnergy.weight i*b,hR,hδ,hδR,mul_pos (weight_pos i) hb,
    hsub.trans inter_subset_left,hP,hfix,hdir,htrans,?_⟩
  intro s hs ht
  obtain ⟨hfor,hin,hnon,hmark⟩ := action s.chart hs ht
  let L := s.chart.trans P
  have hBall : ball x R ⊆ (euclideanInside ∩ univ) \ {a} := by
    intro y hy
    obtain ⟨hyU,hyC⟩ := (hsub hy).2
    exact ⟨⟨hyU,mem_univ _⟩,fun hz => hyC (Or.inl hz)⟩
  have hPfix := hfix.mono (compl_subset_compl.mpr hBall)
  have hLU : L '' sphere (0:E) 1 ⊆ euclideanInside := by
    rintro _ ⟨y,hy,rfl⟩
    apply stays P (hfix.mono (compl_subset_compl.mpr (hBall.trans (fun _ hz => hz.1.1))))
    exact s.inside (s.pl.isPolyhedron.isClosed.frontier_subset
      (s.boundary.subset (mem_image_of_mem s.chart hy)))
  have hpre : L.symm '' range e ⊆ L ⁻¹' Ω₀ := by
    rintro _ ⟨y,hy,rfl⟩
    change L (L.symm y) ∈ Ω₀
    simpa using he₀ hy
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hfor',hin',hgain⟩ :=
    BingCompactPLAdvance.inverse_compact_step L hLU
      (hΩ₀.preimage L.continuous) hpre (half_pos hα) (half_pos hβ)
  have hJball : EqOn J id (closedBall (0:E) 1) := fun _ hy => hJfix (fun h => h.2 hy)
  let t := transferredStage s P J hP hPfix hJball
  have hJbig : EqOn J id ((L ⁻¹' Ω) \ closedBall (0:E) 1)ᶜ :=
    hJfix.mono (compl_subset_compl.mpr (sdiff_subset_sdiff_left (preimage_mono sdiff_subset)))
  have hf (p : S2) : dist (t.chart p.val) (e p) ≤ dist (s.chart p.val) (e p) := by
    change dist ((J.symm.trans L) p.val) (e p) ≤ _
    rw [hclosed (sphere_subset_closedBall p.property)]
    exact hnon p
  have heq {y : E} (hy : y ∉ ball x R) : L.symm y = s.chart.symm y := by
    change s.chart.symm (P.symm y) = _
    have hp : P y = y := hfix hy
    rw [show P.symm y = y from P.symm_apply_eq.mpr hp.symm]
  have hfixed : EqOn t.chart.symm s.chart.symm Z := by
    intro y hy
    have hNot : y ∉ ball x R := fun hz => (hsub hz).2.2 (Or.inr hy)
    have hj : J (L.symm y) = L.symm y := by
      apply hJfix
      intro hh
      have hyy : L (L.symm y) ∈ Ω₀ := hh.1
      rw [L.apply_symm_apply] at hyy
      exact hyy.2 hy
    change J (L.symm y) = s.chart.symm y
    rw [hj,heq hNot]
  refine ⟨t,?_,?_,rfl,hclosed,hfixed,?_⟩
  · refine ⟨⟨P,J,hP,hJ,hPfix,hJbig,rfl,rfl,hclosed⟩,?_,?_,hf,⟨c,hc,?_⟩⟩
    · intro y
      have h₀ : dist (L y) (s.chart y) < α/2 := hfor y
      have h₁ : dist (t.chart y) (L y) < α/2 := hfor' y
      exact (dist_triangle (t.chart y) (L y) (s.chart y)).trans_lt (by linarith)
    · intro y
      have h₀ : dist (L.symm y) (s.chart.symm y) < β/2 := hin y
      have h₁ : dist (t.chart.symm y) (L.symm y) < β/2 := hin' y
      exact (dist_triangle (t.chart.symm y) (L.symm y) (s.chart.symm y)).trans_lt (by linarith)
    · intro p
      have he : e p ∉ ball x R := fun hp => actualComplementPair.left_subset_compl (hBall hp).1.1
        (boundaryEmbedding_range.subset (mem_range_self p))
      exact heq he ▸ hgain p
  · apply energy_gain_of_mark s.chart t.chart i b hf
    change dist ((J.symm.trans L) (sphereParameter i).val) (e (sphereParameter i)) + b ≤ _
    rw [hclosed (sphere_subset_closedBall (sphereParameter i).property)]
    exact hmark
  · intro y hy
    have he := hfixed hy
    rw [s.chart.symm_apply_apply] at he
    exact (t.chart.symm_apply_eq.mp (by simpa only [id_eq] using he)).symm

/-- The actual geometric datum renewed by every successor. -/
structure FaceStage (a : E) where
  s : Stage {a} univ
  i : ℕ
  l : E →L[ℝ] ℝ
  V : Set E
  openV : IsOpen V
  memV : s.chart (sphereParameter i).val ∈ V
  face : ∀ y ∈ V, y ∈ s.carrier ↔ l y ≤ l (s.chart (sphereParameter i).val)
  outward : l (s.chart (sphereParameter i).val) < l (e (sphereParameter i))

/-- Renew the same marked transverse facet in the actual output while
capturing a neighborhood of the old facet point. The next step can therefore
consume this output with any further positive pair of budgets. -/
theorem successor {a : E} (f : FaceStage a) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) {α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    ∃ (g : FaceStage a) (d η : ℝ), g.i = f.i ∧ g.l = f.l ∧
      0 < d ∧ 0 < η ∧ WeakAdvance Ω f.s g.s α β ∧ Gain f.s g.s d ∧
      f.s.carrier ⊂ g.s.carrier ∧
      closedBall (f.s.chart (sphereParameter f.i).val) η ⊆ interior g.s.carrier := by
  let x := f.s.chart (sphereParameter f.i).val
  let p := e (sphereParameter f.i)
  have hxfr : x ∈ frontier f.s.carrier :=
    f.s.boundary.subset (mem_image_of_mem f.s.chart (sphereParameter f.i).property)
  have hxU : x ∈ euclideanInside := f.s.inside (f.s.pl.isPolyhedron.isClosed.frontier_subset hxfr)
  have hxa : x ∉ ({a} : Set E) := fun h =>
    hxfr.2 ((mem_singleton_iff.mp h).symm ▸ f.s.core (mem_singleton a))
  have hx : x ∈ euclideanInside \ ({a} ∪ (∅ : Set E)) := by
    rw [union_empty]
    exact ⟨hxU,hxa⟩
  obtain ⟨ρ,hρ,room⟩ := local_competitor hΩ heΩ isClosed_empty (disjoint_empty _)
    f.i hx hα hβ
  have hcell : f.s.chart.symm ⁻¹' ball (sphereParameter f.i).val ρ ∈ 𝓝 x := by
    apply (isOpen_ball.preimage f.s.chart.symm.continuous).mem_nhds
    simp only [Set.mem_preimage, x, f.s.chart.symm_apply_apply]
    exact mem_ball_self hρ
  obtain ⟨P,R,δ,d,hR,hδ,_,hd,sub,_,hfix,hdir,htrans,make⟩ :=
    room _ (inter_mem (f.openV.mem_nhds f.memV) hcell)
  have hInvCell : MapsTo f.s.chart.symm (ball x R) (ball (sphereParameter f.i).val ρ) :=
    fun y hy => (sub hy).2
  obtain ⟨t,step,gain,hcar,hclosed,_,_⟩ := make f.s (mem_ball_self hδ) hInvCell
  have hmark : t.chart (sphereParameter f.i).val = P x :=
    hclosed (sphere_subset_closedBall (sphereParameter f.i).property)
  obtain ⟨τ,_,hτ1,hlocal⟩ := htrans
  obtain ⟨ε,hε,htransBall⟩ := Metric.mem_nhds_iff.mp hlocal
  have lform (z : E) (hz : z ∈ ball x ε) :
      f.l (P z) = f.l z + τ*(f.l p-f.l x) := by
    rw [htransBall hz,map_add,map_smul,map_sub,smul_eq_mul]
  have lcenter : f.l (P x) = f.l x + τ*(f.l p-f.l x) := lform x (mem_ball_self hε)
  let V' := P '' (ball x R ∩ ball x ε)
  have hV' : IsOpen V' := P.isOpenMap _ (isOpen_ball.inter isOpen_ball)
  have hxV' : t.chart (sphereParameter f.i).val ∈ V' := by
    rw [hmark]
    exact ⟨x,⟨mem_ball_self hR,mem_ball_self hε⟩,rfl⟩
  have face' : ∀ y ∈ V', y ∈ t.carrier ↔ f.l y ≤ f.l (t.chart (sphereParameter f.i).val) := by
    rintro y ⟨z,hz,rfl⟩
    rw [hcar,P.injective.mem_set_image,hmark,lform z hz.2,lcenter,add_le_add_iff_right]
    exact f.face z (sub hz.1).1
  have out' : f.l (t.chart (sphereParameter f.i).val) < f.l (e (sphereParameter f.i)) := by
    rw [hmark,lcenter]
    have hout : f.l x < f.l p := f.outward
    have hpos := mul_pos (sub_pos.mpr hτ1) (sub_pos.mpr hout)
    nlinarith
  obtain ⟨v,hvn,hvx,form⟩ := hdir
  have hPi : EqOn P.symm id (ball x R)ᶜ := fun y hy => P.symm_apply_eq.mpr (hfix hy).symm
  have dr (y : E) : f.l (P y) = f.l y + v y*(f.l p-f.l x) := by
    rw [form y,map_add,map_smul,map_sub,smul_eq_mul]
  have faceOn (y : E) (hy : y ∈ ball x R) :
      y ∈ f.s.carrier ↔ f.l y ≤ f.l x := f.face y (sub hy).1
  have inc : f.s.carrier ⊆ t.carrier := by
    intro y hy
    rw [hcar]
    refine ⟨P.symm y,?_,P.apply_symm_apply y⟩
    by_cases h : y ∈ ball x R
    · have hy' := stays P.symm hPi h
      have held := (faceOn y h).mp hy
      apply (faceOn _ hy').mpr
      have hh := dr (P.symm y)
      rw [P.apply_symm_apply] at hh
      have hprod : 0 ≤ v (P.symm y)*(f.l p-f.l x) :=
        mul_nonneg (hvn _) (sub_nonneg.mpr f.outward.le)
      linarith
    · rw [hPi h,id_eq]
      exact hy
  have hpos : 0 < v (P.symm x) := by
    by_contra! hz
    have hzero := le_antisymm hz (hvn (P.symm x))
    have he := form (P.symm x)
    rw [P.apply_symm_apply,hzero,zero_smul,add_zero] at he
    apply (not_le_of_gt hvx)
    change v x ≤ 0
    rwa [he]
  have hlt : f.l (P.symm x) < f.l x := by
    have hh := dr (P.symm x)
    rw [P.apply_symm_apply] at hh
    have hprod : 0 < v (P.symm x)*(f.l p-f.l x) :=
      mul_pos hpos (sub_pos.mpr f.outward)
    linarith
  let side := ball x R ∩ {y : E | f.l y < f.l x}
  have hsideOpen : IsOpen side := isOpen_ball.inter (isOpen_lt f.l.continuous continuous_const)
  have hxi : x ∈ P '' side :=
    ⟨P.symm x,⟨stays P.symm hPi (mem_ball_self hR),hlt⟩,P.apply_symm_apply x⟩
  have hsideImage := P.isOpenMap _ hsideOpen
  obtain ⟨η,hη,hball⟩ := Metric.mem_nhds_iff.mp (hsideImage.mem_nhds hxi)
  have hside : side ⊆ f.s.carrier := fun y hy => (faceOn y hy.1).mpr hy.2.le
  have himage : P '' side ⊆ interior t.carrier :=
    interior_maximal (fun _ hy => hcar.symm.subset (image_mono hside hy)) hsideImage
  have capture : closedBall x (η/2) ⊆ interior t.carrier := fun y hy =>
    himage (hball (mem_ball.mpr ((mem_closedBall.mp hy).trans_lt (half_lt_self hη))))
  have strict : f.s.carrier ⊂ t.carrier := Set.ssubset_iff_subset_ne.mpr ⟨inc,fun h =>
    hxfr.2 (h.symm ▸ capture (mem_closedBall_self (half_pos hη).le))⟩
  let g : FaceStage a := ⟨t,f.i,f.l,V',hV',hxV',face',out'⟩
  exact ⟨g,d,η/2,rfl,rfl,hd,half_pos hη,step,gain,strict,capture⟩




private abbrev BoxCoordinates := (ℝ × ℝ) × ℝ

private theorem seed_data {a : E} (ha : a ∈ euclideanInside) :
    ∃ (s : Stage {a} univ) (l : E →L[ℝ] ℝ) (V : Set E),
      IsOpen V ∧ s.chart (sphereParameter 0).val ∈ V ∧
      (∀ y ∈ V, y ∈ s.carrier ↔ l y ≤ l (s.chart (sphereParameter 0).val)) ∧
      (∀ y ∈ V, y ∈ frontier s.carrier → l y = l (s.chart (sphereParameter 0).val)) ∧
      l (s.chart (sphereParameter 0).val) < l (e (sphereParameter 0)) := by
  let b : BoxCoordinates := ((1,0),0)
  let q := e (sphereParameter 0)
  let v := q-a
  have hv : v ≠ 0 := by
    intro h
    have hq : q = a := sub_eq_zero.mp h
    exact actualComplementPair.left_subset_compl ha (hq ▸ boundaryEmbedding_range.subset (mem_range_self (sphereParameter 0)))
  have hb : b ≠ 0 := by
    intro h
    have hh := congrArg (fun z : BoxCoordinates => z.1.1) h
    norm_num [b] at hh
  have hdim : Module.finrank ℝ BoxCoordinates = Module.finrank ℝ E := by
    simp [BoxCoordinates, Module.finrank_prod]
  let L₀ : BoxCoordinates ≃L[ℝ] E := ContinuousLinearEquiv.ofFinrankEq hdim
  let u := L₀ b
  have hu : u ≠ 0 := fun h => hb (L₀.injective (h.trans L₀.map_zero.symm))
  let μ := ‖v‖ / ‖u‖
  have hμ : 0 < μ := div_pos (norm_pos_iff.mpr hv) (norm_pos_iff.mpr hu)
  let T : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (μ • u-v))ᗮ
  have hT : T (μ • u) = v := by
    apply Submodule.reflection_sub
    rw [norm_smul,Real.norm_of_nonneg hμ.le,div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hu)]
  let L : BoxCoordinates ≃L[ℝ] E := L₀.trans T.toContinuousLinearEquiv
  have hL : L (μ • b) = v := by
    change T (L₀ (μ • b)) = v
    rw [map_smul]
    exact hT
  let A : BoxCoordinates ≃ᵃ[ℝ] E :=
    L.toLinearEquiv.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ E a)
  let F : BoxCoordinates ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addLeft a)
  have hFA : (F : BoxCoordinates → E) = A := by
    funext z
    change a + L z = a + L z
    rfl
  have hfzero : F 0 = a := by change a + L 0 = a; simp
  have hpre : F ⁻¹' euclideanInside ∈ 𝓝 (0 : BoxCoordinates) :=
    (euclideanInside_isOpen.preimage F.continuous).mem_nhds (by simpa only [mem_preimage,hfzero] using ha)
  obtain ⟨r₀,hr₀,hball⟩ := Metric.mem_nhds_iff.mp hpre
  let r := min (r₀/2) (μ/2)
  have hr : 0 < r := lt_min (half_pos hr₀) (half_pos hμ)
  let I := Icc (-r) r
  let Q : Set BoxCoordinates := (I ×ˢ I) ×ˢ I
  have hI : IsPLBall 1 I := isPLBall_Icc (by linarith)
  have hQ : IsPLBall 3 Q := isPLBall_three_prod (isPLBall_two_prod hI hI) hI
  let D := F '' Q
  have hD : IsPLBall 3 D := by
    have hAQ : IsPLHomeomorphOn A Q (A '' Q) := by
      apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hQ.isPolyhedron
        ((isPiecewiseAffineOn_of_affine A.toAffineMap isOpen_univ).mono_of_isPolyhedron hQ.isPolyhedron (subset_univ _))
      exact A.injective.injOn.bijOn_image
    simpa only [D,hFA] using hQ.of_isPLHomeomorphOn hAQ
  have hnorm (z : ℝ) (hz : z ∈ I) : ‖z‖ ≤ r := abs_le.mpr hz
  have hDU : D ⊆ euclideanInside := by
    rintro _ ⟨z,hz,rfl⟩
    apply hball
    have hb' : ‖z‖ ≤ r := by
      rw [Prod.norm_def,Prod.norm_def]
      exact max_le (max_le (hnorm _ hz.1.1) (hnorm _ hz.1.2)) (hnorm _ hz.2)
    exact mem_ball_zero_iff.mpr (hb'.trans_lt ((min_le_left ..).trans_lt (half_lt_self hr₀)))
  have hint : interior Q = (Ioo (-r) r ×ˢ Ioo (-r) r) ×ˢ Ioo (-r) r := by
    rw [show Q = (I ×ˢ I) ×ˢ I from rfl,interior_prod_eq,interior_prod_eq]
    simp [I,interior_Icc]
  have hai : a ∈ interior D := by
    change a ∈ interior (F '' Q)
    rw [← F.image_interior]
    refine ⟨0,?_,hfzero⟩
    rw [hint]
    have hz : (0:ℝ) ∈ Ioo (-r) r := ⟨neg_lt_zero.mpr hr,hr⟩
    exact ⟨⟨hz,hz⟩,hz⟩
  let bx : BoxCoordinates := ((r,0),0)
  let x := F bx
  have hbxQ : bx ∈ Q := ⟨⟨⟨by linarith,le_rfl⟩,⟨by linarith,hr.le⟩⟩,⟨by linarith,hr.le⟩⟩
  have hbfr : bx ∈ frontier Q := by
    refine ⟨subset_closure hbxQ,?_⟩
    rw [hint]
    intro h
    exact (lt_irrefl r) h.1.1.2
  have hxfr : x ∈ frontier D := by
    change x ∈ frontier (F '' Q)
    rw [← F.image_frontier]
    exact mem_image_of_mem F hbfr
  obtain ⟨G,hG⟩ := chart_of_PL_ball hD
  obtain ⟨w,hw,hwx⟩ := hG.symm.subset hxfr
  let p₀ := sphereParameter 0
  let S : E ≃ₗᵢ[ℝ] E := Submodule.reflection (ℝ ∙ (p₀.val-w))ᗮ
  have hSw : S p₀.val = w := by
    apply Submodule.reflection_sub
    exact (mem_sphere_zero_iff_norm.mp p₀.property).trans (mem_sphere_zero_iff_norm.mp hw).symm
  have hS : S '' sphere (0:E) 1 = sphere (0:E) 1 := by
    ext y
    rw [mem_sphere_zero_iff_norm]
    constructor
    · rintro ⟨z,hz,rfl⟩
      rw [S.norm_map]
      exact mem_sphere_zero_iff_norm.mp hz
    · intro hy
      exact ⟨S.symm y,mem_sphere_zero_iff_norm.mpr ((S.symm.norm_map y).trans hy),S.apply_symm_apply y⟩
  let G' := S.toHomeomorph.trans G
  have hG' : G' '' sphere (0:E) 1 = frontier D := by
    change (G ∘ S) '' _ = _
    rw [image_comp,hS,hG]
  let s : Stage {a} univ :=
    ⟨D,hD,hDU,singleton_subset_iff.mpr hai,subset_univ _,G',hG'⟩
  have hsx : s.chart p₀.val = x := (congrArg G hSw).trans hwx
  let l : E →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    ((ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ).comp L.symm.toContinuousLinearMap)
  have lF (z : BoxCoordinates) : l (F z) = l a + z.1.1 := by
    change l (a + L z) = _
    rw [map_add]
    change l a + (L.symm (L z)).1.1 = _
    rw [L.symm_apply_apply]
  let W : Set BoxCoordinates :=
    ({z | -r < z.1.1} ∩ {z | z.1.2 ∈ Ioo (-r) r}) ∩ {z | z.2 ∈ Ioo (-r) r}
  let V := F '' W
  have hWo : IsOpen W := ((isOpen_lt continuous_const (continuous_fst.comp continuous_fst)).inter
    (isOpen_Ioo.preimage (continuous_snd.comp continuous_fst))).inter (isOpen_Ioo.preimage continuous_snd)
  have hV : IsOpen V := F.isOpenMap W hWo
  have hbxW : bx ∈ W := ⟨⟨by change -r < r; linarith,⟨by linarith,hr⟩⟩,⟨by linarith,hr⟩⟩
  have hlx : l x = l a + r := lF bx
  have hqA : q = F (μ • b) := by
    change q = a + L (μ • b)
    rw [hL]
    dsimp [v]
    abel
  have hlq : l q = l a + μ := by
    rw [hqA,lF]
    change l a + μ * 1 = l a + μ
    ring
  refine ⟨s,l,V,hV,hsx.symm ▸ mem_image_of_mem F hbxW,?_,?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,rfl⟩ := hy
    rw [hsx,lF,hlx,add_le_add_iff_left]
    change F z ∈ F '' Q ↔ z.1.1 ≤ r
    rw [F.injective.mem_set_image]
    exact ⟨fun h => h.1.1.2,fun h => ⟨⟨⟨hz.1.1.le,h⟩,⟨hz.1.2.1.le,hz.1.2.2.le⟩⟩,⟨hz.2.1.le,hz.2.2.le⟩⟩⟩
  · intro y hy hyfr
    obtain ⟨z,hz,rfl⟩ := hy
    change F z ∈ frontier (F '' Q) at hyfr
    rw [← F.image_frontier,F.injective.mem_set_image] at hyfr
    have hzQ := hQ.isPolyhedron.isClosed.frontier_subset hyfr
    have hnlt : ¬ z.1.1 < r := by
      intro hh
      apply hyfr.2
      rw [hint]
      exact ⟨⟨⟨hz.1.1,hh⟩,hz.1.2⟩,hz.2⟩
    rw [hsx,lF,hlx,le_antisymm hzQ.1.1.2 (le_of_not_gt hnlt)]
  · rw [hsx,hlx,show e p₀ = q from rfl,hlq]
    have hlt : r < μ := (min_le_right (r₀/2) (μ/2)).trans_lt (half_lt_self hμ)
    linarith


/-- Produce the renewable transverse-face datum from the actual original inside. -/
theorem original_face_seed {a : E} (ha : a ∈ euclideanInside) : Nonempty (FaceStage a) := by
  obtain ⟨s,l,V,hVo,hV,face,_,out⟩ := seed_data ha
  exact ⟨⟨s,0,l,V,hVo,hV,face,out⟩⟩

end RauzyN4.BingRenewableFace

end
/- END ORIGINAL BODY: RauzyN4.BingRenewableFace -/

/- BEGIN ORIGINAL BODY: RauzyN4.BingRenewableFaceChain -/

noncomputable section
open Set Metric Topology Filter

namespace RauzyN4.BingRenewableFaceChain
open BingOriginalSphereRetraction BingActualPairedStage BingWeightedStageCore
open BingWeightedGreedyChain BingWeightedBoundaryEnergy BingRenewableFace
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1400000

/-- The renewed actual facet gives one infinite dependent chain for any
prescribed positive forward and inverse budgets. Every old captured core is
retained in the interior of every subsequent actual carrier. -/
theorem exists_chain {a : E} (seed : FaceStage a) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (α β : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) :
    ∃ (f : ℕ → FaceStage a) (d η : ℕ → ℝ), f 0 = seed ∧
      (∀ n, (f n).i = seed.i ∧ (f n).l = seed.l) ∧
      (∀ n, 0 < d n ∧ 0 < η n) ∧ Summable d ∧
      (∀ n, WeakAdvance Ω (f n).s (f (n+1)).s (α n) (β n) ∧
        Gain (f n).s (f (n+1)).s (d n) ∧
        (f n).s.carrier ⊂ (f (n+1)).s.carrier ∧
        closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
          interior (f (n+1)).s.carrier) ∧
      (∀ n m, n < m →
        closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
          interior (f m).s.carrier) := by
  classical
  choose next gain radius mark linear pg pr step progress inc capture using
    fun (n : ℕ) (q : FaceStage a) => successor q hΩ heΩ (hα n) (hβ n)
  let f : ℕ → FaceStage a := Nat.rec seed next
  let d (n : ℕ) := gain n (f n)
  let η (n : ℕ) := radius n (f n)
  have fixed (n : ℕ) : (f n).i = seed.i ∧ (f n).l = seed.l := by
    induction n with
    | zero => exact ⟨rfl,rfl⟩
    | succ n ih => exact ⟨(mark n (f n)).trans ih.1,(linear n (f n)).trans ih.2⟩
  have monotone_carrier : Monotone (fun n => (f n).s.carrier) :=
    monotone_nat_of_le_succ (fun n => (inc n (f n)).subset)
  have bill (n : ℕ) : (∑ j ∈ Finset.range n, d j) + energy (f n).s.chart ≤
      energy (f 0).s.chart := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have h : energy (f (n+1)).s.chart + d n ≤ energy (f n).s.chart := progress n (f n)
      linarith
  have hd : Summable d := summable_of_sum_range_le
    (c := energy (f 0).s.chart) (fun n => (pg n (f n)).le)
    (fun n => by linarith [bill n,energy_nonneg (f n).s.chart])
  refine ⟨f,d,η,rfl,fixed,fun n => ⟨pg n (f n),pr n (f n)⟩,hd,
    fun n => ⟨step n (f n),progress n (f n),inc n (f n),capture n (f n)⟩,?_⟩
  intro n m hnm
  exact (capture n (f n)).trans (interior_mono (monotone_carrier (Nat.succ_le_of_lt hnm)))

private theorem finite_bill (u : ℕ → E) (b : ℕ → ℝ)
    (step : ∀ n, dist (u (n+1)) (u n) ≤ b n) (n : ℕ) :
    dist (u n) (u 0) ≤ ∑ j ∈ Finset.range n, b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact (dist_triangle (u (n+1)) (u n) (u 0)).trans (by linarith [step n])

/-- The limit of a nested actual chain with paid summable double budgets
is an ambient homeomorphism. Its open ball is exactly the increasing union
of the actual interiors, and the final displacement pays the original two
separate budgets. No equicontinuity premise is used. -/
theorem nested_summable_limit {a : E} {Ω : Set E}
    (s : ℕ → Stage {a} univ) (α β : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n)
    (sa : Summable α) (sb : Summable β)
    (step : ∀ n, WeakAdvance Ω (s n) (s (n+1)) (α n) (β n))
    (nested : ∀ n, (s n).carrier ⊆ (s (n+1)).carrier) :
    ∃ H : E ≃ₜ E,
      TendstoUniformly (fun n => (s n).chart) H atTop ∧
      TendstoUniformly (fun n => (s n).chart.symm) H.symm atTop ∧
      (∀ x, dist (H x) ((s 0).chart x) ≤ ∑' n, α n) ∧
      (∀ y, dist (H.symm y) ((s 0).chart.symm y) ≤ ∑' n, β n) ∧
      H '' ball (0:E) 1 = ⋃ n, interior (s n).carrier ∧
      (∀ n, (s n).carrier ⊆ H '' closedBall (0:E) 1) ∧
      H '' closedBall (0:E) 1 ⊆ euclideanTile ∧
      H '' ball (0:E) 1 ⊆ euclideanInside := by
  let u (n : ℕ) := α n + β n
  have hu : Summable u := sa.add sb
  have df (n : ℕ) (x : E) : dist ((s n).chart x) ((s (n+1)).chart x) ≤ u n := by
    rw [dist_comm]
    exact ((step n).2.1 x).le.trans (le_add_of_nonneg_right (hβ n).le)
  have di (n : ℕ) (x : E) : dist ((s n).chart.symm x) ((s (n+1)).chart.symm x) ≤ u n := by
    rw [dist_comm]
    exact ((step n).2.2.1 x).le.trans (le_add_of_nonneg_left (hα n).le)
  obtain ⟨H,hF,hI,_⟩ := BingAmbientLimit.exists_homeomorph_of_summable_control
    (fun n => (s n).chart) u hu df di
  have forward (x : E) : dist (H x) ((s 0).chart x) ≤ ∑' n, α n := by
    apply le_of_tendsto_of_tendsto ((hF.tendsto_at x).dist tendsto_const_nhds)
      sa.hasSum.tendsto_sum_nat
    exact Eventually.of_forall (finite_bill (fun n => (s n).chart x) α
      (fun n => ((step n).2.1 x).le))
  have inverse (y : E) : dist (H.symm y) ((s 0).chart.symm y) ≤ ∑' n, β n := by
    apply le_of_tendsto_of_tendsto ((hI.tendsto_at y).dist tendsto_const_nhds)
      sb.hasSum.tendsto_sum_nat
    exact Eventually.of_forall (finite_bill (fun n => (s n).chart.symm y) β
      (fun n => ((step n).2.2.1 y).le))
  have mono : Monotone (fun n => (s n).carrier) := monotone_nat_of_le_succ nested
  have each (n : ℕ) : (s n).carrier ⊆ H '' closedBall (0:E) 1 := by
    intro y hy
    have hpre : H.symm y ∈ closedBall (0:E) 1 := by
      apply isClosed_closedBall.mem_of_tendsto (hI.tendsto_at y)
      apply eventually_atTop.mpr
      refine ⟨n,fun m hm => ?_⟩
      have hmem : y ∈ (s m).carrier := mono hm hy
      rw [← BingGreedyChartChain.chart_solid (s m),(s m).chart.image_eq_preimage_symm] at hmem
      exact hmem
    exact ⟨H.symm y,hpre,H.apply_symm_apply y⟩
  have inside (n : ℕ) : interior (s n).carrier ⊆ H '' ball (0:E) 1 := by
    have h := interior_mono (each n)
    rw [← H.image_interior,interior_closedBall (0:E) one_ne_zero] at h
    exact h
  have image_open : H '' ball (0:E) 1 = ⋃ n, interior (s n).carrier := by
    apply Subset.antisymm
    · rintro y ⟨z,hz,rfl⟩
      have hpre : H.symm (H z) ∈ ball (0:E) 1 := by rwa [H.symm_apply_apply]
      have near : ∀ᶠ n in atTop, (s n).chart.symm (H z) ∈ ball (0:E) 1 :=
        (hI.tendsto_at (H z)).eventually (isOpen_ball.mem_nhds hpre)
      obtain ⟨n,hn⟩ := near.exists
      apply mem_iUnion.mpr
      refine ⟨n,?_⟩
      rw [← BingGreedyChartChain.chart_solid (s n),← (s n).chart.image_interior,
        interior_closedBall (0:E) one_ne_zero]
      exact ⟨(s n).chart.symm (H z),hn,(s n).chart.apply_symm_apply _⟩
    · exact iUnion_subset inside
  have tile : H '' closedBall (0:E) 1 ⊆ euclideanTile := by
    rintro _ ⟨x,hx,rfl⟩
    apply euclideanTile_isCompact.isClosed.mem_of_tendsto (hF.tendsto_at x)
    apply Eventually.of_forall
    intro n
    have hxB : (s n).chart x ∈ (s n).carrier :=
      (BingGreedyChartChain.chart_solid (s n)).subset (mem_image_of_mem _ hx)
    exact interior_subset (euclideanInside_eq_interior ▸ (s n).inside hxB)
  refine ⟨H,hF,hI,forward,inverse,image_open,each,tile,?_⟩
  rw [image_open]
  exact iUnion_subset (fun n => interior_subset.trans (s n).inside)

/-- The original n4 instance has an actual infinite nested, positively gaining
capture chain and a double-budget ambient limit. Captures are manufactured
at the predecessor's renewed facet; no arbitrary prescribed-core exhaustion,
half-best comparison, or original-boundary equality is asserted. -/
theorem original_infinite_captures {a : E} (ha : a ∈ euclideanInside) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (α β : ℕ → ℝ)
    (hα : ∀ n, 0 < α n) (hβ : ∀ n, 0 < β n) (sa : Summable α) (sb : Summable β) :
    ∃ (f : ℕ → FaceStage a) (d η : ℕ → ℝ) (H : E ≃ₜ E),
      (∀ n, (f n).i = (f 0).i ∧ (f n).l = (f 0).l) ∧
      (∀ n, 0 < d n ∧ 0 < η n) ∧ Summable d ∧
      (∀ n, WeakAdvance Ω (f n).s (f (n+1)).s (α n) (β n) ∧
        Gain (f n).s (f (n+1)).s (d n) ∧
        (f n).s.carrier ⊂ (f (n+1)).s.carrier ∧
        closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
          interior (f (n+1)).s.carrier) ∧
      (∀ n m, n < m → closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
        interior (f m).s.carrier) ∧
      TendstoUniformly (fun n => (f n).s.chart) H atTop ∧
      TendstoUniformly (fun n => (f n).s.chart.symm) H.symm atTop ∧
      (∀ x, dist (H x) ((f 0).s.chart x) ≤ ∑' n, α n) ∧
      (∀ y, dist (H.symm y) ((f 0).s.chart.symm y) ≤ ∑' n, β n) ∧
      H '' ball (0:E) 1 = ⋃ n, interior (f n).s.carrier ∧
      (∀ n, closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆ H '' ball (0:E) 1) ∧
      H '' closedBall (0:E) 1 ⊆ euclideanTile ∧
      H '' ball (0:E) 1 ⊆ euclideanInside := by
  obtain ⟨seed⟩ := original_face_seed ha
  obtain ⟨f,d,η,hzero,hfixed,hpos,hd,step,held⟩ := exists_chain seed hΩ heΩ α β hα hβ
  obtain ⟨H,hF,hI,bf,bi,hopen,each,hclosed,hinside⟩ := nested_summable_limit
    (fun n => (f n).s) α β hα hβ sa sb (fun n => (step n).1) (fun n => (step n).2.2.1.subset)
  refine ⟨f,d,η,H,?_,hpos,hd,step,held,hF,hI,bf,bi,hopen,?_,hclosed,hinside⟩
  · intro n
    simpa only [hzero] using hfixed n
  · intro n
    have h := interior_mono (each (n+1))
    rw [← H.image_interior,interior_closedBall (0:E) one_ne_zero] at h
    exact (step n).2.2.2.trans h

end RauzyN4.BingRenewableFaceChain

end
/- END ORIGINAL BODY: RauzyN4.BingRenewableFaceChain -/

/- BEGIN ORIGINAL BODY: RauzyN4.BingRenewableCaptureSeparation -/

noncomputable section
open Set Metric Topology Filter

namespace RauzyN4.BingRenewableCaptureSeparation
open BingOriginalSphereRetraction BingActualPairedStage BingWeightedStageCore
open BingWeightedGreedyChain BingRenewableFace BingRenewableFaceChain
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

/-- A doubly uniform ambient limit with an interior marked point rules out
the old full fixed-budget half-best comparison, for every positive pair of
fixed budgets. This does not merely say that the comparison is unproved. -/
theorem interior_limit_not_half_best {a : E} {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (s : ℕ → Stage {a} univ) (d : ℕ → ℝ) (hd : Summable d)
    (H : E ≃ₜ E)
    (hF : TendstoUniformly (fun n => (s n).chart) H atTop)
    (hI : TendstoUniformly (fun n => (s n).chart.symm) H.symm atTop)
    (i : ℕ) (hi : H (sphereParameter i).val ∈ euclideanInside \ {a})
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    ¬ (∀ n (t : Stage {a} univ) r,
      WeakAdvance Ω (s n) t A B → Gain (s n) t r → r/2 ≤ d n) := by
  intro best
  have no := no_interior_mark hΩ heΩ hA hB s d hd best
    id tendsto_id H hF hI i
  exact no hi

/-- For an actual original seed choose a positive clearance before selecting
the budget sequences. Every sufficiently small total forward budget admits
an infinite, genuinely improving nested capture chain whose ambient limit
still has an interior marked point. Thus renewable captures, paid double
limits and full fixed-budget half-best selection cannot simply be combined. -/
theorem original_small_capture_chain {a : E} (ha : a ∈ euclideanInside)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) :
    ∃ (seed : FaceStage a) (δ : ℝ), 0 < δ ∧
      ∀ α β : ℕ → ℝ, (∀ n, 0 < α n) → (∀ n, 0 < β n) →
      Summable α → Summable β → (∑' n, α n) < δ →
      ∃ (f : ℕ → FaceStage a) (d η : ℕ → ℝ) (H : E ≃ₜ E),
        f 0 = seed ∧ (∀ n, 0 < d n ∧ 0 < η n) ∧ Summable d ∧
        (∀ n, WeakAdvance Ω (f n).s (f (n+1)).s (α n) (β n) ∧
          Gain (f n).s (f (n+1)).s (d n) ∧
          (f n).s.carrier ⊂ (f (n+1)).s.carrier ∧
          closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
            interior (f (n+1)).s.carrier) ∧
        TendstoUniformly (fun n => (f n).s.chart) H atTop ∧
        TendstoUniformly (fun n => (f n).s.chart.symm) H.symm atTop ∧
        (∀ x, dist (H x) (seed.s.chart x) ≤ ∑' n, α n) ∧
        (∀ y, dist (H.symm y) (seed.s.chart.symm y) ≤ ∑' n, β n) ∧
        H '' ball (0:E) 1 = ⋃ n, interior (f n).s.carrier ∧
        (∀ n, closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
          H '' ball (0:E) 1) ∧
        H (sphereParameter seed.i).val ∈ euclideanInside \ {a} ∧
        H '' sphere (0:E) 1 ≠ range e ∧
        (∀ A B : ℝ, 0 < A → 0 < B →
          ¬ (∀ n (t : Stage {a} univ) r,
            WeakAdvance Ω (f n).s t A B → Gain (f n).s t r → r/2 ≤ d n)) := by
  obtain ⟨seed⟩ := original_face_seed ha
  let x := seed.s.chart (sphereParameter seed.i).val
  have hxfr : x ∈ frontier seed.s.carrier :=
    seed.s.boundary.subset (mem_image_of_mem seed.s.chart (sphereParameter seed.i).property)
  have hxU : x ∈ euclideanInside :=
    seed.s.inside (seed.s.pl.isPolyhedron.isClosed.frontier_subset hxfr)
  have hxa : x ∉ ({a} : Set E) := fun h =>
    hxfr.2 ((mem_singleton_iff.mp h).symm ▸ seed.s.core (mem_singleton a))
  obtain ⟨δ,hδ,room⟩ := Metric.mem_nhds_iff.mp
    ((euclideanInside_isOpen.sdiff isClosed_singleton).mem_nhds ⟨hxU,hxa⟩)
  refine ⟨seed,δ,hδ,?_⟩
  intro α β hα hβ sa sb small
  obtain ⟨f,d,η,hzero,_,hpos,hd,step,_⟩ :=
    BingRenewableFaceChain.exists_chain seed hΩ heΩ α β hα hβ
  obtain ⟨H,hF,hI,bf,bi,hopen,each,_,_⟩ := nested_summable_limit
    (fun n => (f n).s) α β hα hβ sa sb (fun n => (step n).1)
    (fun n => (step n).2.2.1.subset)
  have fbound (z : E) : dist (H z) (seed.s.chart z) ≤ ∑' n, α n := by
    simpa only [hzero] using bf z
  have ibound (z : E) : dist (H.symm z) (seed.s.chart.symm z) ≤ ∑' n, β n := by
    simpa only [hzero] using bi z
  have internal : H (sphereParameter seed.i).val ∈ euclideanInside \ {a} :=
    room (mem_ball.mpr ((fbound _).trans_lt small))
  have different : H '' sphere (0:E) 1 ≠ range e := by
    intro eq
    have hy : H (sphereParameter seed.i).val ∈ range e :=
      eq ▸ mem_image_of_mem H (sphereParameter seed.i).property
    exact actualComplementPair.left_subset_compl internal.1 (boundaryEmbedding_range.subset hy)
  refine ⟨f,d,η,H,hzero,hpos,hd,step,hF,hI,fbound,ibound,hopen,?_,internal,different,?_⟩
  · intro n
    have h := interior_mono (each (n+1))
    rw [← H.image_interior,interior_closedBall (0:E) one_ne_zero] at h
    exact (step n).2.2.2.trans h
  · intro A B hA hB
    exact interior_limit_not_half_best hΩ heΩ (fun n => (f n).s) d hd H hF hI
      seed.i internal hA hB

/-- An actual original instance of the separation, with explicit positive
geometric budgets. The growth domain is a proper subset of the original
interior despite infinitely many paid, strictly nested captures and a
genuine ambient homeomorphism limit. -/
theorem original_paid_nonexhausting_chain {a : E} (ha : a ∈ euclideanInside)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) :
    ∃ (ε : ℝ) (f : ℕ → FaceStage a) (d η : ℕ → ℝ) (H : E ≃ₜ E),
      0 < ε ∧ (∀ n, 0 < d n ∧ 0 < η n) ∧ Summable d ∧
      (∀ n, WeakAdvance Ω (f n).s (f (n+1)).s
          (ε * BingWeightedBoundaryEnergy.weight n) (ε * BingWeightedBoundaryEnergy.weight n) ∧
        Gain (f n).s (f (n+1)).s (d n) ∧
        (f n).s.carrier ⊂ (f (n+1)).s.carrier) ∧
      TendstoUniformly (fun n => (f n).s.chart) H atTop ∧
      TendstoUniformly (fun n => (f n).s.chart.symm) H.symm atTop ∧
      (∀ x, dist (H x) ((f 0).s.chart x) ≤ ε) ∧
      (∀ y, dist (H.symm y) ((f 0).s.chart.symm y) ≤ ε) ∧
      H '' ball (0:E) 1 = ⋃ n, interior (f n).s.carrier ∧
      (∀ n, closedBall ((f n).s.chart (sphereParameter (f n).i).val) (η n) ⊆
        H '' ball (0:E) 1) ∧
      H '' ball (0:E) 1 ⊂ euclideanInside ∧
      H '' sphere (0:E) 1 ≠ range e ∧
      (∀ A B : ℝ, 0 < A → 0 < B →
        ¬ (∀ n (t : Stage {a} univ) r,
          WeakAdvance Ω (f n).s t A B → Gain (f n).s t r → r/2 ≤ d n)) := by
  obtain ⟨seed,δ,hδ,make⟩ := original_small_capture_chain ha hΩ heΩ
  let ε := δ/2
  let b (n : ℕ) := ε * BingWeightedBoundaryEnergy.weight n
  have hε : 0 < ε := half_pos hδ
  have hb (n : ℕ) : 0 < b n :=
    mul_pos hε (BingWeightedBoundaryEnergy.weight_pos n)
  have sb : Summable b := BingWeightedBoundaryEnergy.summable_weight.mul_left ε
  have total : (∑' n, b n) = ε := by
    simp only [b,tsum_mul_left,BingWeightedBoundaryEnergy.tsum_weight,mul_one]
  have small : (∑' n, b n) < δ := by
    rw [total]
    exact half_lt_self hδ
  obtain ⟨f,d,η,H,hzero,hpos,hd,step,hF,hI,bf,bi,hopen,capture,internal,different,nobest⟩ :=
    make b b hb hb sb sb small
  have sub : H '' ball (0:E) 1 ⊆ euclideanInside := by
    rw [hopen]
    exact iUnion_subset (fun n => interior_subset.trans (f n).s.inside)
  have proper : H '' ball (0:E) 1 ⊂ euclideanInside := by
    apply Set.ssubset_iff_subset_ne.mpr
    refine ⟨sub,?_⟩
    intro eq
    have hp : H (sphereParameter seed.i).val ∈ H '' ball (0:E) 1 := eq.symm ▸ internal.1
    rw [H.injective.mem_set_image] at hp
    have hn := mem_ball_zero_iff.mp hp
    rw [mem_sphere_zero_iff_norm.mp (sphereParameter seed.i).property] at hn
    exact (lt_irrefl (1:ℝ)) hn
  refine ⟨ε,f,d,η,H,hε,hpos,hd,fun n => ⟨(step n).1,(step n).2.1,(step n).2.2.1⟩,
    hF,hI,?_,?_,hopen,capture,proper,different,nobest⟩
  · intro x
    simpa only [hzero,total] using bf x
  · intro y
    simpa only [hzero,total] using bi y

end RauzyN4.BingRenewableCaptureSeparation

end
/- END ORIGINAL BODY: RauzyN4.BingRenewableCaptureSeparation -/
