import RauzyN4.BingPrescribedOpenHit
import RauzyN4.BingFiniteExteriorReposition

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFinitePocketHits
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPairedOpenPocket BingPrescribedOpenHit BingFiniteExteriorReposition
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private theorem finite_samples {ι : Type} [Fintype ι] {U : Set E} (ho : IsOpen U)
    (hn : U.Nonempty) :
    ∃ y : ι → E, Function.Injective y ∧ ∀ i, y i ∈ U := by
  obtain ⟨w,hw⟩ := hn
  obtain ⟨r,hr,hwr⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hw)
  let z := (sphereParameter 0).val
  have hz : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp (sphereParameter 0).property
  have hzn : z ≠ 0 := by
    intro h
    rw [h,norm_zero] at hz
    exact zero_ne_one hz
  let tag : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let b : ℝ := ((Fintype.card ι : ℝ)+1)
  have hb : 0 < b := by dsimp [b]; positivity
  let δ (i : ι) := r * ((tag i).val : ℝ) / b
  refine ⟨fun i => w+δ i • z,?_,?_⟩
  · intro i j he
    have h := smul_left_injective ℝ hzn (add_left_cancel he)
    have hh := (mul_right_inj' hr.ne').mp ((div_left_inj' hb.ne').mp h)
    exact tag.injective (Fin.ext (by exact_mod_cast hh))
  · intro i
    have hlt : ((tag i).val : ℝ) < b := by
      dsimp [b]
      have ht : ((tag i).val : ℝ) < Fintype.card ι := by exact_mod_cast (tag i).isLt
      linarith
    have hd : δ i < r := (div_lt_iff₀ hb).mpr (mul_lt_mul_of_pos_left hlt hr)
    have hnδ : 0 ≤ δ i := by dsimp [δ]; positivity
    apply hwr
    apply mem_ball.mpr
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hnδ,hz,mul_one]
    exact hd

/-- Any finite batch of points already assigned to one actual supported
access pocket can be captured by one real block. The finite moves fix all
the old carrier during transport. Both bills are charged once for the whole
work region, and the source correction is made on the actual output. -/
theorem serve_finite_points_in_pocket {a : E} {Ω W V : Set E}
    (s : Stage {a} univ) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (hW : IsOpen W) (hWU : W ⊆ (euclideanInside ∩ univ) \ {a})
    (hV : IsOpen V) (hconn : IsPreconnected V) (hVW : V ⊆ W \ s.carrier)
    {x : E} (hx : x ∈ frontier s.carrier) (hxW : x ∈ W)
    (v : E) (hv : v ≠ 0) (ray : ∀ u ∈ Ioc (0:ℝ) 1, x+u • v ∈ V)
    (Q : Finset E) (hQ : (Q : Set E) ⊆ V) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2)
    (hi : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β),
      s.carrier ⊂ t.carrier ∧ (Q : Set E) ⊆ interior t.carrier := by
  classical
  let u := x+(1:ℝ) • v
  have hu : u ∈ V := ray 1 ⟨one_pos,le_rfl⟩
  obtain ⟨P₀,_,_,hP₀,fix₀,inc,huP,_⟩ := capture_from_ray s hW hV hconn hVW hx hxW hu v hv ray
  let I := ↥(insert u Q : Finset E)
  let D₀ := P₀ '' s.carrier
  obtain ⟨y,inj,hy⟩ := finite_samples (ι := I) (isOpen_interior.inter hV)
    (show (interior D₀ ∩ V).Nonempty from ⟨u,huP,hu⟩)
  have IinV (i : I) : i.val ∈ V := by
    rcases Finset.mem_insert.mp i.property with he | h
    · exact he.symm ▸ hu
    · exact hQ h
  obtain ⟨P₁,hP₁,fix₁,send⟩ := finite_point_transport (Finset.univ : Finset I) hV hconn
    y (fun i : I => i.val) (fun i _ => (hy i).2) (fun i _ => IinV i) inj.injOn
      (fun i _ j _ hj => Subtype.ext hj)
  let P := P₀.trans P₁
  have hP : IsPLHomeomorphOn P univ univ := hP₀.trans hP₁
  have fix : EqOn P id Wᶜ := by
    intro z hz
    change P₁ (P₀ z) = z
    have he : P₀ z = z := fix₀ hz
    rw [he]
    exact fix₁ (fun h => hz (hVW h).1)
  have hold : s.carrier ⊆ P '' s.carrier := by
    intro z hz
    obtain ⟨w,hw,he⟩ := inc hz
    exact ⟨w,hw,(congrArg P₁ he).trans (fix₁ (fun h => (hVW h).2 hz))⟩
  have sent (q : E) (hq : q ∈ insert u Q) : q ∈ interior (P '' s.carrier) := by
    let i : I := ⟨q,hq⟩
    change q ∈ interior ((P₁ ∘ P₀) '' s.carrier)
    rw [image_comp,← P₁.image_interior]
    exact ⟨y i,(hy i).1,send i (Finset.mem_univ i)⟩
  obtain ⟨t,b,hb⟩ := charge_supported_output s hΩ heΩ hWU P hP fix hα hβ hf hi
  have he : t.carrier = P '' s.carrier := by rw [b.carrier,hb]
  have sub : s.carrier ⊆ t.carrier := he.symm ▸ hold
  refine ⟨t,b,(Set.ssubset_iff_of_subset sub).mpr ⟨u,?_,(hVW hu).2⟩,?_⟩
  · exact interior_subset (he.symm ▸ sent u (Finset.mem_insert_self u Q))
  · intro q hq
    exact he.symm ▸ sent q (Finset.mem_insert_of_mem hq)

/-- The list of named target sets is fixed before the block is chosen. It is
enough to meet each target in the actual single accessible pocket, including
when separate tasks choose the same point. -/
theorem serve_finite_open_tasks {a : E} {Ω W V : Set E}
    (s : Stage {a} univ) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (hW : IsOpen W) (hWU : W ⊆ (euclideanInside ∩ univ) \ {a})
    (hV : IsOpen V) (hconn : IsPreconnected V) (hVW : V ⊆ W \ s.carrier)
    {x : E} (hx : x ∈ frontier s.carrier) (hxW : x ∈ W)
    (v : E) (hv : v ≠ 0) (ray : ∀ u ∈ Ioc (0:ℝ) 1, x+u • v ∈ V)
    (B : Finset (Set E)) (hB : ∀ O ∈ B, (O ∩ V).Nonempty)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2)
    (hi : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β),
      s.carrier ⊂ t.carrier ∧ ∀ O ∈ B, (O ∩ interior t.carrier).Nonempty := by
  classical
  have opt (O : ↥(B : Set (Set E))) : ∃ q : E, q ∈ O.val ∩ V := hB O.val O.property
  choose q mem using opt
  let Q := (Finset.univ : Finset ↥(B : Set (Set E))).image q
  have hQ : (Q : Set E) ⊆ V := by
    intro p hp
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
    exact (mem i).2
  obtain ⟨t,b,inc,hit⟩ := serve_finite_points_in_pocket s hΩ heΩ hW hWU hV hconn hVW hx hxW v hv ray Q hQ hα hβ hf hi
  refine ⟨t,b,inc,?_⟩
  intro O hO
  let i : ↥(B : Set (Set E)) := ⟨O,hO⟩
  exact ⟨q i,(mem i).1,hit (Finset.mem_image_of_mem q (Finset.mem_univ i))⟩

end RauzyN4.BingFinitePocketHits

