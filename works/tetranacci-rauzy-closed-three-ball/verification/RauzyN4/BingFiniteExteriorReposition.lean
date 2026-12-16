import RauzyN4.BingCoupledCaptureBudget
import DifferentialGeometry.Topology.PuncturedConnected

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteExteriorReposition
open BingOriginalSphereRetraction BingActualPairedStage BingCoupledCaptureBudget
open BingGreedyChartChain (chart_solid)
open BingStableChartCorrection R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

private theorem remove_one {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U) (p : E) :
    IsPreconnected (U \ {p}) := by
  by_cases hp : p ∈ U
  · let z : U := ⟨p,hp⟩
    let : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hc
    obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hp)
    let O : Set U := (Subtype.val : U → E) ⁻¹' ball p r
    have hn : O ∈ 𝓝 z := continuous_subtype_val.continuousAt.preimage_mem_nhds (ball_mem_nhds p hr)
    have hdim : 1 < Module.rank ℝ E := Module.one_lt_rank_of_one_lt_finrank (by simp)
    let S := ball p r \ {p}
    let lift : S → U := fun t => ⟨t.val,sub t.property.1⟩
    have hl : Continuous lift := continuous_subtype_val.subtype_mk _
    have hS : IsConnected S := (Metric.isPathConnected_ball_sdiff_singleton hdim p hr).isConnected
    let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
    have hrange : range lift = O \ {z} := by
      ext t
      constructor
      · rintro ⟨y,rfl⟩
        exact ⟨y.property.1,fun hy => y.property.2 (congrArg Subtype.val (mem_singleton_iff.mp hy))⟩
      · intro ht
        exact ⟨⟨t.val,ht.1,fun he => ht.2 (Subtype.ext (mem_singleton_iff.mp he))⟩,Subtype.ext rfl⟩
    have hC : IsConnected (O \ {z}) := hrange ▸ isConnected_range hl
    have hP := isPreconnected_compl_singleton_of_punctured_neighborhood z hn hC
    have he : (Subtype.val : U → E) '' ({z}ᶜ : Set U) = U \ {p} := by
      ext t
      constructor
      · rintro ⟨w,hw,rfl⟩
        exact ⟨w.property,fun h => hw (Subtype.ext (mem_singleton_iff.mp h))⟩
      · intro h
        exact ⟨⟨t,h.1⟩,fun he => h.2 (congrArg Subtype.val (mem_singleton_iff.mp he)),rfl⟩
    exact he ▸ hP.image _ continuous_subtype_val.continuousOn
  · have he : U \ {p} = U := by
      ext t
      exact ⟨And.left,fun ht => ⟨ht,fun he => hp ((mem_singleton_iff.mp he) ▸ ht)⟩⟩
    rwa [he]

/-- Finite exact pins do not disconnect an open region in this ambient
dimension. Here the same open region is used for all operations. -/
theorem finite_punctures_preconnected {U : Set E} (hU : IsOpen U) (hc : IsPreconnected U)
    (K : Finset E) : IsPreconnected (U \ (K : Set E)) := by
  classical
  induction K using Finset.induction_on with
  | empty => simpa using hc
  | insert p K _ ih =>
    have hopen : IsOpen (U \ (K : Set E)) := hU.sdiff K.finite_toSet.isClosed
    have he : U \ ((insert p K : Finset E) : Set E) = (U \ (K : Set E)) \ {p} := by
      ext x
      simp only [Finset.coe_insert,Set.mem_sdiff,Set.mem_insert_iff,mem_singleton_iff]
      tauto
    rw [he]
    exact remove_one hopen ih p

/-- Move finitely many specified points to specified distinct positions.
Each local move starts at the actual previous image and fixes all already
placed positions. The whole PL map fixes the complement of one open region. -/
theorem finite_point_transport {ι : Type} (I : Finset ι) {U : Set E}
    (hU : IsOpen U) (hc : IsPreconnected U) (u v : ι → E)
    (hu : ∀ i ∈ I, u i ∈ U) (hv : ∀ i ∈ I, v i ∈ U)
    (hui : InjOn u (I : Set ι)) (hvi : InjOn v (I : Set ι)) :
    ∃ J : E ≃ₜ E, IsPLHomeomorphOn J univ univ ∧ EqOn J id Uᶜ ∧ ∀ i ∈ I, J (u i) = v i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    refine ⟨Homeomorph.refl E,?_,fun _ _ => rfl,by simp⟩
    exact ⟨bijOn_id univ,isPiecewiseAffineOn_id isOpen_univ,
      (isPiecewiseAffineOn_id isOpen_univ).congr (fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx)⟩
  | insert i I notI ih =>
    have hs : (I : Set ι) ⊆ ((insert i I : Finset ι) : Set ι) := by
      intro j hj
      exact Finset.mem_insert_of_mem hj
    obtain ⟨F,hF,hfixF,old⟩ := ih (fun j hj => hu j (hs hj)) (fun j hj => hv j (hs hj))
      (hui.mono hs) (hvi.mono hs)
    let K := I.image v
    have hopen : IsOpen (U \ (K : Set E)) := hU.sdiff K.finite_toSet.isClosed
    have hcon := finite_punctures_preconnected hU hc K
    have ip : i ∈ insert i I := Finset.mem_insert_self i I
    have hstart : F (u i) ∈ U \ (K : Set E) := by
      refine ⟨stays F hfixF (hu i ip),?_⟩
      intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      have eq := F.injective ((old j hj).trans he)
      have eji := hui (hs hj) ip eq
      exact notI (eji ▸ hj)
    have hend : v i ∈ U \ (K : Set E) := by
      refine ⟨hv i ip,?_⟩
      intro h
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp h
      exact notI ((hvi (hs hj) ip he) ▸ hj)
    obtain ⟨G,hG,hfixG,hi⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl hopen hcon hstart hend
    refine ⟨F.trans G,hF.trans hG,?_,?_⟩
    · intro y hy
      change G (F y) = y
      have hh : F y = y := hfixF hy
      rw [hh]
      exact hfixG (fun hz => hy hz.1)
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hi
      · change G (F (u j)) = v j
        rw [old j hj]
        exact hfixG (fun h => h.2 (Finset.mem_image_of_mem v hj))

private theorem standard_exterior_preconnected : IsPreconnected ((closedBall (0:E) 1)ᶜ) := by
  have he : ((closedBall (0:E) 1)ᶜ) = {z : E | ‖z‖ ∈ Ioi (1:ℝ)} := by
    ext z
    simp only [mem_compl_iff,mem_closedBall_zero_iff,mem_ofPred_eq,mem_Ioi,not_le]
  rw [he]
  exact radial_band_preconnected isPreconnected_Ioi (fun _ h => one_pos.trans h)

/-- Select a new chart of the very same seed before making any paid moves.
A finite preassigned set of exterior tasks can share the same source
coordinate in both of its tests, provided it is physically close to the
actual frontier. The two strict bounds persist on an open neighborhood of
each task with its one fixed coordinate. -/
theorem calibrate_finite_tasks {a : E} (s : Stage {a} univ) (Q : Finset E)
    (hQ : ∀ q ∈ Q, q ∉ s.carrier) {α β : ℝ} (hβ : 0 < β)
    (near : ∀ q ∈ Q, ∃ p : S2, dist q (s.chart p.val) < α) :
    ∃ (t : Stage {a} univ) (J : E ≃ₜ E), IsPLHomeomorphOn J univ univ ∧
      EqOn J id (closedBall (0:E) 1) ∧ t.chart = J.symm.trans s.chart ∧ t.carrier = s.carrier ∧
      EqOn t.chart s.chart (closedBall (0:E) 1) ∧
      ∀ q ∈ Q, ∃ p : S2, ∃ O : Set E, IsOpen O ∧ q ∈ O ∧ O ⊆ s.carrierᶜ ∧
        ∀ y ∈ O, dist y (t.chart p.val) < α ∧ dist (t.chart.symm y) p.val < β := by
  classical
  have hx (q : ↥(Q : Set E)) : ∃ p : S2, dist q.val (s.chart p.val) < α := near q.val q.property
  choose p hp using hx
  let ι := ↥(Q : Set E)
  let c : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let δ (i : ι) := (β/2) * ((c i).val + 1 : ℝ) / ((Fintype.card ι : ℝ)+1)
  have hden : (0:ℝ) < (Fintype.card ι : ℝ)+1 := by positivity
  have hδ (i : ι) : 0 < δ i ∧ δ i < β := by
    have hm : ((c i).val : ℝ) + 1 ≤ (Fintype.card ι : ℝ)+1 := by
      exact_mod_cast Nat.succ_le_succ (c i).isLt.le
    refine ⟨by dsimp [δ]; positivity,?_⟩
    have hc' : δ i ≤ β/2 := by
      apply (div_le_iff₀ hden).mpr
      exact mul_le_mul_of_nonneg_left hm (half_pos hβ).le
    exact hc'.trans_lt (half_lt_self hβ)
  let u (q : ι) := s.chart.symm q.val
  let v (q : ι) := (1+δ q) • (p q).val
  have hvnorm (q : ι) : ‖v q‖ = 1+δ q := by
    rw [show v q = (1+δ q) • (p q).val from rfl,norm_smul,
      Real.norm_of_nonneg (by linarith [(hδ q).1]),mem_sphere_zero_iff_norm.mp (p q).property,mul_one]
  have vinj : Function.Injective v := by
    intro i j h
    have he := congrArg norm h
    rw [hvnorm,hvnorm] at he
    have hEq : δ i = δ j := by linarith
    dsimp [δ] at hEq
    have hEq' := (div_left_inj' hden.ne').mp hEq
    have h := (mul_right_inj' (half_pos hβ).ne').mp hEq'
    have hh : ((c i).val : ℝ) = (c j).val := by linarith
    exact c.injective (Fin.ext (by exact_mod_cast hh))
  let S := (closedBall (0:E) 1)ᶜ
  have hu (i : ι) : u i ∈ S := fun h =>
    (hQ i.val i.property) ((chart_solid s).subset ⟨s.chart.symm i.val,h,s.chart.apply_symm_apply _⟩)
  have hv (i : ι) : v i ∈ S := by
    change ¬ v i ∈ closedBall (0:E) 1
    rw [mem_closedBall_zero_iff,hvnorm]
    linarith [(hδ i).1]
  obtain ⟨J,hJ,hfix,hmap⟩ := finite_point_transport (Finset.univ : Finset ι)
    isClosed_closedBall.isOpen_compl standard_exterior_preconnected u v (fun i _ => hu i) (fun i _ => hv i)
    (fun i _ j _ h => Subtype.ext (s.chart.symm.injective h)) vinj.injOn
  have hB : EqOn J id (closedBall (0:E) 1) := fun z hz => hfix (fun he => he hz)
  let F := J.symm.trans s.chart
  have hFG : EqOn F s.chart (closedBall (0:E) 1) := by
    intro z hz
    change s.chart (J.symm z) = s.chart z
    have he : J z = z := hB hz
    rw [show J.symm z = z from J.symm_apply_eq.mpr he.symm]
  have hF : F '' sphere (0:E) 1 = frontier s.carrier :=
    ((hFG.mono sphere_subset_closedBall).image_eq).trans s.boundary
  let t : Stage {a} univ := ⟨s.carrier,s.pl,s.inside,s.core,s.precision,F,hF⟩
  refine ⟨t,J,hJ,hB,rfl,rfl,hFG,?_⟩
  intro q hq
  let i : ι := ⟨q,hq⟩
  let z := (p i).val
  have hz : z ∈ closedBall (0:E) 1 := sphere_subset_closedBall (p i).property
  have he : F.symm q = v i := hmap i (Finset.mem_univ i)
  have hd : dist (v i) z = δ i := by
    rw [dist_eq_norm,show v i-z = δ i • z by dsimp [v,z]; module,norm_smul,
      Real.norm_of_nonneg (hδ i).1.le,mem_sphere_zero_iff_norm.mp (p i).property,mul_one]
  let O := s.carrierᶜ ∩ (ball (F z) α ∩ F.symm ⁻¹' ball z β)
  have ho : IsOpen O := s.pl.isPolyhedron.isClosed.isOpen_compl.inter
    (isOpen_ball.inter (isOpen_ball.preimage F.symm.continuous))
  have hqO : q ∈ O := by
    refine ⟨hQ q hq,?_,?_⟩
    · rw [mem_ball,hFG hz]
      exact hp i
    · change dist (F.symm q) z < β
      rw [he,hd]
      exact (hδ i).2
  exact ⟨p i,O,ho,hqO,inter_subset_left,fun y hy => hy.2⟩

end RauzyN4.BingFiniteExteriorReposition

