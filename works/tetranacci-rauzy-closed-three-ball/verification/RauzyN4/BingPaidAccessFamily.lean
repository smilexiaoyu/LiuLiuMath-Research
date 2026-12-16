import RauzyN4.BingDisjointAttachedBatch

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidAccessFamily
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingDisjointAttachedBatch BingPrescribedOpenHit R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Add the true source correction after a physical composite whose two global bills have been measured. -/
theorem charge_motion {a : E} {Ω W : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (hWU : W ⊆ (euclideanInside ∩ univ) \ {a})
    (P : E ≃ₜ E) (hP : IsPLHomeomorphOn P univ univ) (hfix : EqOn P id Wᶜ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hp : ∀ x, dist ((s.chart.trans P) x) (s.chart x) < α/2)
    (hip : ∀ y, dist ((s.chart.trans P).symm y) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω W s t α β), b.physical = P := by
  let L := s.chart.trans P
  have hPU : EqOn P id ((euclideanInside ∩ univ) \ {a})ᶜ :=
    hfix.mono (compl_subset_compl.mpr hWU)
  have hLU : L '' sphere (0:E) 1 ⊆ euclideanInside := by
    rintro _ ⟨x,hx,rfl⟩
    apply stays P (hfix.mono (compl_subset_compl.mpr (hWU.trans (fun _ hz => hz.1.1))))
    exact s.inside (s.pl.isPolyhedron.isClosed.frontier_subset (s.boundary.subset (mem_image_of_mem s.chart hx)))
  have hpre : L.symm '' range e ⊆ L ⁻¹' Ω := by
    rintro _ ⟨x,hx,rfl⟩
    change L (L.symm x) ∈ Ω
    rw [L.apply_symm_apply]
    exact heΩ hx
  obtain ⟨J,c,hc,hJ,hJfix,hclosed,hfj,hij,hgain⟩ :=
    BingCompactPLAdvance.inverse_compact_step L hLU (hΩ.preimage L.continuous) hpre
      (half_pos hα) (half_pos hβ)
  have hJball : EqOn J id (closedBall (0:E) 1) := fun _ hx => hJfix (fun h => h.2 hx)
  let t := transferredStage s P J hP hPU hJball
  refine ⟨t,⟨P,J,hP,hJ,hfix,hJfix,rfl,rfl,hclosed,?_,?_,⟨c,hc,?_⟩⟩,rfl⟩
  · intro x
    have h₀ : dist (L x) (s.chart x) < α/2 := hp x
    have h₁ : dist (t.chart x) (L x) < α/2 := hfj x
    exact (dist_triangle _ (L x) _).trans_lt (by linarith)
  · intro y
    have h₀ : dist (L.symm y) (s.chart.symm y) < β/2 := hip y
    have h₁ : dist (t.chart.symm y) (L.symm y) < β/2 := hij y
    exact (dist_triangle _ (L.symm y) _).trans_lt (by linarith)
  · intro p
    have he : e p ∉ W := fun h => actualComplementPair.left_subset_compl (hWU h).1.1
      (boundaryEmbedding_range.subset (mem_range_self p))
    have hh : P (e p) = e p := hfix he
    have hL : L.symm (e p) = s.chart.symm (e p) := congrArg s.chart.symm (P.symm_apply_eq.mpr hh.symm)
    exact hL ▸ hgain p

/-- Each point pays for a single support domain. The additional correction is
constructed on the real composite and charged once for the whole finite net. -/
theorem paid_batch {ι : Type} [DecidableEq ι] {a : E} {Ω : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω) (I : Finset ι) (W : ι → Set E) (q : ι → E)
    (openW : ∀ i ∈ I, IsOpen (W i)) (connW : ∀ i ∈ I, IsPreconnected (W i))
    (safe : ∀ i ∈ I, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i ∈ I, (W i ∩ s.carrier).Nonempty) (member : ∀ i ∈ I, q i ∈ W i)
    (separate : ∀ i ∈ I, ∀ j ∈ I, W i = W j ∨ Disjoint (W i) (W j))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ i ∈ I, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < α/2)
    (hi : ∀ i ∈ I, ∀ x ∈ W i, ∀ y ∈ W i, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω (⋃ i ∈ I, W i) s t α β),
      Confined I W b.physical ∧ s.carrier ⊆ t.carrier ∧ ∀ i ∈ I, q i ∈ interior t.carrier := by
  obtain ⟨P,hP,conf,inc,hit⟩ := physical_batch s I W q openW connW safe touch member separate
  have fw (x : E) : dist ((s.chart.trans P) x) (s.chart x) < α/2 := by
    change dist (P (s.chart x)) (s.chart x) < α/2
    obtain eq | ⟨i,hi,hold,hnew⟩ := conf (s.chart x)
    · rw [eq,dist_self]
      exact half_pos hα
    · exact hf i hi _ hnew _ hold
  have inv (y : E) : dist ((s.chart.trans P).symm y) (s.chart.symm y) < β/2 := by
    change dist (s.chart.symm (P.symm y)) (s.chart.symm y) < β/2
    obtain eq | ⟨i,hI,hnew,hold⟩ := conf (P.symm y)
    · rw [P.apply_symm_apply] at eq
      rw [← eq,dist_self]
      exact half_pos hβ
    · rw [P.apply_symm_apply] at hold
      exact hi i hI _ hnew _ hold
  obtain ⟨t,b,hb⟩ := charge_motion s hΩ heΩ (iUnion₂_subset safe) P hP (confined_fix conf) hα hβ fw inv
  have hD := b.carrier.trans (congrArg (fun F : E ≃ₜ E => F '' s.carrier) hb)
  exact ⟨t,b,hb.symm ▸ conf,hD.symm ▸ inc,fun i hi => hD.symm ▸ hit i hi⟩

end RauzyN4.BingPaidAccessFamily
