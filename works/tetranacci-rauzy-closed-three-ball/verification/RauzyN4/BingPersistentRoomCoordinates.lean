import RauzyN4.BingPaidOuterSamples

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPersistentRoomCoordinates
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection BingPrescribedOpenHit
open BingDisjointAttachedBatch BingPairedFrontierRooms BingPaidOuterSamples R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem inverse_room {a : E} {s t : Stage {a} univ} {Ω W V : Set E} {α β : ℝ}
    (b : ActualPaidBlock Ω W s t α β) (away : Disjoint V Ω) (inv : b.physical.symm '' V = V) :
    t.chart.symm '' V = s.chart.symm '' V := by
  let L := s.chart.trans b.physical
  have hh : EqOn t.chart.symm (s.chart.symm ∘ b.physical.symm) V := by
    intro y hy
    rw [b.chart]
    change b.source (L.symm y) = L.symm y
    apply b.sourceFix
    intro hm
    have hin : L (L.symm y) ∈ Ω := hm.1
    exact disjoint_left.mp away hy (L.apply_symm_apply y ▸ hin)
  rw [hh.image_eq,image_comp,inv]

theorem confined_preserves {ι : Type} {I : Finset ι} {W : ι → Set E} {P : E ≃ₜ E}
    (cf : Confined I W P) {V : Set E} (cells : ∀ i ∈ I, W i ⊆ V ∨ Disjoint (W i) V) :
    P.symm '' V = V := by
  have iff (y : E) : P y ∈ V ↔ y ∈ V := by
    obtain eq | ⟨i,hi,hy,hp⟩ := cf y
    · rw [eq]
    · obtain sub | dis := cells i hi
      · exact iff_of_true (sub hp) (sub hy)
      · exact iff_of_false (disjoint_left.mp dis hp) (disjoint_left.mp dis hy)
  ext y
  rw [P.image_symm]
  exact iff y

def enlarge_correction_region {a : E} {s t : Stage {a} univ} {Ω₀ Ω W : Set E} {α β : ℝ}
    (b : ActualPaidBlock Ω₀ W s t α β) (sub : Ω₀ ⊆ Ω) : ActualPaidBlock Ω W s t α β :=
  {b with sourceFix := b.sourceFix.mono (compl_subset_compl.mpr (fun _ h => ⟨sub h.1,h.2⟩))}

private theorem shrink {a : E} {s : Stage {a} univ} {C : Finset E} {α β : ℝ}
    (R : Rooms s C α β) (N : ↥(C : Set E) → Set E) (hN : ∀ i, N i ∈ 𝓝 i.val) :
    ∃ S : Rooms s C α β, ∀ i, S.work i ⊆ N i := by
  choose r hr sub using fun i => Metric.mem_nhds_iff.mp (hN i)
  let rad (i : ↥(C : Set E)) := min (r i) (R.rad i)
  have small (i : ↥(C : Set E)) : closedBall i.val (rad i) ⊆ closedBall i.val (R.rad i) :=
    closedBall_subset_closedBall (min_le_right ..)
  let S : Rooms s C α β := ⟨rad,(fun i => lt_min (hr i) (R.positive i)),(fun i => (small i).trans (R.safe i)),
    (fun i y hy => R.source i y (small i hy)),(fun i => (min_le_right ..).trans_lt (R.size i)),
    (fun i j h => (R.separate i j h).mono (small i) (small j)),R.bottom⟩
  exact ⟨S,fun i => (ball_subset_ball (min_le_left ..)).trans (sub i)⟩

/-- A finite second batch is declared before the first move. Protect it from
the first physical change, and protect the complete second work domains
from the first source correction. Their full inverse images are literally
the same sets on the actual first output. The second block acts on that
output, keeps the first hits, and uses its own two prescribed budgets. -/
theorem preassigned_second_batch {a : E} (s : Stage {a} univ) {C : Finset E} {α β γ δ : ℝ}
    (R : Rooms s C γ δ) (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    {𝓑 : Set (Set E)} (hb : IsTopologicalBasis 𝓑) {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (O : ↥(C : Set E) → Set E) (non : ∀ i, (O i).Nonempty)
    (old : ∀ i, closure (O i) ⊆ R.work i \ s.carrier) :
    ∃ (S : Rooms s C α β) (A : ↥(C : Set E) → Set E) (t u : Stage {a} univ)
      (_first : ActualPaidBlock Ω (⋃ i, S.work i) s t α β)
      (_second : ActualPaidBlock Ω (⋃ i, R.work i) t u γ δ),
      s.carrier ⊆ t.carrier ∧ t.carrier ⊆ u.carrier ∧
      ∀ i, A i ∈ 𝓑 ∧ closure (A i) ⊆ S.work i \ s.carrier ∧
        (A i ∩ interior t.carrier).Nonempty ∧ (A i ∩ interior u.carrier).Nonempty ∧
        Disjoint (closure (O i)) t.carrier ∧ (O i ∩ interior u.carrier).Nonempty ∧
        t.chart.symm '' R.work i = s.chart.symm '' R.work i ∧
        diam (R.work i) < γ/2 ∧ diam (t.chart.symm '' R.work i) < δ/2 := by
  classical
  let I := ↥(C : Set E)
  let K := ⋃ i : I, closedBall i.val (R.rad i)
  let Z := ⋃ i : I, closure (O i)
  have hK : IsClosed K := isClosed_iUnion_of_finite (fun _ => isClosed_closedBall)
  have hZ : IsClosed Z := isClosed_iUnion_of_finite (fun _ => isClosed_closure)
  have wK (i : I) : R.work i ⊆ K := ball_subset_closedBall.trans (subset_iUnion_of_subset i Subset.rfl)
  have hKU : K ⊆ euclideanInside := iUnion_subset (fun i => (R.safe i).trans sdiff_subset)
  have he' : range e ⊆ Ω \ K := fun y hy =>
    ⟨heΩ hy,fun hk => actualComplementPair.left_subset_compl (hKU hk) (boundaryEmbedding_range.subset hy)⟩
  have hZD : Disjoint Z s.carrier := disjoint_left.mpr (by
    intro z hz hd
    obtain ⟨i,hi⟩ := mem_iUnion.mp hz
    exact (old i hi).2 hd)
  have nh (i : I) : R.work i \ Z ∈ 𝓝 i.val := (isOpen_ball.sdiff hZ).mem_nhds
    ⟨mem_ball_self (R.positive i),fun hh => disjoint_left.mp hZD hh (s.pl.isPolyhedron.isClosed.frontier_subset (R.bottom i.property))⟩
  obtain ⟨S₀⟩ := prepare s C R.bottom hα hβ
  obtain ⟨S,homes⟩ := shrink S₀ (fun i => R.work i \ Z) nh
  have pick (i : I) := unhit_basis_near s.pl.isPolyhedron.isClosed (W := S.work i) isOpen_ball
    (R.bottom i.property) (mem_ball_self (S.positive _)) hb
  choose A hA nA subA using pick
  have hits (i : I) (_ : i ∈ (Finset.univ : Finset I)) : (A i ∩ S.work i).Nonempty := by
    obtain ⟨y,hy⟩ := nA i
    exact ⟨y,hy,(subA i (subset_closure hy)).1⟩
  obtain ⟨t,b,conf,inc,firsthit⟩ := S.serve_on s Subset.rfl (fun _ => rfl) hα hβ
    (hΩ.sdiff hK) he' Finset.univ id A hits
  have coords (i : I) : t.chart.symm '' R.work i = s.chart.symm '' R.work i := by
    apply inverse_room b (disjoint_left.mpr (fun y hy hm => hm.2 (wK i hy)))
    apply confined_preserves conf
    intro j _
    by_cases h : j = i
    · subst j
      exact Or.inl ((homes i).trans sdiff_subset)
    · exact Or.inr ((R.separate j i h).mono (((homes j).trans sdiff_subset).trans ball_subset_closedBall) ball_subset_closedBall)
  have still (i : I) : Disjoint (closure (O i)) t.carrier := by
    apply disjoint_left.mpr
    intro y hy ht
    have hz : y ∈ Z := mem_iUnion.mpr ⟨i,hy⟩
    have outside : y ∉ ⋃ j ∈ (Finset.univ : Finset I), S.work (id j) := by
      intro hu
      obtain ⟨j,hj⟩ := mem_iUnion.mp hu
      obtain ⟨_,hj⟩ := mem_iUnion.mp hj
      exact (homes j hj).2 hz
    have fix : b.physical y = y := b.physicalFix outside
    obtain ⟨z,hzD,heq⟩ := b.carrier.subset ht
    exact (old i hy).2 ((b.physical.injective (heq.trans fix.symm)) ▸ hzD)
  have hO (i : I) (_ : i ∈ (Finset.univ : Finset I)) : (O i ∩ R.work i).Nonempty := by
    obtain ⟨y,hy⟩ := non i
    exact ⟨y,hy,(old i (subset_closure hy)).1⟩
  obtain ⟨u,b',_,inc',served⟩ := R.serve_on t inc coords hγ hδ hΩ heΩ Finset.univ id O hO
  have bs : ActualPaidBlock Ω (⋃ i, S.work i) s t α β := by
    simpa only [id_eq,Finset.mem_univ,iUnion_true] using enlarge_correction_region b (sdiff_subset : Ω \ K ⊆ Ω)
  have bu : ActualPaidBlock Ω (⋃ i, R.work i) t u γ δ := by
    simpa only [id_eq,Finset.mem_univ,iUnion_true] using b'
  refine ⟨S,A,t,u,bs,bu,inc,inc',?_⟩
  intro i
  obtain ⟨y,hy,hyt⟩ := firsthit i (Finset.mem_univ _)
  have hh := R.diameters i hγ hδ
  exact ⟨hA i,subA i,⟨y,hy,hyt⟩,⟨y,hy,interior_mono inc' hyt⟩,still i,served i (Finset.mem_univ _),
    coords i,hh.1,(coords i).symm ▸ hh.2⟩

end RauzyN4.BingPersistentRoomCoordinates
