import RauzyN4.BingPaidAccessFamily

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteAccessClasses
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingDisjointAttachedBatch R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1600000

/-- Different disjoint families may overlap each other. Process the families
on the actual preceding composites. The total physical charge depends on the
number of families, independently of the number of assigned targets. -/
theorem physical_classes {ι : Type} [Fintype ι] {N : ℕ} {a : E} (s : Stage {a} univ)
    (c : ι → Fin N) (W : ι → Set E) (q : ι → E)
    (op : ∀ i, IsOpen (W i)) (conn : ∀ i, IsPreconnected (W i))
    (safe : ∀ i, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i, (W i ∩ s.carrier).Nonempty) (point : ∀ i, q i ∈ W i)
    (sep : ∀ i j, c i = c j → W i = W j ∨ Disjoint (W i) (W j))
    {τ : ℝ} (hτ : 0 < τ) (size : ∀ i, ∀ x ∈ W i, ∀ y ∈ W i, dist x y ≤ τ) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id (⋃ i, W i)ᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ (∀ i, q i ∈ interior (P '' s.carrier)) ∧
      ∀ y, dist (P y) y ≤ (N:ℝ)*τ := by
  classical
  let U := ⋃ i, W i
  have allowed : U ⊆ (euclideanInside ∩ univ) \ {a} := iUnion_subset safe
  have go (A : Finset (Fin N)) : ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id Uᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ (∀ i, c i ∈ A → q i ∈ interior (P '' s.carrier)) ∧
      ∀ y, dist (P y) y ≤ (A.card:ℝ)*τ := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl E,identity_PL,(fun _ _ => rfl),(fun x hx => ⟨x,hx,rfl⟩),
        (fun _ h => (Finset.notMem_empty _ h).elim),by simp⟩
    | @insert k A hk ih =>
      obtain ⟨P,hP,fixP,incP,served,billP⟩ := ih
      let v := transferredStage s P (Homeomorph.refl E) hP
        (fixP.mono (compl_subset_compl.mpr allowed)) (fun _ _ => rfl)
      have hv : v.carrier = P '' s.carrier := rfl
      let J := (Finset.univ : Finset ι).filter (fun i => c i = k)
      have hJ (i : ι) : i ∈ J ↔ c i = k := by simp [J]
      have touch' (i : ι) (_ : i ∈ J) : (W i ∩ v.carrier).Nonempty := by
        obtain ⟨y,hw,hd⟩ := touch i
        exact ⟨y,hw,hv.symm ▸ incP hd⟩
      obtain ⟨H,hH,cf,inc,hit⟩ := physical_batch v J W q (fun i _ => op i) (fun i _ => conn i)
        (fun i _ => safe i) touch' (fun i _ => point i)
        (fun i hi j hj => sep i j (((hJ i).mp hi).trans ((hJ j).mp hj).symm))
      have fixH : EqOn H id Uᶜ := (confined_fix cf).mono (compl_subset_compl.mpr
        (iUnion₂_subset (fun i _ => subset_iUnion W i)))
      have billH (y : E) : dist (H y) y ≤ τ := by
        obtain eq | ⟨i,_,hy,hh⟩ := cf y
        · rw [eq,dist_self]; exact hτ.le
        · exact size i _ hh _ hy
      have he : (P.trans H) '' s.carrier = H '' v.carrier := by
        change (H ∘ P) '' s.carrier = _
        rw [image_comp,hv]
      refine ⟨P.trans H,hP.trans hH,?_,he.symm ▸ incP.trans inc,?_,?_⟩
      · intro y hy
        change H (P y) = y
        rw [fixP hy,id_eq]
        exact fixH hy
      · intro i hi
        rw [he]
        obtain h | h := Finset.mem_insert.mp hi
        · exact hit i ((hJ i).mpr h)
        · exact interior_mono inc (hv.symm ▸ served i h)
      · intro y
        change dist (H (P y)) y ≤ _
        rw [Finset.card_insert_of_notMem hk,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
        exact (dist_triangle _ (P y) _).trans (by linarith [billP y,billH (P y)])
  obtain ⟨P,hP,fix,inc,hit,bd⟩ := go Finset.univ
  exact ⟨P,hP,fix,inc,fun i => hit i (Finset.mem_univ _),by simpa using bd⟩

end RauzyN4.BingFiniteAccessClasses
