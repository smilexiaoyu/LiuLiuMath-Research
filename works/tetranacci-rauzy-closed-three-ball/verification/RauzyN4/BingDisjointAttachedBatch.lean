import RauzyN4.BingAttachedAccessDomain

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingDisjointAttachedBatch
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingAttachedAccessDomain BingPrescribedOpenHit R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

theorem identity_PL : IsPLHomeomorphOn (Homeomorph.refl E) univ univ := by
  refine ⟨bijOn_id univ, (isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) isOpen_univ).congr
    (fun x _ => rfl), (isPiecewiseAffineOn_of_affine (AffineMap.id ℝ E) isOpen_univ).congr (fun x hx => ?_)⟩
  exact (bijOn_id univ).invOn_invFunOn.2 hx

private theorem enclose {a : E} (s : Stage {a} univ) {W : Set E}
    (ho : IsOpen W) (hc : IsPreconnected W) (meet : (W ∩ s.carrier).Nonempty)
    {q : E} (hq : q ∈ W) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id Wᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ q ∈ interior (P '' s.carrier) := by
  by_cases hd : q ∈ s.carrier
  · by_cases hi : q ∈ interior s.carrier
    · refine ⟨Homeomorph.refl _,identity_PL,(fun _ _ => rfl),?_,?_⟩
      · exact fun y hy => ⟨y,hy,rfl⟩
      · have sub : s.carrier ⊆ (Homeomorph.refl E) '' s.carrier := fun y hy => ⟨y,hy,rfl⟩
        exact interior_mono sub hi
    have hf : q ∈ frontier s.carrier := ⟨subset_closure hd,hi⟩
    obtain ⟨H,hPL,hfix,hqI,_,hD,_⟩ := BingLocalSolidPush.inward_at s.pl hf (ho.mem_nhds hq)
    refine ⟨H.symm,hPL.homeomorph_symm,(fun y hy => H.symm_apply_eq.mpr (hfix hy).symm),?_,?_⟩
    · exact fun y hy => ⟨H y,hD (mem_image_of_mem H hy),H.symm_apply_apply y⟩
    · rw [← H.symm.image_interior]
      exact ⟨H q,hqI,H.symm_apply_apply q⟩
  · exact capture_point s ho hc meet ⟨hq,hd⟩

/-- The position before and after each finite composite belongs to one actual
work domain, even when the union of all those domains has large diameter. -/
def Confined {ι : Type} (I : Finset ι) (W : ι → Set E) (P : E ≃ₜ E) : Prop :=
  ∀ y, P y = y ∨ ∃ i ∈ I, y ∈ W i ∧ P y ∈ W i

theorem confined_fix {ι : Type} {I : Finset ι} {W : ι → Set E} {P : E ≃ₜ E}
    (h : Confined I W P) : EqOn P id (⋃ i ∈ I, W i)ᶜ := by
  intro y hy
  obtain hh | ⟨i,hi,hin,_⟩ := h y
  · exact hh
  · exact (hy (mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨hi,hin⟩⟩)).elim

/-- Finite PL capture in equal or disjoint open connected domains. Each
point and its domain are fixed in advance. Each new elementary move acts
on the actual preceding solid, and interior inclusion preserves earlier hits. -/
theorem physical_batch {ι : Type} [DecidableEq ι] {a : E} (s : Stage {a} univ)
    (I : Finset ι) (W : ι → Set E) (q : ι → E)
    (openW : ∀ i ∈ I, IsOpen (W i)) (connW : ∀ i ∈ I, IsPreconnected (W i))
    (safe : ∀ i ∈ I, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i ∈ I, (W i ∩ s.carrier).Nonempty) (member : ∀ i ∈ I, q i ∈ W i)
    (separate : ∀ i ∈ I, ∀ j ∈ I, W i = W j ∨ Disjoint (W i) (W j)) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ Confined I W P ∧
      s.carrier ⊆ P '' s.carrier ∧ ∀ i ∈ I, q i ∈ interior (P '' s.carrier) := by
  classical
  have go (J : Finset ι) (hJI : J ⊆ I) :
      ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ Confined J W P ∧
        s.carrier ⊆ P '' s.carrier ∧ ∀ i ∈ J, q i ∈ interior (P '' s.carrier) := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl E,identity_PL,(fun _ => Or.inl rfl),(fun y h => ⟨y,h,rfl⟩),by simp⟩
    | @insert j J hj ih =>
      have hjI := hJI (Finset.mem_insert_self j J)
      have hsub : J ⊆ I := (Finset.subset_insert j J).trans hJI
      obtain ⟨P,hP,hconf,hinc,hold⟩ := ih hsub
      have hfix : EqOn P id ((euclideanInside ∩ univ) \ {a})ᶜ :=
        (confined_fix hconf).mono (compl_subset_compl.mpr (iUnion₂_subset (fun i hi => safe i (hsub hi))))
      let t := transferredStage s P (Homeomorph.refl E) hP hfix (fun _ _ => rfl)
      have he : t.carrier = P '' s.carrier := rfl
      have ht : (W j ∩ t.carrier).Nonempty := by
        obtain ⟨y,hyw,hyd⟩ := touch j hjI
        exact ⟨y,hyw,he.symm ▸ hinc hyd⟩
      obtain ⟨H,hH,fix,inc,hit⟩ := enclose t (openW j hjI) (connW j hjI) ht (member j hjI)
      have eqD : (P.trans H) '' s.carrier = H '' t.carrier := by
        change (H ∘ P) '' s.carrier = _
        rw [image_comp,he]
      refine ⟨P.trans H,hP.trans hH,?_,eqD.symm ▸ (show s.carrier ⊆ H '' t.carrier from hinc.trans inc),?_⟩
      · intro y
        change H (P y) = y ∨ _
        by_cases hW : P y ∈ W j
        · have hyW : y ∈ W j := by
            obtain hp | ⟨i,hi,hy,hpy⟩ := hconf y
            · exact hp ▸ hW
            · obtain eq | dis := separate i (hsub hi) j hjI
              · exact eq ▸ hy
              · exact (disjoint_left.mp dis hpy hW).elim
          exact Or.inr ⟨j,Finset.mem_insert_self _ _,hyW,stays H fix hW⟩
        · have hx : H (P y) = P y := fix hW
          obtain hp | ⟨i,hi,hy,hpy⟩ := hconf y
          · exact Or.inl (hx.trans hp)
          · exact Or.inr ⟨i,Finset.mem_insert_of_mem hi,hy,hx.symm ▸ hpy⟩
      · intro i hi
        rw [eqD]
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hit
        · exact interior_mono inc (he.symm ▸ hold i hi)
  exact go I (Finset.Subset.refl _)

end RauzyN4.BingDisjointAttachedBatch
