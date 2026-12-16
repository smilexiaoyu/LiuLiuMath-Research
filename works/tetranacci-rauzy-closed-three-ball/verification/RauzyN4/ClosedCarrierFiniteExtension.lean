import RauzyN4.ClosedCarrierSkeletonExtension

/-! Absolute extension from a finite exact closed cover once all its
members and proper intersections have been proved absolute extensors.
Empty members are handled by empty source pieces; no map into an empty
space from a nonempty source is requested. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ClosedCarrier.Cover
universe u v w
set_option maxHeartbeats 7000000
variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Z : Type w} [MetricSpace Z] {K : Set Z}
variable (C : ClosedCarrier.Cover (V := V) K)

theorem tietze_of_members
    (members : ∀ i,(C.sets i).Nonempty → TietzeExtension.{u,w} (C.sets i))
    (proper : ∀ s : Finset V,2 ≤ s.card → (ClosedCarrier.joint C.sets s).Nonempty →
      TietzeExtension.{u,w} (ClosedCarrier.joint C.sets s)) : TietzeExtension.{u,w} K where
  exists_restrict_eq' A hA f := by
    let R := Classical.choice (C.exists_refinement A hA f)
    let f0 : C(A,Z) := ⟨fun a => (f a).val,continuous_subtype_val.comp f.continuous⟩
    have hf : ClosedCarrier.Compatible R.piece C.sets A f0 := by
      intro a i hi
      exact (R.trace a i).mp hi
    obtain ⟨E,hE⟩ := ClosedCarrier.extend_overlap_skeleton R.piece C.sets R.closed R.positive proper A hA f0 hf
    have pieces : ∀ i,∃ q : C(R.piece i,C.sets i),
        ∀ (x : R.piece i) (hx : x.val∈E.domain),(q x).val=E.map ⟨x.val,hx⟩ := by
      intro i
      by_cases hi : (R.piece i).Nonempty
      · have ht : (C.sets i).Nonempty := by
          obtain ⟨x,hx⟩ := hi
          obtain ⟨y,hy⟩ := R.positive {i} ⟨x,by intro j hj;simpa only [Finset.mem_singleton.mp hj] using hx⟩
          exact ⟨y,hy i (Finset.mem_singleton_self _)⟩
        letI : NormalSpace (R.piece i) :=
          @Topology.IsClosedEmbedding.normalSpace (R.piece i) _ inferInstance inferInstance inferInstance
            (@Subtype.val _ (R.piece i)) (Topology.IsClosedEmbedding.subtypeVal (R.closed i))
        let B : Set (R.piece i) := Subtype.val ⁻¹' E.domain
        let b : C(B,C.sets i) := {
          toFun x := ⟨E.map ⟨x.val.val,x.property⟩,E.compatible ⟨x.val.val,x.property⟩ i x.val.property⟩
          continuous_toFun := (E.map.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
        letI := members i ht
        obtain ⟨q,hq⟩ := b.exists_restrict_eq (E.closed.preimage continuous_subtype_val)
        refine ⟨q,?_⟩
        intro x hx
        exact congrArg (fun g : C(B,C.sets i) => (g ⟨x,hx⟩).val) hq
      · let q : C(R.piece i,C.sets i) := {
          toFun x := (hi ⟨x.val,x.property⟩).elim
          continuous_toFun := by
            apply continuous_iff_continuousAt.mpr
            intro x
            exact (hi ⟨x.val,x.property⟩).elim }
        exact ⟨q,fun x _ => (hi ⟨x.val,x.property⟩).elim⟩
    choose q hq using pieces
    let g : ∀ i,C(R.piece i,Z) := fun i => ⟨fun x => (q i x).val,continuous_subtype_val.comp (q i).continuous⟩
    have agree : ∀ i j x (hi : x∈R.piece i) (hj : x∈R.piece j),g i ⟨x,hi⟩=g j ⟨x,hj⟩ := by
      intro i j x hi hj
      by_cases he : i=j
      · subst j;rfl
      · have hc : 2 ≤ ({i,j} : Finset V).card := by simp [he]
        have hxE : x∈E.domain := hE {i,j} hc (by
          intro k hk
          rcases Finset.mem_insert.mp hk with rfl|hk
          · exact hi
          · simpa only [Finset.mem_singleton.mp hk] using hj)
        exact (hq i ⟨x,hi⟩ hxE).trans (hq j ⟨x,hj⟩ hxE).symm
    let G := ClosedPasting.paste R.piece R.closed R.covers g agree
    have hG : ∀ x,G x∈K := by
      intro x
      have hx : x∈⋃ i,R.piece i := by rw [R.covers];trivial
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      have hg := ClosedPasting.paste_on R.piece R.closed R.covers g agree i ⟨x,hi⟩
      change G x=(q i ⟨x,hi⟩).val at hg
      rw [hg]
      have hu : (q i ⟨x,hi⟩).val∈⋃ j,C.sets j := mem_iUnion.mpr ⟨i,(q i ⟨x,hi⟩).property⟩
      exact (Iff.of_eq (congrArg (fun T : Set Z => (q i ⟨x,hi⟩).val∈T) C.covers)).mpr hu
    refine ⟨⟨fun x => ⟨G x,hG x⟩,G.continuous.subtype_mk _⟩,?_⟩
    apply ContinuousMap.ext
    intro a
    apply Subtype.ext
    have hx : a.val∈⋃ i,R.piece i := by rw [R.covers];trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hg := ClosedPasting.paste_on R.piece R.closed R.covers g agree i ⟨a.val,hi⟩
    exact hg.trans ((hq i ⟨a.val,hi⟩ (E.contains a.property)).trans (E.agrees a))

end RauzyN4.ClosedCarrier.Cover
