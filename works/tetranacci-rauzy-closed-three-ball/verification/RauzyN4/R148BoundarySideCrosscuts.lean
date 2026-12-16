import RauzyN4.R148ComponentAccessArcs
import RauzyN4.R148BoundaryJordanTwoSides
import RauzyN4.R148BoundaryOpenPunctureH0

/-! Genuine one-sided embedded crosscuts between disjoint boundary patches.
The same original complementary component is retained at every interior
parameter; all specified finite obstacles are avoided. Endpoints are chosen
inside the patches, not asserted to be arbitrary preassigned boundary points. -/
noncomputable section
open Set Topology Filter
open DifferentialGeometry.Topology
namespace RauzyN4.R148BoundarySideCrosscuts
open R148ComponentAccessArcs R148PathArcExtraction R148BoundaryOpenPunctureH0
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- A path whose image has only two possible points outside A can be made
injective while forcing EVERY nonendpoint parameter to remain in A. -/
theorem extract_crosscut {X : Type*} [MetricSpace X] {a b : X}
    (A : Set X) (γ : Path a b) (hab : a ≠ b)
    (hγ : range γ ⊆ A ∪ {a,b}) :
    ∃ η : Path a b, IsClosedEmbedding η ∧ range η ⊆ range γ ∧
      ∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ A := by
  obtain ⟨η,hη,hsub⟩ := exists_embedded_path γ hab
  refine ⟨η,hη,hsub,?_⟩
  intro t ht0 ht1
  rcases hγ (hsub (mem_range_self t)) with hA | hends
  · exact hA
  · rcases hends with ha | hb
    · exact False.elim (ht0 (hη.injective (ha.trans η.source.symm)))
    · exact False.elim (ht1 (hη.injective (hb.trans η.target.symm)))

/-- The exact same literal side, closed obstacle and finite deleted set are
retained. No unknown access arcs or connecting paths occur in the inputs. -/
theorem side_crosscut_between_patches (C : Set BoundarySpace) (hC : IsClosed C)
    (p : BoundarySpace) (hp : p ∉ C)
    (hfront : frontier (connectedComponentIn Cᶜ p) = C)
    (G : Finset BoundarySpace) (N M : Set BoundarySpace)
    (hN : IsOpen N) (hM : IsOpen M) (hNM : Disjoint N M)
    (hCN : ((C ∩ N) \ (G : Set BoundarySpace)).Nonempty)
    (hCM : ((C ∩ M) \ (G : Set BoundarySpace)).Nonempty) :
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ (C ∩ N) \ (G : Set BoundarySpace) ∧
      b ∈ (C ∩ M) \ (G : Set BoundarySpace) ∧ a ≠ b ∧
      IsClosedEmbedding η ∧
      range η ⊆ closure (connectedComponentIn Cᶜ p) \ (G : Set BoundarySpace) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 →
        η t ∈ connectedComponentIn Cᶜ p \ (G : Set BoundarySpace)) ∧
      range η ∩ C = {a,b} := by
  letI := boundarySpace_locallyPathConnectedSpace
  let V := connectedComponentIn Cᶜ p
  have hV : IsOpen V := hC.isOpen_compl.connectedComponentIn
  have hVc : _root_.IsConnected V := isConnected_connectedComponentIn_iff.mpr hp
  have hCV : C ⊆ closure V := hfront.symm ▸ frontier_subset_closure
  obtain ⟨x,⟨hxC,hxN⟩,hxG⟩ := hCN
  obtain ⟨z,⟨hzC,hzM⟩,hzG⟩ := hCM
  obtain ⟨a,⟨haC,haNG⟩,y,hyV,α,hα,hαN,hαV,_⟩ :=
    exists_access_in_patch C hC p (N \ (G : Set BoundarySpace))
      (hN.sdiff G.finite_toSet.isClosed) x hxC (hCV hxC) ⟨hxN,hxG⟩
  obtain ⟨b,⟨hbC,hbMG⟩,w,hwV,β,hβ,hβM,hβV,_⟩ :=
    exists_access_in_patch C hC p (M \ (G : Set BoundarySpace))
      (hM.sdiff G.finite_toSet.isClosed) z hzC (hCV hzC) ⟨hzM,hzG⟩
  have hyG : y ∉ (G : Set BoundarySpace) := (hαN ⟨1,α.target⟩).2
  have hwG : w ∉ (G : Set BoundarySpace) := (hβM ⟨1,β.target⟩).2
  obtain ⟨μ,hμ⟩ := openDomain_avoiding_finite_paths V hV hVc G y w ⟨hyV,hyG⟩ ⟨hwV,hwG⟩
  have hab : a ≠ b := fun he => disjoint_left.mp hNM (he ▸ haNG.1) hbMG.1
  let A := V \ (G : Set BoundarySpace)
  let γ : Path a b := α.trans (μ.trans β.symm)
  have hγ : range γ ⊆ A ∪ {a,b} := by
    rw [Path.trans_range,Path.trans_range,Path.symm_range]
    rintro v (hv | hv | hv)
    · obtain ⟨t,rfl⟩ := hv
      by_cases ht : t = 0
      · exact Or.inr (Or.inl (ht ▸ α.source))
      · exact Or.inl ⟨hαV t ht,(hαN (mem_range_self t)).2⟩
    · obtain ⟨t,rfl⟩ := hv
      exact Or.inl (hμ t)
    · obtain ⟨t,rfl⟩ := hv
      by_cases ht : t = 0
      · exact Or.inr (Or.inr (ht ▸ β.source))
      · exact Or.inl ⟨hβV t ht,(hβM (mem_range_self t)).2⟩
  obtain ⟨η,hη,hsub,hint⟩ := extract_crosscut A γ hab hγ
  have hwhole : range η ⊆ closure V \ (G : Set BoundarySpace) := by
    intro v hv
    rcases hγ (hsub hv) with hv | ha | hb
    · exact ⟨subset_closure hv.1,hv.2⟩
    · exact ha ▸ ⟨hCV haC,haNG.2⟩
    · exact hb ▸ ⟨hCV hbC,hbMG.2⟩
  refine ⟨a,b,η,⟨⟨haC,haNG.1⟩,haNG.2⟩,⟨⟨hbC,hbMG.1⟩,hbMG.2⟩,
    hab,hη,hwhole,hint,?_⟩
  ext v
  constructor
  · rintro ⟨⟨t,rfl⟩,hv⟩
    by_cases ht0 : t = 0
    · exact Or.inl (ht0 ▸ η.source)
    by_cases ht1 : t = 1
    · exact Or.inr (ht1 ▸ η.target)
    exact False.elim ((connectedComponentIn_subset _ _ (hint t ht0 ht1).1) hv)
  · rintro (rfl | rfl)
    · exact ⟨⟨0,η.source⟩,haC⟩
    · exact ⟨⟨1,η.target⟩,hbC⟩

/-- Precisely quantified geometric property used in the original endpoint.
This does not assert all individual boundary points are accessible. -/
def HasPatchCrosscuts (C V : Set BoundarySpace) : Prop :=
  ∀ (G : Finset BoundarySpace) (N M : Set BoundarySpace),
    IsOpen N → IsOpen M → Disjoint N M →
    ((C ∩ N) \ (G : Set BoundarySpace)).Nonempty →
    ((C ∩ M) \ (G : Set BoundarySpace)).Nonempty →
    ∃ (a b : BoundarySpace) (η : Path a b),
      a ∈ (C ∩ N) \ (G : Set BoundarySpace) ∧
      b ∈ (C ∩ M) \ (G : Set BoundarySpace) ∧ a ≠ b ∧
      IsClosedEmbedding η ∧ range η ⊆ closure V \ (G : Set BoundarySpace) ∧
      (∀ t : unitInterval, t ≠ 0 → t ≠ 1 → η t ∈ V \ (G : Set BoundarySpace)) ∧
      range η ∩ C = {a,b}

theorem component_hasPatchCrosscuts (C : Set BoundarySpace) (hC : IsClosed C)
    (p : BoundarySpace) (hp : p ∉ C)
    (hfront : frontier (connectedComponentIn Cᶜ p) = C) :
    HasPatchCrosscuts C (connectedComponentIn Cᶜ p) :=
  side_crosscut_between_patches C hC p hp hfront

end RauzyN4.R148BoundarySideCrosscuts
