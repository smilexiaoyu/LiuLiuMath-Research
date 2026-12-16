import RauzyN4.BingProtectedPhysicalAccess

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInteriorCoreAccess
open BingOriginalSphereRetraction BingActualPairedStage BingFiniteAccessClasses
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Removing a closed core lying in the interior of D cannot detach an
exterior target from D inside a connected open room that meets D. The
component is taken after the whole prescribed core has been removed. -/
theorem component_touches_after_removing_core {W D K : Set E}
    (wo : IsOpen W) (wc : IsPreconnected W) (touch : (W ∩ D).Nonempty)
    (kc : IsClosed K) (kd : K ⊆ interior D) {y : E} (wy : y ∈ W) (dy : y ∉ D) :
    (connectedComponentIn (W \ K) y ∩ D).Nonempty := by
  let C := connectedComponentIn (W \ K) y
  have op : IsOpen (W \ K) := wo.sdiff kc
  have co : IsOpen C := op.connectedComponentIn
  have hy : y ∈ C := mem_connectedComponentIn ⟨wy,fun h => dy (interior_subset (kd h))⟩
  by_contra h
  have away : closure C ⊆ (interior D)ᶜ :=
    closure_minimal (fun z hz hd => h ⟨z,hz,interior_subset hd⟩) isOpen_interior.isClosed_compl
  have closed : closure C ∩ W ⊆ C := by
    intro z hz
    let V := connectedComponentIn (W \ K) z
    have zv : z ∈ V := mem_connectedComponentIn ⟨hz.2,fun hk => away hz.1 (kd hk)⟩
    obtain ⟨b,bv,bc⟩ := _root_.mem_closure_iff.mp hz.1 V op.connectedComponentIn zv
    have eq : V = C := (connectedComponentIn_eq bv).trans (connectedComponentIn_eq bc).symm
    exact eq ▸ zv
  have all := wc.subset_of_closure_inter_subset co ⟨y,wy,hy⟩ closed
  obtain ⟨z,zw,zd⟩ := touch
  exact h ⟨z,all zw,zd⟩

/-- The same number of physical colors pays for a batch after a closed
interior core is removed. Already captured targets cost nothing; exterior
targets use the actual component of their room minus the core. -/
theorem physical_classes_fixing_core {ι : Type} [Fintype ι] {N : ℕ} {a : E}
    (s : Stage {a} univ) (K : Set E) (kc : IsClosed K) (kd : K ⊆ interior s.carrier)
    (c : ι → Fin N) (W : ι → Set E) (y : ι → E)
    (op : ∀ i, IsOpen (W i)) (conn : ∀ i, IsPreconnected (W i))
    (safe : ∀ i, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i, (W i ∩ s.carrier).Nonempty) (point : ∀ i, y i ∈ W i)
    (sep : ∀ i j, c i = c j → W i = W j ∨ Disjoint (W i) (W j))
    {τ : ℝ} (hτ : 0 < τ) (size : ∀ i, ∀ x ∈ W i, ∀ z ∈ W i, dist x z ≤ τ) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id (⋃ i, W i)ᶜ ∧
      EqOn P id K ∧ s.carrier ⊆ P '' s.carrier ∧ (∀ i, y i ∈ P '' s.carrier) ∧
      ∀ z, dist (P z) z ≤ (N:ℝ)*τ := by
  classical
  let I := {i : ι // y i ∉ s.carrier}
  let V (i : I) := connectedComponentIn (W i.val \ K) (y i.val)
  have sub (i : I) : V i ⊆ W i.val \ K := connectedComponentIn_subset _ _
  have dis (i j : I) (cc : c i.val = c j.val) : V i = V j ∨ Disjoint (V i) (V j) := by
    obtain eq | h := sep _ _ cc
    · by_cases he : V i = V j
      · exact Or.inl he
      · apply Or.inr (disjoint_left.mpr ?_)
        intro z zi zj
        apply he
        calc
          V i = connectedComponentIn (W i.val \ K) z := connectedComponentIn_eq zi
          _ = connectedComponentIn (W j.val \ K) z := eq ▸ rfl
          _ = V j := (connectedComponentIn_eq zj).symm
    · exact Or.inr (h.mono ((sub i).trans sdiff_subset) ((sub j).trans sdiff_subset))
  obtain ⟨P,hP,fix,inc,hit,bill⟩ := physical_classes s (fun i : I => c i.val) V (fun i => y i.val)
    (fun i => ((op i.val).sdiff kc).connectedComponentIn) (fun _ => isPreconnected_connectedComponentIn)
    (fun i => (sub i).trans (sdiff_subset.trans (safe i.val)))
    (fun i => component_touches_after_removing_core (op i.val) (conn i.val) (touch i.val)
      kc kd (point i.val) i.property)
    (fun i => mem_connectedComponentIn ⟨point i.val,fun h => i.property (interior_subset (kd h))⟩)
    dis hτ (fun i x hx z hz => size i.val x (sub i hx).1 z (sub i hz).1)
  have narrow : (⋃ i, V i) ⊆ ⋃ j, W j :=
    iUnion_subset (fun i => (sub i).trans (sdiff_subset.trans (subset_iUnion W i.val)))
  refine ⟨P,hP,fix.mono (compl_subset_compl.mpr narrow),?_,inc,?_,bill⟩
  · intro z hz
    apply fix
    intro hm
    obtain ⟨i,hi⟩ := mem_iUnion.mp hm
    exact (sub i hi).2 hz
  · intro i
    by_cases h : y i ∈ s.carrier
    · exact inc h
    · exact interior_subset (hit (⟨i,h⟩ : I))

end RauzyN4.BingInteriorCoreAccess
