import RauzyN4.BingProgressGeometryBundle

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingProtectedPhysicalAccess
open BingOriginalSphereRetraction BingActualPairedStage BingFiniteAccessClasses
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Finite, previously recorded physical points can be removed from an open
connected working component of the actual three-dimensional ambient space. -/
theorem punctured_connected {V : Set E} (hV : IsOpen V) (hc : IsConnected V) (F : Finset E) :
    IsConnected (V \ (F : Set E)) := by
  classical
  have one {U : Set E} (ho : IsOpen U) (h : IsConnected U) (z : E) :
      IsConnected (U \ {z}) := by
    by_cases hz : z ∈ U
    · let T : TopologicalSpace.Opens E := ⟨U,ho⟩
      let : ConnectedSpace T := Subtype.connectedSpace h
      let p : T := ⟨z,hz⟩
      have dim : 1 < Module.rank ℝ E := by
        rw [← Module.finrank_eq_rank']
        norm_num [E,Module.finrank_fin_fun]
      have path := ChartedSpace.isPathConnected_compl_singleton (E := E) dim p
      have eq : (Subtype.val : T → E) '' ({p}ᶜ : Set T) = U \ {z} := by
        ext w
        constructor
        · rintro ⟨u,hu,rfl⟩
          exact ⟨u.property,fun hw => hu (Subtype.ext (mem_singleton_iff.mp hw))⟩
        · rintro ⟨hw,hn⟩
          exact ⟨⟨w,hw⟩,fun eq => hn (congrArg (fun y : T => (y:E)) (mem_singleton_iff.mp eq)),rfl⟩
      rw [← eq]
      exact (path.image continuous_subtype_val).isConnected
    · convert h using 1
      ext x
      exact ⟨And.left,fun hx => ⟨hx,fun eq => hz ((mem_singleton_iff.mp eq) ▸ hx)⟩⟩
  induction F using Finset.induction_on with
  | empty => simpa using hc
  | @insert z F _ ih =>
    have eq : V \ ((insert z F : Finset E) : Set E) = (V \ (F : Set E)) \ {z} := by
      ext x
      simp only [Finset.coe_insert,Set.mem_sdiff,mem_insert_iff,mem_singleton_iff]
      tauto
    rw [eq]
    exact one (hV.sdiff F.finite_toSet.isClosed) ih z

theorem open_subset_closure_punctured {V : Set E} (hV : IsOpen V) (F : Finset E) :
    V ⊆ closure (V \ (F : Set E)) := by
  have h : Dense ((F : Set E)ᶜ) := by simpa only [sdiff_eq,univ_inter] using (dense_univ : Dense (univ : Set E)).sdiff_finset F
  exact h.open_subset_closure_inter hV

/-- Even if the old contact is itself protected, an open room still meets
the incoming carrier after all finitely many protected points are removed. -/
theorem punctured_touch {a : E} (s : Stage {a} univ) {V : Set E} (hV : IsOpen V)
    (touch : (V ∩ s.carrier).Nonempty) (F : Finset E) :
    ((V \ (F : Set E)) ∩ s.carrier).Nonempty := by
  have regular : closure (interior s.carrier) = s.carrier := by
    rw [← chart_solid s,← s.chart.image_interior,← s.chart.image_closure,interior_closedBall _ one_ne_zero,
      closure_ball _ one_ne_zero]
  obtain ⟨x,hxV,hxD⟩ := touch
  obtain ⟨y,hyV,hyD⟩ := _root_.mem_closure_iff.mp (regular.symm ▸ hxD) V hV hxV
  let W := V ∩ interior s.carrier
  have hy : y ∈ W := ⟨hyV,hyD⟩
  obtain ⟨z,_,hz⟩ := _root_.mem_closure_iff.mp (open_subset_closure_punctured (hV.inter isOpen_interior) F hy) W
    (hV.inter isOpen_interior) hy
  exact ⟨z,⟨hz.1.1,hz.2⟩,interior_subset hz.1.2⟩

end RauzyN4.BingProtectedPhysicalAccess
