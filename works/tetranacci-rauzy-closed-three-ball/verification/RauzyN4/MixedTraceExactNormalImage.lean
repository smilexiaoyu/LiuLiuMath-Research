import RauzyN4.MixedTraceNormalReconstruction

/-! Exact normal image along an actual mixed trace.

The forward reconstruction is the accepted actual cut reconstruction. The
reverse direction uses literal inclusion for inner cuts, and the actual
exterior quotient map for outer handles. A closed disjoint union argument
retains every untouched component. This is an equality of normal images;
it makes no free-product or source-injectivity assertion.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceExactNormalImage

open MixedCoreGoal MixedTraceCarriedLoops MixedTraceStepImage
open MixedTraceNormalReconstruction ActualAmbientHandleImage HandleReconstructionGoal
open ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

instance carriedNormalNormal (S : Set E) (hSU : S ⊆ U) (b : U) :
    (carriedNormal S hSU b).Normal := by
  unfold carriedNormal
  infer_instance

/-- For a connected carrier, the normal image is the normal closure of the
range of its literal based inclusion along any one actual connector. -/
theorem carriedNormal_eq_normalClosure_range
    (S : Set E) (hS : IsConnected S) (hSU : S ⊆ U)
    [PathConnectedSpace S] (b : U) (x : S)
    (p : Path b (ContinuousMap.inclusion hSU x)) :
    carriedNormal S hSU b = Subgroup.normalClosure
      (Set.range (transportedMap (ContinuousMap.inclusion hSU) x p)) := by
  apply le_antisymm
  · apply Subgroup.normalClosure_le_normal
    apply carriedLoops_le_of_one_anchor S hSU b x p
      (Subgroup.normalClosure
        (Set.range (transportedMap (ContinuousMap.inclusion hSU) x p)))
    intro γ
    exact Subgroup.subset_normalClosure ⟨γ, rfl⟩
  · apply Subgroup.normalClosure_mono
    rintro g ⟨γ, rfl⟩
    exact transported_mem_carried S hS hSU b x p γ

/-- An actual surjective inclusion map pays for the reverse ambient normal
image bound, with arbitrary actual ambient connectors retained. -/
theorem carriedLoops_le_of_surjective_inclusion
    (S T : Set E) (hS : IsConnected S) (hST : S ⊆ T) (hTU : T ⊆ U)
    [PathConnectedSpace T] (b : U) (x : S)
    (hsurj : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion hST) x)) :
    carriedLoops T hTU b ⊆ carriedNormal S (hST.trans hTU) b := by
  let y : T := ContinuousMap.inclusion hST x
  by_cases hp : Nonempty (Path b (ContinuousMap.inclusion hTU y))
  · let p : Path b (ContinuousMap.inclusion hTU y) := Classical.choice hp
    apply carriedLoops_le_of_one_anchor T hTU b y p
      (carriedNormal S (hST.trans hTU) b)
    intro γ
    obtain ⟨δ, rfl⟩ := hsurj γ
    rw [transportedMap_comp]
    apply Subgroup.subset_normalClosure
    exact transported_mem_carried S hS (hST.trans hTU) b x p δ
  · rw [carriedLoops_empty_of_no_anchor T hTU b y hp]
    exact empty_subset _

/-- Inner cuts only remove points. Outer handles preserve the ambient
normal image because their actual inclusion map is a quotient. In the
outer branch, the full untouched remainder is split using closedness and
the actual thickening's avoidance of that remainder. -/
theorem actual_step_normal_reverse {next current : MultiCoreIn U}
    (h : ActualComponentMixedStep next current) (b : U) :
    carriedNormal next.carrier next.inside b ≤
      carriedNormal current.carrier current.inside b := by
  obtain ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon, hcases⟩ := h
  let A := connectedComponentComplex current.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
  letI : Finite B.faces := hBfin.to_subtype
  have hAcurrent : A.space ⊆ current.carrier :=
    ActualCoreComponents.component_subset current.complex a
  have hAU : A.space ⊆ U := hAcurrent.trans current.inside
  have hBcurrent : B.space ⊆ current.carrier := hBspace.subset.trans sdiff_subset
  have hBU : B.space ⊆ U := hBcurrent.trans current.inside
  rcases hcases with hinner | houter
  · obtain ⟨hDA, hDfront, d, hsep, hnsep, hnext⟩ := hinner
    have hmono : next.carrier ⊆ current.carrier := by
      intro x hx
      rcases hnext.subset hx with hx | hx
      · exact hAcurrent (d.cut_in_core hx)
      · exact hBcurrent hx
    exact carriedNormal_mono hmono next.inside current.inside b
  · obtain ⟨hDC, hDU, d, hnext⟩ := houter
    letI : Finite d.complex.faces := d.finite_faces.to_subtype
    let S : Set E := A.space ∪ d.ball
    have hSU : S ⊆ U := d.union_inside.trans sdiff_subset
    letI : LocallyPathConnectedSpace S := by
      change LocallyPathConnectedSpace ↑(A.space ∪ d.ball)
      rw [← d.union_eq]
      exact InteriorHandlePi1.locallyPathConnectedSpace_finite_complex d.complex
    letI : ConnectedSpace S := isConnected_iff_connectedSpace.mp d.connected
    letI : PathConnectedSpace S := PathConnectedSpace.of_locallyPathConnectedSpace
    obtain ⟨xv, hxv⟩ :=
      (isConnected_connectedComponentComplex_space current.complex a).nonempty
    let x : A.space := ⟨xv, hxv⟩
    have hSbound : carriedLoops S hSU b ⊆
        carriedNormal current.carrier current.inside b := by
      intro g hg
      apply carriedNormal_mono hAcurrent hAU current.inside b
      exact carriedLoops_le_of_surjective_inclusion A.space S
        (isConnected_connectedComponentComplex_space current.complex a)
        subset_union_left hSU b x (d.surjective x) hg
    have hSclosed : IsClosed S := by
      change IsClosed (A.space ∪ d.ball)
      rw [← d.union_eq]
      exact (isPolyhedron_space d.complex).isClosed
    have hSB : Disjoint S B.space := by
      apply disjoint_left.mpr
      intro y hyS hyB
      exact (d.union_inside hyS).2 hyB
    have hcover : next.carrier = S ∪ B.space := by
      rw [hnext, d.union_eq]
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨K, hK, hKnext, y, p, γ, hγ⟩
    rcases subset_or_subset_of_isPreconnected_of_isClosed hK.isPreconnected
      hSclosed (isPolyhedron_space B).isClosed hSB
      (hKnext.trans hcover.subset) with hKS | hKB
    · exact hSbound ⟨K, hK, hKS, y, p, γ, hγ⟩
    · exact Subgroup.subset_normalClosure
        (carriedLoops_mono hBcurrent hBU current.inside b
          ⟨K, hK, hKB, y, p, γ, hγ⟩)

/-- Every recorded supplementary loop is the image of a genuine loop in
the old selected component, hence already belongs to the old normal image. -/
theorem actual_step_loop_mem_current {next current : MultiCoreIn U}
    {b : U} {g : FundamentalGroup U b} (h : ActualStepLoop next current b g) :
    g ∈ carriedNormal current.carrier current.inside b := by
  obtain ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon,
    hDA, hDfront, d, hsep, hnsep, hnext, hconn, x, p, ξ, hξ, hγ⟩ := h
  letI : Finite (connectedComponentComplex current.complex a).faces :=
    (connectedComponentComplex_faces_finite current.complex a).to_subtype
  rw [← hγ]
  apply Subgroup.subset_normalClosure
  apply carriedLoops_mono (ActualCoreComponents.component_subset current.complex a)
    (coreInOpen d) current.inside b
  exact transported_mem_carried _
    (isConnected_connectedComponentComplex_space current.complex a)
    (coreInOpen d) b (cutInclusion d x) p ξ

theorem SupplementedTrace.final_normal_le {b : U}
    {A T : MultiCoreIn U} {n : ℕ} {L : List (FundamentalGroup U b)}
    (h : SupplementedTrace b A T n L) :
    carriedNormal T.carrier T.inside b ≤ carriedNormal A.carrier A.inside b := by
  induction h with
  | refl C => exact le_rfl
  | cons hs hlen hsource ht ih =>
    exact ih.trans (actual_step_normal_reverse hs b)

theorem SupplementedTrace.loops_mem_initial {b : U}
    {A T : MultiCoreIn U} {n : ℕ} {L : List (FundamentalGroup U b)}
    (h : SupplementedTrace b A T n L) :
    ∀ g ∈ L, g ∈ carriedNormal A.carrier A.inside b := by
  induction h with
  | refl C => simp
  | cons hs hlen hsource ht ih =>
    intro g hg
    rcases List.mem_append.mp hg with hg | hg
    · exact actual_step_loop_mem_current (hsource g hg)
    · exact actual_step_normal_reverse hs b (ih g hg)

/-- Exact normal reconstruction for every actual mixed trace, with no
ambient-generating premise. The list and each actual nonseparating origin
are produced internally from that same trace. -/
theorem from_actual_trace_exact (b : U) {A T : MultiCoreIn U} {n : ℕ}
    (h : ActualMixedTrace A T n) :
    ∃ L : List (FundamentalGroup U b), SupplementedTrace b A T n L ∧
      L.length ≤ n ∧
      carriedNormal A.carrier A.inside b =
        Subgroup.normalClosure (carriedLoops T.carrier T.inside b ∪ loopSet L) := by
  obtain ⟨L, hL, hforward⟩ := from_actual_trace b h
  refine ⟨L, hL, hL.length_le, le_antisymm hforward ?_⟩
  apply Subgroup.normalClosure_le_normal
  intro g hg
  rcases hg with hg | hg
  · exact SupplementedTrace.final_normal_le hL (Subgroup.subset_normalClosure hg)
  · exact SupplementedTrace.loops_mem_initial hL g hg

/-- The same exact equality with the original source homomorphism visible.
The original core anchor and its actual ambient connector are explicit;
no path from the original anchor into the terminal is assumed. -/
theorem from_actual_trace_source_exact (b : U)
    {A T : MultiCoreIn U} {n : ℕ} (hA : IsConnected A.carrier)
    (x : A.carrier) (p : Path b (ContinuousMap.inclusion A.inside x))
    (h : ActualMixedTrace A T n) :
    ∃ L : List (FundamentalGroup U b), SupplementedTrace b A T n L ∧
      L.length ≤ n ∧
      Subgroup.normalClosure
          (Set.range (transportedMap (ContinuousMap.inclusion A.inside) x p)) =
        Subgroup.normalClosure (carriedLoops T.carrier T.inside b ∪ loopSet L) := by
  letI : LocallyPathConnectedSpace A.carrier :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex A.complex
  letI : ConnectedSpace A.carrier := isConnected_iff_connectedSpace.mp hA
  letI : PathConnectedSpace A.carrier := PathConnectedSpace.of_locallyPathConnectedSpace
  obtain ⟨L, hL, hlen, heq⟩ := from_actual_trace_exact b h
  rw [carriedNormal_eq_normalClosure_range A.carrier hA A.inside b x p] at heq
  exact ⟨L, hL, hlen, heq⟩

end RauzyN4.MixedTraceExactNormalImage
