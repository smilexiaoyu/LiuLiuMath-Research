import RauzyN4.ExteriorHandlePi1
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Piecewise

/-!
# Actual retractions after an interior one-handle cut

A finite cut complex has clopen, path-connected components.  Collapse its other
components to a point of the chosen component.  The two actual end disks of the
restoring prism have contractible domains, so their resulting maps are homotopic.
This homotopy fills the whole restoring prism and agrees with the cut map on
both end disks.  Closed-cover pasting gives a genuine retraction from the
original carrier.  Its fundamental-group left inverse preserves the literal
inclusion and every original basepoint in the selected cut component.

No free-product decomposition, surjectivity onto an ambient group, or retraction
is supplied as an input.  Scratch candidate; only the checkpoint owner compiles.
-/

noncomputable section

open Set Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.InteriorHandlePi1

set_option autoImplicit false
set_option Elab.async false

open ExteriorHandlePi1

-- The compatible checked replay retains the definition but not its original
-- abbreviation metadata.  Expose the actual subtype topology locally.
local instance closedCellTopology (n : ℕ) : TopologicalSpace (ClosedCell n) := by
  unfold ClosedCell
  infer_instance

section FiniteComplex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The closed-star neighborhood argument gives path-connected neighborhoods,
not merely connected neighborhoods, in every finite actual PL carrier. -/
theorem locallyPathConnectedSpace_finite_complex
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    LocallyPathConnectedSpace K.space := by
  refine ⟨fun p => ?_⟩
  rw [Filter.hasBasis_self]
  intro U hU
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype K.space p U).mp hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV
  let T := closedStar K p ∩ Metric.ball (p : E) ε
  have hpball : (p : E) ∈ Metric.ball (p : E) ε := Metric.mem_ball_self hε
  have hpstar : (p : E) ∈ closedStar K p :=
    mem_of_mem_nhdsWithin p.property (closedStar_mem_nhdsWithin K p)
  have hTconn : IsPathConnected T :=
    ((starConvex_closedStar K).inter
      ((convex_ball (p : E) ε).starConvex hpball)).isPathConnected ⟨hpstar, hpball⟩
  have hTsub : T ⊆ K.space := inter_subset_left.trans (closedStar_subset_space K p)
  have hTnhds : T ∈ 𝓝[K.space] (p : E) :=
    Filter.inter_mem (closedStar_mem_nhdsWithin K p)
      (mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (p : E) hε))
  refine ⟨((↑) : K.space → E) ⁻¹' T,
    preimage_coe_mem_nhds_subtype.mpr hTnhds, hTconn.preimage_coe hTsub, ?_⟩
  intro q hq
  exact hVU (hball hq.2)

/-- Every component of a finite actual complex is path connected. -/
theorem pathConnectedSpace_component
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) :
    PathConnectedSpace (connectedComponentComplex K c).space := by
  letI : Finite (connectedComponentComplex K c).faces :=
    (connectedComponentComplex_faces_finite K c).to_subtype
  letI : LocallyPathConnectedSpace (connectedComponentComplex K c).space :=
    locallyPathConnectedSpace_finite_complex _
  letI : ConnectedSpace (connectedComponentComplex K c).space :=
    isConnected_iff_connectedSpace.mp (isConnected_connectedComponentComplex_space K c)
  exact PathConnectedSpace.of_locallyPathConnectedSpace

/-- Clopenness is proved in the original cut carrier, not assumed of its
components and not confused with openness in the ambient Euclidean space. -/
theorem isClopen_component_in_carrier
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (c : ConnectedComponents K.space) :
    IsClopen {x : K.space | (x : E) ∈ (connectedComponentComplex K c).space} := by
  letI : LocallyConnectedSpace K.space := locallyConnectedSpace_space K
  obtain ⟨p, rfl⟩ := ConnectedComponents.surjective_coe c
  have heq : {x : K.space |
      (x : E) ∈ (connectedComponentComplex K (ConnectedComponents.mk p)).space} =
      connectedComponent p := by
    ext x
    rw [mem_setOf_eq, connectedComponentComplex_space,
      connectedComponents_preimage_singleton]
    constructor
    · rintro ⟨y, hy, hyx⟩
      have hxy : y = x := Subtype.ext hyx
      exact hxy ▸ hy
    · intro hx
      exact ⟨x, hx, rfl⟩
  rw [heq]
  exact isClopen_connectedComponent

end FiniteComplex

section GenericTopology

variable {Y : Type*} [TopologicalSpace Y]

/-- A clopen subset retracts from its containing space once a point of that
subset is chosen.  The map is the identity on the subset and constant elsewhere. -/
theorem exists_retraction_of_clopen_subcarrier
    {C V : Set Y} (hVC : V ⊆ C)
    (hV : IsClopen {x : C | (x : Y) ∈ V}) (b : V) :
    ∃ q : C(C, V), Function.LeftInverse q (Set.inclusion hVC) := by
  classical
  let q₀ : C → Y := fun x => if (x : Y) ∈ V then (x : Y) else (b : Y)
  have hq₀ : Continuous q₀ := by
    apply Continuous.if _ continuous_subtype_val continuous_const
    intro x hx
    have hempty := isClopen_iff_frontier_eq_empty.mp hV
    rw [hempty] at hx
    exact False.elim hx
  have hqV (x : C) : q₀ x ∈ V := by
    dsimp [q₀]
    split_ifs with hx
    · exact hx
    · exact b.property
  let q : C(C, V) := ⟨fun x => ⟨q₀ x, hqV x⟩, hq₀.subtype_mk _⟩
  refine ⟨q, ?_⟩
  intro x
  apply Subtype.ext
  change (if (x : Y) ∈ V then (x : Y) else (b : Y)) = (x : Y)
  exact if_pos x.property

/-- Disk maps into one path-connected component are homotopic, with the given
maps themselves retained at both endpoints. -/
theorem homotopic_maps_of_contractible_source
    {D Z : Type*} [TopologicalSpace D] [TopologicalSpace Z]
    [ContractibleSpace D] [PathConnectedSpace Z] (u v : C(D, Z)) :
    u.Homotopic v := by
  have hu : u.Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic D).comp_right u
  have hv : v.Nullhomotopic := by
    simpa only [ContinuousMap.comp_id] using (id_nullhomotopic D).comp_right v
  obtain ⟨a, ha⟩ := hu
  obtain ⟨b, hb⟩ := hv
  exact ha.trans ((ContinuousMap.homotopic_const_iff.mpr
    (PathConnectedSpace.joined a b)).trans hb.symm)

/-- Reattach a real prism along its two end disks.  Every clopen path-connected
subcarrier of the cut is a retract of the literal restored union. -/
theorem exists_retraction_of_actual_two_cap_union
    {C B V : Set Y} (e : HandlePrism ≃ₜ B)
    (hC : IsClosed C) (hB : IsClosed B)
    (hends : ∀ p : HandlePrism, (e p : Y) ∈ C ↔ p.1 = 0 ∨ p.1 = 1)
    (hVC : V ⊆ C) (hV : IsClopen {x : C | (x : Y) ∈ V})
    [PathConnectedSpace V] :
    ∃ ρ : C(↥(C ∪ B), V),
      Function.LeftInverse ρ
        (Set.inclusion (hVC.trans (subset_union_left : C ⊆ C ∪ B))) := by
  classical
  let b : V := Classical.choice inferInstance
  obtain ⟨q, hq⟩ := exists_retraction_of_clopen_subcarrier hVC hV b
  let u₀ : C(CoreBall, C) :=
    ⟨fun d => ⟨(e (0, d) : Y), (hends (0, d)).mpr (Or.inl rfl)⟩,
      (continuous_subtype_val.comp
        (e.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  let u₁ : C(CoreBall, C) :=
    ⟨fun d => ⟨(e (1, d) : Y), (hends (1, d)).mpr (Or.inr rfl)⟩,
      (continuous_subtype_val.comp
        (e.continuous.comp (continuous_const.prodMk continuous_id))).subtype_mk _⟩
  letI : ContractibleSpace CoreBall :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace
      ⟨0, by simp⟩
  obtain ⟨H⟩ := homotopic_maps_of_contractible_source (q.comp u₀) (q.comp u₁)
  let G : C(B, V) := H.toContinuousMap.comp ⟨e.symm, e.symm.continuous⟩
  have hG (x : B) (hx : (x : Y) ∈ C) : G x = q ⟨x, hx⟩ := by
    have hxe : (e (e.symm x) : Y) ∈ C := by
      simpa only [e.apply_symm_apply] using hx
    rcases (hends (e.symm x)).mp hxe with hzero | hone
    · have hp : e.symm x = (0, (e.symm x).2) := Prod.ext hzero rfl
      calc
        G x = H (0, (e.symm x).2) := congrArg H hp
        _ = (q.comp u₀) ((e.symm x).2) := H.apply_zero _
        _ = q ⟨x, hx⟩ := by
          apply congrArg q
          apply Subtype.ext
          change (e (0, (e.symm x).2) : Y) = (x : Y)
          exact congrArg Subtype.val
            ((congrArg e hp.symm).trans (e.apply_symm_apply x))
    · have hp : e.symm x = (1, (e.symm x).2) := Prod.ext hone rfl
      calc
        G x = H (1, (e.symm x).2) := congrArg H hp
        _ = (q.comp u₁) ((e.symm x).2) := H.apply_one _
        _ = q ⟨x, hx⟩ := by
          apply congrArg q
          apply Subtype.ext
          change (e (1, (e.symm x).2) : Y) = (x : Y)
          exact congrArg Subtype.val
            ((congrArg e hp.symm).trans (e.apply_symm_apply x))
  let S : Bool → Set ↥(C ∪ B)
    | false => {x | (x : Y) ∈ C}
    | true => {x | (x : Y) ∈ B}
  let φ : ∀ i : Bool, C(S i, V) := fun i => by
    cases i with
    | false =>
      exact ⟨fun x => q ⟨x.val, x.property⟩,
        q.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
    | true =>
      exact ⟨fun x => G ⟨x.val, x.property⟩,
        G.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hφ : ∀ (i j : Bool) (x : ↥(C ∪ B))
      (hi : x ∈ S i) (hj : x ∈ S j), φ i ⟨x, hi⟩ = φ j ⟨x, hj⟩ := by
    intro i j x hi hj
    cases i <;> cases j
    · rfl
    · exact (hG ⟨x, hj⟩ hi).symm
    · exact hG ⟨x, hi⟩ hj
    · rfl
  have hcover : ⋃ i : Bool, S i = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases x.property with hx | hx
    · exact mem_iUnion.mpr ⟨false, hx⟩
    · exact mem_iUnion.mpr ⟨true, hx⟩
  have hclosed : ∀ i : Bool, IsClosed (S i) := by
    intro i
    cases i
    · exact hC.preimage continuous_subtype_val
    · exact hB.preimage continuous_subtype_val
  let ρ : C(↥(C ∪ B), V) :=
    ContinuousMap.liftClosedCover S φ hφ hcover hclosed (locallyFinite_of_finite _)
  refine ⟨ρ, ?_⟩
  intro x
  calc
    ρ (Set.inclusion (hVC.trans (subset_union_left : C ⊆ C ∪ B)) x) =
        q (Set.inclusion hVC x) :=
      ContinuousMap.liftClosedCover_coe (φ := φ) (hφ := hφ)
        (hcov := hcover) (hclosed := hclosed) (hfinite := locallyFinite_of_finite _)
        (i := false) ⟨⟨x, Or.inl (hVC x.property)⟩, hVC x.property⟩
    _ = x := hq x

end GenericTopology

section ActualPLCut

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

/-- Normalize the actual two-cap intersection, keeping the supplied prism f. -/
theorem simplexPrism_mem_cut_iff
    {C B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hCaps : C ∩ B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)))
    (p : HandlePrism) :
    (simplexPrismHomeomorph hf p : E) ∈ C ↔ p.1 = 0 ∨ p.1 = 1 := by
  let s := simplexClosedCellHomeomorph.symm (closedCellBallHomeomorph.symm p.2)
  let t := (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm p.1
  have heval : (simplexPrismHomeomorph hf p : E) = f (s.val, t.val) := rfl
  have htformula : (t : ℝ) = (p.1 : ℝ) * 2 - 1 := by
    dsimp [t]
    ring
  have htends : (t : ℝ) ∈ ({-1, 1} : Set ℝ) ↔ p.1 = 0 ∨ p.1 = 1 := by
    constructor
    · rintro (h | h)
      · left
        apply Subtype.ext
        change (p.1 : ℝ) = 0
        change (t : ℝ) = -1 at h
        linarith
      · right
        apply Subtype.ext
        change (p.1 : ℝ) = 1
        change (t : ℝ) = 1 at h
        linarith
    · rintro (h | h)
      · left
        change (t : ℝ) = -1
        rw [htformula, h]
        norm_num
      · right
        change (t : ℝ) = 1
        rw [htformula, h]
        norm_num
  rw [heval]
  constructor
  · intro hx
    obtain ⟨z, hz, hzf⟩ := hCaps.subset
      ⟨hx, hf.bijOn.mapsTo ⟨s.property, t.property⟩⟩
    have hzP : z ∈ stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1 := by
      refine ⟨hz.1, ?_⟩
      rcases hz.2 with h | h <;> rw [h] <;> norm_num
    have heq : z = (s.val, t.val) :=
      hf.bijOn.injOn hzP ⟨s.property, t.property⟩ hzf
    exact htends.mp (by simpa only [heq] using hz.2)
  · intro hp
    exact (hCaps.symm.subset
      ⟨(s.val, t.val), ⟨s.property, htends.mpr hp⟩, rfl⟩).1

/-- Every actual cut component retracts from the original carrier restored by
the same prism.  Finiteness pays clopenness and path connectedness internally.
The induced map is the literal inclusion at every original component basepoint. -/
theorem actual_cut_component_retraction
    (N R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite)
    {B : Set E} {f : (Fin 3 → ℝ) × ℝ → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3) ×ˢ Icc (-1 : ℝ) 1) B)
    (hUnion : R.space ∪ B = N.space)
    (hCaps : R.space ∩ B = f '' (stdSimplex ℝ (Fin 3) ×ˢ ({-1, 1} : Set ℝ)))
    (c : ConnectedComponents R.space) :
    ∃ hsub : (connectedComponentComplex R c).space ⊆ N.space,
    ∃ ρ : C(N.space, (connectedComponentComplex R c).space),
      Function.LeftInverse ρ (Set.inclusion hsub) ∧
      ∀ b : (connectedComponentComplex R c).space,
        Function.Injective (FundamentalGroup.map
          (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ :
            C((connectedComponentComplex R c).space, N.space)) b) := by
  letI : Finite R.faces := hRfin.to_subtype
  let V : Set E := (connectedComponentComplex R c).space
  have hVR : V ⊆ R.space := by
    intro x hx
    exact (iUnion_connectedComponentComplex_space R).subset (mem_iUnion.mpr ⟨c, hx⟩)
  letI : PathConnectedSpace V := pathConnectedSpace_component R c
  have hRclosed : IsClosed R.space := (isPolyhedron_space R).isCompact.isClosed
  have hBball : IsPLBall 3 B :=
    (isPLBall_three_prod (isPLBall_stdSimplex 2)
      (isPLBall_Icc (by norm_num : (-1 : ℝ) < 1))).of_isPLHomeomorphOn hf
  have hBclosed : IsClosed B := hBball.isPolyhedron.isCompact.isClosed
  obtain ⟨ρ₀, hρ₀⟩ := exists_retraction_of_actual_two_cap_union
    (simplexPrismHomeomorph hf) hRclosed hBclosed
    (simplexPrism_mem_cut_iff hf hCaps) hVR (isClopen_component_in_carrier R c)
  let hsub : V ⊆ N.space :=
    (hVR.trans (subset_union_left : R.space ⊆ R.space ∪ B)).trans hUnion.subset
  let eN : N.space ≃ₜ ↥(R.space ∪ B) := Homeomorph.setCongr hUnion.symm
  let ρ : C(N.space, V) := ρ₀.comp ⟨eN, eN.continuous⟩
  have hρ : Function.LeftInverse ρ (Set.inclusion hsub) := by
    intro x
    have hpoint : eN (Set.inclusion hsub x) =
        Set.inclusion (hVR.trans (subset_union_left : R.space ⊆ R.space ∪ B)) x := by
      apply Subtype.ext
      rfl
    change ρ₀ (eN (Set.inclusion hsub x)) = x
    rw [hpoint]
    exact hρ₀ x
  refine ⟨hsub, ρ, hρ, ?_⟩
  intro b
  exact injective_fundamentalGroup_map_of_leftInverse
    (⟨Set.inclusion hsub, continuous_inclusion hsub⟩ : C(V, N.space)) ρ hρ b

end ActualPLCut

end RauzyN4.InteriorHandlePi1

#print axioms RauzyN4.InteriorHandlePi1.locallyPathConnectedSpace_finite_complex
#print axioms RauzyN4.InteriorHandlePi1.pathConnectedSpace_component
#print axioms RauzyN4.InteriorHandlePi1.isClopen_component_in_carrier
#print axioms RauzyN4.InteriorHandlePi1.exists_retraction_of_clopen_subcarrier
#print axioms RauzyN4.InteriorHandlePi1.homotopic_maps_of_contractible_source
#print axioms RauzyN4.InteriorHandlePi1.exists_retraction_of_actual_two_cap_union
#print axioms RauzyN4.InteriorHandlePi1.simplexPrism_mem_cut_iff
#print axioms RauzyN4.InteriorHandlePi1.actual_cut_component_retraction
