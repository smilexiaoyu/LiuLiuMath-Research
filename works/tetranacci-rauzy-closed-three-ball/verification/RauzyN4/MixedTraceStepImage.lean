import RauzyN4.MixedTraceCarriedLoops

/-! One actual mixed step contributes at most one actual ambient loop.

The inner step uses the original cut's paid reconstruction, and its extra
loop is the same source-loop witness transported along an actual ambient
path. The separating case contributes no extra loop. The complete untouched
remainder is retained. The outer case uses the literal carrier inclusion.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.MixedTraceStepImage

open MixedCoreGoal MixedTraceCarriedLoops ActualAmbientHandleImage
open HandleReconstructionGoal ExteriorHandlePi1
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

def loopSet {G : Type} (L : List G) : Set G := {g | g ∈ L}

@[simp] theorem loopSet_nil {G : Type} : loopSet ([] : List G) = ∅ := by
  ext g
  simp [loopSet]

@[simp] theorem loopSet_singleton {G : Type} (g : G) : loopSet [g] = {g} := by
  ext x
  simp [loopSet]

@[simp] theorem loopSet_append {G : Type} (L R : List G) :
    loopSet (L ++ R) = loopSet L ∪ loopSet R := by
  ext g
  simp [loopSet]

/-- An extra loop is explicitly the image of a paid nonseparating source
loop, with its original generating conclusion and actual ambient path. -/
def InnerLoopOrigin
    {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (b : U) (g : FundamentalGroup U b) : Prop :=
  IsConnected d.cut.space ∧
  ∃ (x : d.cut.space) (p : Path b (coreToAmbient d (cutInclusion d x)))
    (ξ : FundamentalGroup N.space (cutInclusion d x)),
    Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) x) ∪ {ξ}) = ⊤ ∧
    transportedMap (coreToAmbient d) (cutInclusion d x) p ξ = g

/-- No image-generation hypothesis is supplied: both branches are obtained
from the actual restoring prism and the accepted reconstruction theorem. -/
theorem actual_inner_supplement
    {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    (hNc : IsConnected N.space)
    {D : Set E} {r : (Fin 3 → ℝ) → E}
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (S : Set E) (hSU : S ⊆ U) (hcutS : d.cut.space ⊆ S) (b : U) :
    ∃ L : List (FundamentalGroup U b), L.length ≤ 1 ∧
      (∀ g ∈ L, InnerLoopOrigin d b g) ∧
      carriedLoops N.space (coreInOpen d) b ⊆
        Subgroup.normalClosure (carriedLoops S hSU b ∪ loopSet L) := by
  letI : LocallyPathConnectedSpace N.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex N
  letI : ConnectedSpace N.space := isConnected_iff_connectedSpace.mp hNc
  letI : PathConnectedSpace N.space := PathConnectedSpace.of_locallyPathConnectedSpace
  letI : Finite d.cut.faces := d.finite_faces.to_subtype
  rcases actual_cut_connected_or_separating hNc d with hconn | hsep
  · obtain ⟨xv, hxv⟩ := hconn.nonempty
    let x : d.cut.space := ⟨xv, hxv⟩
    let y : N.space := cutInclusion d x
    by_cases hp : Nonempty (Path b (coreToAmbient d y))
    · let p : Path b (coreToAmbient d y) := Classical.choice hp
      obtain ⟨ξ, hξ⟩ := HandleReconstructionCertified.nonseparating_conclusion d hconn x
      let γ : FundamentalGroup U b := transportedMap (coreToAmbient d) y p ξ
      let P : Subgroup (FundamentalGroup U b) :=
        Subgroup.normalClosure (carriedLoops S hSU b ∪ {γ})
      have hgen : Subgroup.closure
          (Set.range (FundamentalGroup.map (cutInclusion d) x) ∪ {ξ}) ≤
          P.comap (transportedMap (coreToAmbient d) y p) := by
        apply (Subgroup.closure_le _).mpr
        rintro z (⟨δ, rfl⟩ | hz)
        · change transportedMap (coreToAmbient d) y p
            (FundamentalGroup.map (cutInclusion d) x δ) ∈ P
          rw [transportedMap_comp]
          change transportedMap (cutToAmbient d) x p δ ∈ P
          apply Subgroup.subset_normalClosure
          apply Or.inl
          apply carriedLoops_mono hcutS d.cut_in_open hSU b
          exact transported_mem_carried d.cut.space hconn d.cut_in_open b x p δ
        · rcases hz with rfl
          exact Subgroup.subset_normalClosure (Or.inr rfl)
      rw [hξ] at hgen
      refine ⟨[γ], by simp, ?_, ?_⟩
      · intro g hg
        obtain rfl := List.mem_singleton.mp hg
        exact ⟨hconn, x, p, ξ, hξ, rfl⟩
      · rw [loopSet_singleton]
        exact carriedLoops_le_of_one_anchor N.space (coreInOpen d) b y p P
          (fun δ => hgen (show δ ∈ (⊤ : Subgroup (FundamentalGroup N.space y)) from trivial))
    · refine ⟨[], by simp, by simp, ?_⟩
      rw [carriedLoops_empty_of_no_anchor N.space (coreInOpen d) b y hp]
      exact empty_subset _
  · obtain ⟨c₀, c₁, hne, h₀, h₁⟩ := hsep
    obtain ⟨xv₀, hxv₀⟩ :=
      (isConnected_connectedComponentComplex_space d.cut c₀).nonempty
    obtain ⟨xv₁, hxv₁⟩ :=
      (isConnected_connectedComponentComplex_space d.cut c₁).nonempty
    let x₀ : (connectedComponentComplex d.cut c₀).space := ⟨xv₀, hxv₀⟩
    let x₁ : (connectedComponentComplex d.cut c₁).space := ⟨xv₁, hxv₁⟩
    let y₀ := componentInclusion d c₀ x₀
    by_cases hp : Nonempty (Path b (coreToAmbient d y₀))
    · let p : Path b (coreToAmbient d y₀) := Classical.choice hp
      obtain ⟨q, e, he₀, he₁⟩ :=
        ActualSeparatingReconstruction.separating_conclusion hNc d
          c₀ c₁ hne h₀ h₁ x₀ x₁
      have hξ := AlgebraImageGeneration.closure_ranges_of_bool_coprod_equiv
        (DifferentialGeometry.Topology.VanKampen.fundamentalGroupSourceFactor x₀ x₁) e
      rw [he₀, he₁] at hξ
      let P : Subgroup (FundamentalGroup U b) :=
        Subgroup.normalClosure (carriedLoops S hSU b)
      have hgen : Subgroup.closure
          (Set.range (FundamentalGroup.map (componentInclusion d c₀) x₀) ∪
            Set.range ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
              (FundamentalGroup.map (componentInclusion d c₁) x₁))) ≤
          P.comap (transportedMap (coreToAmbient d) y₀ p) := by
        apply (Subgroup.closure_le _).mpr
        rintro z (⟨δ, rfl⟩ | ⟨δ, rfl⟩)
        · change transportedMap (coreToAmbient d) y₀ p
            (FundamentalGroup.map (componentInclusion d c₀) x₀ δ) ∈ P
          rw [transportedMap_comp]
          change transportedMap (ActualAmbientHandleImage.componentToAmbient d c₀)
            x₀ p δ ∈ P
          apply Subgroup.subset_normalClosure
          apply carriedLoops_mono ((ActualCutComponentPair.component_subset_cut d c₀).trans hcutS)
            ((ActualCutComponentPair.component_subset_cut d c₀).trans d.cut_in_open) hSU b
          exact transported_mem_carried _
            (isConnected_connectedComponentComplex_space d.cut c₀) _ b x₀ p δ
        · change transportedMap (coreToAmbient d) y₀ p
            (fundamentalGroupChangeBasepoint q
              (FundamentalGroup.map (componentInclusion d c₁) x₁ δ)) ∈ P
          rw [transportedMap_reanchor, transportedMap_comp]
          change transportedMap (ActualAmbientHandleImage.componentToAmbient d c₁) x₁
            (p.trans (q.map (coreToAmbient d).continuous)) δ ∈ P
          apply Subgroup.subset_normalClosure
          apply carriedLoops_mono ((ActualCutComponentPair.component_subset_cut d c₁).trans hcutS)
            ((ActualCutComponentPair.component_subset_cut d c₁).trans d.cut_in_open) hSU b
          exact transported_mem_carried _
            (isConnected_connectedComponentComplex_space d.cut c₁) _ b x₁
            (p.trans (q.map (coreToAmbient d).continuous)) δ
      rw [hξ] at hgen
      refine ⟨[], by simp, by simp, ?_⟩
      rw [loopSet_nil, union_empty]
      exact carriedLoops_le_of_one_anchor N.space (coreInOpen d) b y₀ p P
        (fun δ => hgen (show δ ∈ (⊤ : Subgroup (FundamentalGroup N.space y₀)) from trivial))
    · refine ⟨[], by simp, by simp, ?_⟩
      rw [carriedLoops_empty_of_no_anchor N.space (coreInOpen d) b y₀ hp]
      exact empty_subset _

/-- The origin record includes the actual selected component, the complete
remainder, the actual inner surgery and its exact next carrier. -/
def ActualStepLoop (next current : MultiCoreIn U) (b : U)
    (g : FundamentalGroup U b) : Prop :=
  ∃ (a : ConnectedComponents current.carrier)
    (B : Geometry.SimplicialComplex ℝ E) (_hBfin : B.faces.Finite),
    let A := connectedComponentComplex current.complex a
    letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
    IsCombinatorialManifoldWithBoundary 3 B ∧ B.space = current.carrier \ A.space ∧
    ∃ (c : ConnectedComponents (boundaryComplex 3 A).space)
      (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      ∃ hboundary : r '' stdSimplexBoundary 2 ⊆
          (connectedComponentComplex (boundaryComplex 3 A) c).space,
        ¬ (ContinuousMap.inclusion hboundary).Nullhomotopic ∧
        D ⊆ A.space ∧ D ∩ frontier A.space = r '' stdSimplexBoundary 2 ∧
        ∃ d : InteriorCompressionGoal.ActualInteriorCompressionData A D U r,
          SeparatingConclusion d ∧ NonseparatingConclusion d ∧
          next.carrier = d.cut.space ∪ B.space ∧ InnerLoopOrigin d b g

/-- A whole mixed step supplies its own at-most-one loop and normal image
bound. Unselected components are retained through the actual remainder. -/
theorem actual_step_supplement {next current : MultiCoreIn U}
    (h : ActualComponentMixedStep next current) (b : U) :
    ∃ L : List (FundamentalGroup U b), L.length ≤ 1 ∧
      (∀ g ∈ L, ActualStepLoop next current b g) ∧
      carriedLoops current.carrier current.inside b ⊆
        Subgroup.normalClosure (carriedLoops next.carrier next.inside b ∪ loopSet L) := by
  obtain ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon, hcases⟩ := h
  let A := connectedComponentComplex current.complex a
  letI : Finite A.faces := (connectedComponentComplex_faces_finite current.complex a).to_subtype
  have hAU : A.space ⊆ U := (ActualCoreComponents.component_subset current.complex a).trans current.inside
  have hBU : B.space ⊆ U := (hBspace.subset.trans sdiff_subset).trans current.inside
  rcases hcases with hinner | houter
  · obtain ⟨hDA, hDfront, d, hsep, hnsep, hnext⟩ := hinner
    have hcutnext : d.cut.space ⊆ next.carrier := fun _ hx => hnext.symm.subset (Or.inl hx)
    have hBnext : B.space ⊆ next.carrier := fun _ hx => hnext.symm.subset (Or.inr hx)
    obtain ⟨L, hlen, hL, hbound⟩ := actual_inner_supplement
      (isConnected_connectedComponentComplex_space current.complex a)
      d next.carrier next.inside hcutnext b
    refine ⟨L, hlen, ?_, ?_⟩
    · intro g hg
      exact ⟨a, B, hBfin, hB, hBspace, c, D, r, hr, hboundary, hnon,
        hDA, hDfront, d, hsep, hnsep, hnext, hL g hg⟩
    · intro g hg
      rcases carriedLoops_component_remainder current a B.space hBspace b hg with hg | hg
      · exact hbound hg
      · exact Subgroup.subset_normalClosure
          (Or.inl (carriedLoops_mono hBnext hBU next.inside b hg))
  · obtain ⟨hDC, hDU, d, hnext⟩ := houter
    have hmono : current.carrier ⊆ next.carrier := by
      intro x hx
      apply hnext.symm.subset
      by_cases hxa : x ∈ A.space
      · exact Or.inl (d.union_eq.symm.subset (Or.inl hxa))
      · exact Or.inr (hBspace.symm.subset ⟨hx, hxa⟩)
    refine ⟨[], by simp, by simp, ?_⟩
    intro g hg
    exact Subgroup.subset_normalClosure
      (Or.inl (carriedLoops_mono hmono current.inside next.inside b hg))

end RauzyN4.MixedTraceStepImage
