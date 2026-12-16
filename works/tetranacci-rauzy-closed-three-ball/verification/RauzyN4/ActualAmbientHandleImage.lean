import RauzyN4.HandleReconstructionCertified
import RauzyN4.AlgebraImageGeneration

/-! Ambient images of the accepted actual handle reconstruction.

Every conclusion uses the same original core, cut, components, and connector
or axis-loop witness as the accepted reconstruction.  The output is an exact
image equality.  No ambient surjectivity is inferred from an inclusion or
from a retraction.  The continuous-map statements also permit a fixed chart
map to be composed without replacing the original geometric carriers. -/

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualAmbientHandleImage

open HandleReconstructionGoal ExteriorHandlePi1 AlgebraImageGeneration
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}

/-- The original ambient inclusion is already paid for by the actual cut and
restoring ball.  This is not an additional input. -/
theorem coreInOpen
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    N.space ⊆ U := by
  rw [← d.restoration]
  exact union_subset d.cut_in_open d.ball_in_open

def coreToAmbient
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    C(N.space, U) := ContinuousMap.inclusion (coreInOpen d)

def cutToAmbient
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    C(d.cut.space, U) := ContinuousMap.inclusion d.cut_in_open

def componentToAmbient
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents d.cut.space) :
    C((connectedComponentComplex d.cut c).space, U) :=
  ContinuousMap.inclusion ((ActualCutComponentPair.component_subset_cut d c).trans
    d.cut_in_open)

theorem coreToAmbient_comp_cut
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    (coreToAmbient d).comp (cutInclusion d) = cutToAmbient d := by
  ext x
  rfl

theorem coreToAmbient_comp_component
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c : ConnectedComponents d.cut.space) :
    (coreToAmbient d).comp (componentInclusion d c) = componentToAmbient d c := by
  ext x
  rfl

/-- Induced homomorphisms retain the literal continuous-map composition. -/
theorem fundamentalGroup_map_comp
    {A B X : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace X]
    (f : C(B, X)) (g : C(A, B)) (a : A) :
    (FundamentalGroup.map f (g a)).comp (FundamentalGroup.map g a) =
      FundamentalGroup.map (f.comp g) a := by
  ext z
  exact Path.Homotopic.Quotient.map_comp.symm

/-- The connector itself is mapped to the new target, with its original
orientation and endpoints. -/
theorem fundamentalGroup_map_changeBasepoint
    {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) {a₀ a₁ : A} (q : Path a₀ a₁) :
    (FundamentalGroup.map f a₀).comp (fundamentalGroupChangeBasepoint q).toMonoidHom =
      (fundamentalGroupChangeBasepoint (q.map f.continuous)).toMonoidHom.comp
        (FundamentalGroup.map f a₁) := by
  ext z
  exact (fundamentalGroupChangeBasepoint_map f q z).symm

/-- Successive actual connectors concatenate in their recorded order. -/
theorem fundamentalGroupChangeBasepoint_trans
    {A : Type} [TopologicalSpace A] {a₀ a₁ a₂ : A}
    (p : Path a₀ a₁) (q : Path a₁ a₂) (g : FundamentalGroup A a₂) :
    fundamentalGroupChangeBasepoint p (fundamentalGroupChangeBasepoint q g) =
      fundamentalGroupChangeBasepoint (p.trans q) g := by
  let a : FundamentalGroupoid.mk a₀ ⟶ FundamentalGroupoid.mk a₁ :=
    Path.Homotopic.Quotient.mk p
  let b : FundamentalGroupoid.mk a₁ ⟶ FundamentalGroupoid.mk a₂ :=
    Path.Homotopic.Quotient.mk q
  change (a ≫ ((b ≫ g) ≫ CategoryTheory.Groupoid.inv b)) ≫
      CategoryTheory.Groupoid.inv a =
    ((a ≫ b) ≫ g) ≫ CategoryTheory.Groupoid.inv (a ≫ b)
  simp [CategoryTheory.Category.assoc]

/-- A twice transported factor is the source transported along the actual
concatenated path. This lets a separating output be reused as the next actual
source, with its path record preserved. -/
theorem image_range_changeBasepoint_comp
    {A : Type} [TopologicalSpace A] {a₀ a₁ a₂ : A}
    {G : Type} [Group G] (p : Path a₀ a₁) (q : Path a₁ a₂)
    (h : G →* FundamentalGroup A a₂) :
    (fundamentalGroupChangeBasepoint p) ''
        Set.range ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp h) =
      (fundamentalGroupChangeBasepoint (p.trans q)) '' Set.range h := by
  ext y
  constructor
  · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
    refine ⟨h g, ⟨g, rfl⟩, ?_⟩
    exact (fundamentalGroupChangeBasepoint_trans p q (h g)).symm
  · rintro ⟨z, ⟨g, rfl⟩, rfl⟩
    refine ⟨fundamentalGroupChangeBasepoint q (h g), ⟨g, rfl⟩, ?_⟩
    exact fundamentalGroupChangeBasepoint_trans p q (h g)

/-- Moving a piece's anchor along a genuine path inside that same piece does
not change its transported source subgroup. The target basepoint stays fixed;
the recorded target connector is extended by the image of that source path. -/
theorem transported_source_range_at_path_target
    {A X : Type} [TopologicalSpace A] [TopologicalSpace X]
    (f : C(A, X)) {a₀ a₁ : A} (q : Path a₀ a₁)
    {z : X} (α : Path z (f a₀)) :
    (fundamentalGroupChangeBasepoint α) '' Set.range (FundamentalGroup.map f a₀) =
      (fundamentalGroupChangeBasepoint (α.trans (q.map f.continuous))) ''
        Set.range (FundamentalGroup.map f a₁) := by
  ext y
  constructor
  · rintro ⟨g, ⟨a, rfl⟩, rfl⟩
    let b := (fundamentalGroupChangeBasepoint q).symm a
    refine ⟨FundamentalGroup.map f a₁ b, ⟨b, rfl⟩, ?_⟩
    rw [← fundamentalGroupChangeBasepoint_trans,
      fundamentalGroupChangeBasepoint_map]
    change fundamentalGroupChangeBasepoint α
      (FundamentalGroup.map f a₀
        (fundamentalGroupChangeBasepoint q ((fundamentalGroupChangeBasepoint q).symm a))) = _
    rw [MulEquiv.apply_symm_apply]
  · rintro ⟨g, ⟨b, rfl⟩, rfl⟩
    refine ⟨FundamentalGroup.map f a₀ (fundamentalGroupChangeBasepoint q b),
      ⟨fundamentalGroupChangeBasepoint q b, rfl⟩, ?_⟩
    rw [← fundamentalGroupChangeBasepoint_map,
      fundamentalGroupChangeBasepoint_trans]

/-- Nonseparating reconstruction through any fixed map of the original core.
The same original core loop witnesses both the already proved reconstruction
and its new image equality. -/
theorem nonseparating_map
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hconn : IsConnected d.cut.space) (b : d.cut.space)
    {X : Type} [TopologicalSpace X] (f : C(N.space, X)) :
    ∃ ξ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {ξ}) = ⊤ ∧
      Subgroup.closure
        (Set.range (FundamentalGroup.map (f.comp (cutInclusion d)) b) ∪
          {FundamentalGroup.map f (cutInclusion d b) ξ}) =
        (FundamentalGroup.map f (cutInclusion d b)).range := by
  obtain ⟨ξ, hξ⟩ := HandleReconstructionCertified.nonseparating_conclusion d hconn b
  refine ⟨ξ, hξ, ?_⟩
  have h := closure_composed_range_union_singleton_eq_range
    (FundamentalGroup.map (cutInclusion d) b)
    (FundamentalGroup.map f (cutInclusion d b)) ξ hξ
  rw [fundamentalGroup_map_comp] at h
  exact h

/-- Exact separating image equality.  Both original component homomorphisms
and the image of the very same constructed connector are retained. -/
theorem separating_map
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
        (connectedComponentComplex d.cut c₁).space)
    (b₀ : (connectedComponentComplex d.cut c₀).space)
    (b₁ : (connectedComponentComplex d.cut c₁).space)
    {X : Type} [TopologicalSpace X] (f : C(N.space, X)) :
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
      Subgroup.closure
        (Set.range (FundamentalGroup.map (componentInclusion d c₀) b₀) ∪
          Set.range ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
            (FundamentalGroup.map (componentInclusion d c₁) b₁))) = ⊤ ∧
      Subgroup.closure
        (Set.range (FundamentalGroup.map (f.comp (componentInclusion d c₀)) b₀) ∪
          Set.range ((fundamentalGroupChangeBasepoint
              (q.map f.continuous)).toMonoidHom.comp
            (FundamentalGroup.map (f.comp (componentInclusion d c₁)) b₁))) =
        (FundamentalGroup.map f (componentInclusion d c₀ b₀)).range := by
  obtain ⟨q, e, he₀, he₁⟩ :=
    ActualSeparatingReconstruction.separating_conclusion hNc d c₀ c₁ hne h₀ h₁ b₀ b₁
  have hgen := closure_ranges_of_bool_coprod_equiv
    (fundamentalGroupSourceFactor b₀ b₁) e
  rw [he₀, he₁] at hgen
  refine ⟨q, hgen, ?_⟩
  have h := closure_composed_ranges_eq_range
    (FundamentalGroup.map (componentInclusion d c₀) b₀)
    ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
      (FundamentalGroup.map (componentInclusion d c₁) b₁))
    (FundamentalGroup.map f (componentInclusion d c₀ b₀)) hgen
  have hright :
      (FundamentalGroup.map f (componentInclusion d c₀ b₀)).comp
        ((fundamentalGroupChangeBasepoint q).toMonoidHom.comp
          (FundamentalGroup.map (componentInclusion d c₁) b₁)) =
      (fundamentalGroupChangeBasepoint (q.map f.continuous)).toMonoidHom.comp
        (FundamentalGroup.map (f.comp (componentInclusion d c₁)) b₁) := by
    ext z
    change FundamentalGroup.map f (componentInclusion d c₀ b₀)
      (fundamentalGroupChangeBasepoint q
        (FundamentalGroup.map (componentInclusion d c₁) b₁ z)) = _
    rw [← fundamentalGroupChangeBasepoint_map f q]
    apply congrArg (fundamentalGroupChangeBasepoint (q.map f.continuous))
    exact Path.Homotopic.Quotient.map_comp.symm
  rw [hright, fundamentalGroup_map_comp] at h
  exact h

/-- The literal cut-to-U image and the image of the accepted axis-loop witness
generate exactly the literal original core-to-U image. -/
theorem nonseparating_image
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hconn : IsConnected d.cut.space) (b : d.cut.space) :
    ∃ ξ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {ξ}) = ⊤ ∧
      Subgroup.closure
        (Set.range (FundamentalGroup.map (cutToAmbient d) b) ∪
          {FundamentalGroup.map (coreToAmbient d) (cutInclusion d b) ξ}) =
        (FundamentalGroup.map (coreToAmbient d) (cutInclusion d b)).range := by
  obtain ⟨ξ, hξ, himage⟩ := nonseparating_map d hconn b (coreToAmbient d)
  refine ⟨ξ, hξ, ?_⟩
  exact himage

/-- The two literal component-to-U images, transported using the original
constructed connector mapped into U, generate exactly the original core image. -/
theorem separating_image
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ z : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
        (connectedComponentComplex d.cut c₁).space)
    (b₀ : (connectedComponentComplex d.cut c₀).space)
    (b₁ : (connectedComponentComplex d.cut c₁).space) :
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
      Subgroup.closure
        (Set.range (FundamentalGroup.map (componentToAmbient d c₀) b₀) ∪
          Set.range ((fundamentalGroupChangeBasepoint
              (q.map (coreToAmbient d).continuous)).toMonoidHom.comp
            (FundamentalGroup.map (componentToAmbient d c₁) b₁))) =
        (FundamentalGroup.map (coreToAmbient d) (componentInclusion d c₀ b₀)).range := by
  obtain ⟨q, _, himage⟩ := separating_map hNc d c₀ c₁ hne h₀ h₁ b₀ b₁
    (coreToAmbient d)
  refine ⟨q, ?_⟩
  exact himage

/-- Every actual compression is covered by the two reconstruction branches.
The end components are produced by the original prism; a connected cut is
proved when they coincide.  No classification is supplied by the caller. -/
theorem actual_cut_connected_or_separating
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r) :
    IsConnected d.cut.space ∨
      ∃ c₀ c₁ : ConnectedComponents d.cut.space, c₀ ≠ c₁ ∧
        (∀ z : CoreBall,
          (simplexPrismHomeomorph d.prism_homeomorph (0, z) : E) ∈
            (connectedComponentComplex d.cut c₀).space) ∧
        (∀ z : CoreBall,
          (simplexPrismHomeomorph d.prism_homeomorph (1, z) : E) ∈
            (connectedComponentComplex d.cut c₁).space) := by
  obtain ⟨c₀, c₁, h₀, h₁, _⟩ :=
    ActualCutComponentPair.exists_actual_end_components hNc d
  by_cases heq : c₀ = c₁
  · subst c₁
    left
    have hspace : d.cut.space = (connectedComponentComplex d.cut c₀).space := by
      simpa only [union_self] using
        ActualCutComponentPair.cut_eq_union_of_actual_caps hNc d c₀ c₀ h₀ h₁
    rw [hspace]
    letI : Finite d.cut.faces := d.finite_faces.to_subtype
    letI : PathConnectedSpace (connectedComponentComplex d.cut c₀).space :=
      InteriorHandlePi1.pathConnectedSpace_component d.cut c₀
    exact isConnected_iff_connectedSpace.mpr inferInstance
  · exact Or.inr ⟨c₀, c₁, heq, h₀, h₁⟩

/-- A separately supplied proof of surjectivity pays precisely for replacing
an exact image by the whole original ambient group. -/
theorem range_eq_top_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) : f.range = ⊤ := by
  apply top_unique
  intro y _
  exact hf y

end RauzyN4.ActualAmbientHandleImage
