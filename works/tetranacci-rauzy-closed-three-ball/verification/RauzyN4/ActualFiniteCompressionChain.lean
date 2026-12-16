import RauzyN4.ActualAmbientHandleImage
import RauzyN4.FiniteSourceReplacement

/-! Actual compression constructors for a finite source trace.

The local equality is proved from the accepted actual cut; it is not an input.
A fixed ambient basepoint is retained by an explicitly recorded ambient path.
All other components and every previously created loop remain in their literal
prefix/suffix positions. Subsequent traces may be built by these same two
constructors and by the proved transport operation.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualFiniteCompressionChain

open HandleReconstructionGoal ExteriorHandlePi1
open ActualAmbientHandleImage FiniteSourceReplacement
set_option autoImplicit false
set_option Elab.async false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
variable {D U : Set E} {r : (Fin 3 → ℝ) → E}
variable {X : Type} [TopologicalSpace X]

/-- Factor the group-only closure calculation before substituting the
dependent fundamental-group types. This keeps elaboration from unfolding
the original topology while inferring an intermediate subgroup. -/
private theorem replacement_of_image_pair
    {G H : Type} [Group G] [Group H]
    (pre post : List (Set H)) (φ : G →* H) (K : Subgroup G)
    (A B : Set G) (h : Subgroup.closure (A ∪ B) = K) :
    Replacement (pre ++ (φ '' (K : Set G)) :: post)
      (pre ++ mapSources φ [A, B] ++ post) := by
  have hgen : generated [A, B] = K := by
    simpa only [generated, sources, Set.union_empty] using h
  have hlocal : Subgroup.closure (φ '' (K : Set G)) =
      generated (mapSources φ [A, B]) := by
    calc
      Subgroup.closure (φ '' (K : Set G)) =
          (Subgroup.closure (K : Set G)).map φ := closure_image_map φ _
      _ = K.map φ := congrArg (fun L : Subgroup G => L.map φ) (closure_subgroup K)
      _ = (generated [A, B]).map φ :=
        congrArg (fun L : Subgroup G => L.map φ) hgen.symm
      _ = generated (mapSources φ [A, B]) := (generated_mapSources φ [A, B]).symm
  exact Replacement.replace pre post (mapSources φ [A, B]) (φ '' (K : Set G)) hlocal

/-- The original source map, transported to one fixed ambient basepoint by
the recorded actual ambient path. -/
def basedSource {A : Type} [TopologicalSpace A] (f : C(A, X)) (x : A) {z : X}
    (α : Path z (f x)) : Set (FundamentalGroup X z) :=
  (fundamentalGroupChangeBasepoint α).toMonoidHom '' Set.range (FundamentalGroup.map f x)

/-- A later cut can move a piece's anchor along an actual path in that same
piece. Its source set at the fixed ambient basepoint does not change. -/
theorem basedSource_reanchor {A : Type} [TopologicalSpace A]
    (f : C(A, X)) {x y : A} (q : Path x y) {z : X} (α : Path z (f x)) :
    basedSource f x α = basedSource f y (α.trans (q.map f.continuous)) :=
  transported_source_range_at_path_target f q α

/-- One actual nonseparating compression produces a legal finite replacement
at any fixed ambient basepoint. The same accepted loop is retained as its own
source; no global generation or local image equality is supplied by the caller. -/
theorem nonseparating_replacement_transported
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hconn : IsConnected d.cut.space) (b : d.cut.space)
    (f : C(N.space, X)) {z : X} (α : Path z (f (cutInclusion d b)))
    (pre post : List (Set (FundamentalGroup X z))) :
    ∃ ξ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {ξ}) = ⊤ ∧
      Replacement
        (pre ++ basedSource f (cutInclusion d b) α :: post)
        (pre ++ mapSources (fundamentalGroupChangeBasepoint α).toMonoidHom
          [Set.range (FundamentalGroup.map (f.comp (cutInclusion d)) b),
            {FundamentalGroup.map f (cutInclusion d b) ξ}] ++ post) := by
  obtain ⟨ξ, hξ, himage⟩ := nonseparating_map d hconn b f
  refine ⟨ξ, hξ, ?_⟩
  exact replacement_of_image_pair pre post (fundamentalGroupChangeBasepoint α).toMonoidHom
    (FundamentalGroup.map f (cutInclusion d b)).range
    (Set.range (FundamentalGroup.map (f.comp (cutInclusion d)) b))
    {FundamentalGroup.map f (cutInclusion d b) ξ} himage

/-- A genuine separating cut replaces its source by both actual component
images. The constructed connector is mapped by the same f and then transported
by the existing path α; old components and old loops remain literally present. -/
theorem separating_replacement_transported
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, w) : E) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, w) : E) ∈
        (connectedComponentComplex d.cut c₁).space)
    (b₀ : (connectedComponentComplex d.cut c₀).space)
    (b₁ : (connectedComponentComplex d.cut c₁).space)
    (f : C(N.space, X)) {z : X}
    (α : Path z (f (componentInclusion d c₀ b₀)))
    (pre post : List (Set (FundamentalGroup X z))) :
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
      Replacement
        (pre ++ basedSource f (componentInclusion d c₀ b₀) α :: post)
        (pre ++ mapSources (fundamentalGroupChangeBasepoint α).toMonoidHom
          [Set.range (FundamentalGroup.map (f.comp (componentInclusion d c₀)) b₀),
            Set.range ((fundamentalGroupChangeBasepoint (q.map f.continuous)).toMonoidHom.comp
              (FundamentalGroup.map (f.comp (componentInclusion d c₁)) b₁))] ++ post) := by
  obtain ⟨q, _, himage⟩ := separating_map hNc d c₀ c₁ hne h₀ h₁ b₀ b₁ f
  refine ⟨q, ?_⟩
  exact replacement_of_image_pair pre post (fundamentalGroupChangeBasepoint α).toMonoidHom
    (FundamentalGroup.map f (componentInclusion d c₀ b₀)).range
    (Set.range (FundamentalGroup.map (f.comp (componentInclusion d c₀)) b₀))
    (Set.range ((fundamentalGroupChangeBasepoint (q.map f.continuous)).toMonoidHom.comp
      (FundamentalGroup.map (f.comp (componentInclusion d c₁)) b₁))) himage

/-- Normal form for continuing the nonseparating branch: the child is again
an actual based source and the new transported loop remains a singleton. -/
theorem nonseparating_replacement
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (hconn : IsConnected d.cut.space) (b : d.cut.space)
    (f : C(N.space, X)) {z : X} (α : Path z (f (cutInclusion d b)))
    (pre post : List (Set (FundamentalGroup X z))) :
    ∃ ξ : FundamentalGroup N.space (cutInclusion d b),
      Subgroup.closure (Set.range (FundamentalGroup.map (cutInclusion d) b) ∪ {ξ}) = ⊤ ∧
      Replacement
        (pre ++ basedSource f (cutInclusion d b) α :: post)
        (pre ++ [basedSource (f.comp (cutInclusion d)) b α,
          {fundamentalGroupChangeBasepoint α
            (FundamentalGroup.map f (cutInclusion d b) ξ)}] ++ post) := by
  obtain ⟨ξ, hξ, hstep⟩ := nonseparating_replacement_transported
    d hconn b f α pre post
  refine ⟨ξ, hξ, ?_⟩
  simpa only [mapSources, List.map_cons, List.map_nil, basedSource,
    Set.image_singleton, MulEquiv.coe_toMonoidHom] using hstep

/-- Normal form for continuing the separating branch. The second child has
the actual concatenated connector α followed by the mapped handle connector.
Both children can now feed another compression constructor directly. -/
theorem separating_replacement
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (c₀ c₁ : ConnectedComponents d.cut.space) (hne : c₀ ≠ c₁)
    (h₀ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (0, w) : E) ∈
        (connectedComponentComplex d.cut c₀).space)
    (h₁ : ∀ w : CoreBall,
      (simplexPrismHomeomorph d.prism_homeomorph (1, w) : E) ∈
        (connectedComponentComplex d.cut c₁).space)
    (b₀ : (connectedComponentComplex d.cut c₀).space)
    (b₁ : (connectedComponentComplex d.cut c₁).space)
    (f : C(N.space, X)) {z : X}
    (α : Path z (f (componentInclusion d c₀ b₀)))
    (pre post : List (Set (FundamentalGroup X z))) :
    ∃ q : Path (componentInclusion d c₀ b₀) (componentInclusion d c₁ b₁),
      Replacement
        (pre ++ basedSource f (componentInclusion d c₀ b₀) α :: post)
        (pre ++ [basedSource (f.comp (componentInclusion d c₀)) b₀ α,
          basedSource (f.comp (componentInclusion d c₁)) b₁
            (α.trans (q.map f.continuous))] ++ post) := by
  obtain ⟨q, hstep⟩ := separating_replacement_transported
    hNc d c₀ c₁ hne h₀ h₁ b₀ b₁ f α pre post
  refine ⟨q, ?_⟩
  simpa only [mapSources, List.map_cons, List.map_nil, basedSource,
    MulEquiv.coe_toMonoidHom, image_range_changeBasepoint_comp] using hstep

/-- The new constructor and a subsequent finite trace concatenate without
reassuming ambient generation. This is the induction interface between stages. -/
theorem replacement_then_trace
    {G : Type} [Group G] {L M R : List (Set G)} {n : ℕ}
    (h : Replacement L M) (tail : Trace n M R) :
    Trace (n + 1) L R ∧ generated L = generated R :=
  ⟨Trace.step h tail, h.generated_eq.trans tail.generated_eq⟩

/-- A proved surjective original source, with its actual ambient transport,
starts the complete finite invariant at the whole original target group. -/
theorem basedSource_generated_eq_top
    (f : C(N.space, X)) (x : N.space) {z : X} (α : Path z (f x))
    (hf : Function.Surjective (FundamentalGroup.map f x)) :
    generated [basedSource f x α] = ⊤ := by
  have hsource : basedSource f x α = Set.univ := by
    apply Set.eq_univ_of_forall
    intro g
    obtain ⟨a, ha⟩ := hf ((fundamentalGroupChangeBasepoint α).symm g)
    refine ⟨FundamentalGroup.map f x a, ⟨a, rfl⟩, ?_⟩
    change fundamentalGroupChangeBasepoint α (FundamentalGroup.map f x a) = g
    rw [ha, MulEquiv.apply_symm_apply]
  simp only [generated, sources, hsource, Set.union_empty, Subgroup.closure_univ]

end RauzyN4.ActualFiniteCompressionChain
