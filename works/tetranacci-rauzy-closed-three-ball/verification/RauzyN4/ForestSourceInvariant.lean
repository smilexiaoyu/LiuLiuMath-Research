import RauzyN4.FrozenForestSourceGoal
import RauzyN4.ActualTerminalForest

/-! Actual source decoration of the complete geometric compression forest.

The geometric tree is constructed by well-founded recursion. This module
decorates that same finite tree, keeping both separating branches and every
nonseparating handle loop in the fixed original target group. No finite trace
or terminal source decomposition is required from the caller.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ForestSourceInvariant

open TerminalForestGoal ForestSourceGoal HandleReconstructionGoal ExteriorHandlePi1
open ActualFiniteCompressionChain FiniteSourceReplacement
set_option autoImplicit false
set_option Elab.async false

section Algebra

universe u
variable {G : Type u} [Group G]

/-- Prefix and suffix sources, including earlier handle loops, remain in
their literal positions during a local replacement. -/
theorem replacement_context {L R : List (Set G)} (h : Replacement L R)
    (pre post : List (Set G)) :
    Replacement (pre ++ L ++ post) (pre ++ R ++ post) := by
  cases h with
  | replace pre' post' fresh old local_eq =>
    simpa only [List.append_assoc, List.cons_append] using
      Replacement.replace (pre ++ pre') (post' ++ post) fresh old local_eq

theorem trace_context {n : ℕ} {L R : List (Set G)} (h : Trace n L R)
    (pre post : List (Set G)) : Trace n (pre ++ L ++ post) (pre ++ R ++ post) := by
  induction h with
  | refl L => exact Trace.refl _
  | step head tail ih => exact Trace.step (replacement_context head pre post) ih

/-- Both branches are processed, with the exact sum of their actual step
counts. This performs no permutation of already retained loop sources. -/
theorem trace_append {n m : ℕ} {L₀ R₀ L₁ R₁ : List (Set G)}
    (left : Trace n L₀ R₀) (right : Trace m L₁ R₁) :
    Trace (n + m) (L₀ ++ L₁) (R₀ ++ R₁) := by
  have hleft : Trace n (L₀ ++ L₁) (R₀ ++ L₁) := by
    simpa only [List.nil_append] using trace_context left [] L₁
  have hright : Trace m (R₀ ++ L₁) (R₀ ++ R₁) := by
    simpa only [List.append_nil] using trace_context right R₀ []
  exact hleft.trans hright

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {X : Type} [TopologicalSpace X] {z : X}

@[simp] theorem entrySources_append
    (L R : List (SourceEntry (E := E) X z)) :
    entrySources (L ++ R) = entrySources L ++ entrySources R := by
  simp only [entrySources, List.map_append]

@[simp] theorem componentPieces_append
    (L R : List (SourceEntry (E := E) X z)) :
    componentPieces (L ++ R) = componentPieces L ++ componentPieces R := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases e <;> simp only [List.cons_append, componentPieces, ih]

@[simp] theorem componentSources_append
    (L R : List (SourceEntry (E := E) X z)) :
    componentSources (L ++ R) = componentSources L ++ componentSources R := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases e <;> simp only [List.cons_append, componentSources, ih]

@[simp] theorem retainedLoops_append
    (L R : List (SourceEntry (E := E) X z)) :
    retainedLoops (L ++ R) = retainedLoops L ++ retainedLoops R := by
  induction L with
  | nil => rfl
  | cons e L ih =>
    cases e <;> simp only [List.cons_append, retainedLoops, ih]

/-- The chronological record contains exactly all actual component sources
and all retained loops. Only their union is normalized; the trace is unchanged. -/
theorem entrySources_union (entries : List (SourceEntry (E := E) X z)) :
    sources (entrySources entries) =
      sources (componentSources entries) ∪ {γ | γ ∈ retainedLoops entries} := by
  induction entries with
  | nil => simp only [entrySources, componentSources, retainedLoops,
      List.map_nil, sources, List.not_mem_nil, Set.setOf_false, Set.union_empty]
  | cons e entries ih =>
    cases e with
    | component P =>
      change P.source ∪ sources (entrySources entries) =
        (P.source ∪ sources (componentSources entries)) ∪ {γ | γ ∈ retainedLoops entries}
      rw [ih, Set.union_assoc]
    | handle γ =>
      change {γ} ∪ sources (entrySources entries) =
        sources (componentSources entries) ∪ {δ | δ ∈ γ :: retainedLoops entries}
      rw [ih]
      ext δ
      simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_setOf_eq, List.mem_cons]
      constructor
      · rintro (hγ | hcomponent | hloop)
        · exact Or.inr (Or.inl hγ)
        · exact Or.inl hcomponent
        · exact Or.inr (Or.inr hloop)
      · rintro (hcomponent | hγ | hloop)
        · exact Or.inr (Or.inl hcomponent)
        · exact Or.inl hγ
        · exact Or.inr (Or.inr hloop)

theorem entrySources_generated_normalized
    (entries : List (SourceEntry (E := E) X z)) :
    generated (entrySources entries) =
      generated (componentSources entries ++ loopSources (retainedLoops entries)) := by
  unfold generated
  rw [sources_append, sources_loopSources]
  exact congrArg Subgroup.closure (entrySources_union entries)

/-- A needed reanchoring path is constructed INSIDE the same actual core.
No ambient path existence is a new premise. -/
def corePath (P : CorePiece (E := E)) (x y : P.complex.space) : Path x y := by
  letI : LocallyPathConnectedSpace P.complex.space :=
    InteriorHandlePi1.locallyPathConnectedSpace_finite_complex P.complex
  letI : ConnectedSpace P.complex.space := isConnected_iff_connectedSpace.mp P.connected
  letI : PathConnectedSpace P.complex.space := PathConnectedSpace.of_locallyPathConnectedSpace
  exact PathConnectedSpace.somePath x y

/-- Every existing actual compression tree receives actual maps, anchors,
connectors and loop witnesses. This is used internally by the existence
theorem below, whose caller supplies no tree. -/
theorem decorate_compression_tree {P : CorePiece (E := E)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} (tree : CompressionTree P n leaves) :
    ∀ (f : C(P.complex.space, X)) (x : P.complex.space) (α : Path z (f x)),
      ∃ entries : List (SourceEntry (E := E) X z),
        SourceDecoration P f x α n leaves entries := by
  induction tree with
  | terminal P h =>
    intro f x α
    exact ⟨[.component ⟨P, f, x, α⟩], SourceDecoration.terminal P h f x α⟩
  | @nonseparating P w hconn n leaves child ih =>
    intro f x α
    obtain ⟨y, hy⟩ := hconn.nonempty
    let b : w.data.cut.space := ⟨y, hy⟩
    let p := corePath P x (cutInclusion w.data b)
    let β := α.trans (p.map f.continuous)
    obtain ⟨ξ, hξ, hstep⟩ :=
      nonseparating_replacement w.data hconn b f β [] []
    have hreanchor : basedSource f x α = basedSource f (cutInclusion w.data b) β :=
      basedSource_reanchor f p α
    have replacement : Replacement [basedSource f x α]
        [basedSource (f.comp (cutInclusion w.data)) b β,
          {transportedHandleLoop w f b β ξ}] := by
      rw [hreanchor]
      simpa only [List.nil_append, List.append_nil, transportedHandleLoop] using hstep
    obtain ⟨entries, decoration⟩ := ih (f.comp (cutInclusion w.data)) b β
    exact ⟨entries ++ [.handle (transportedHandleLoop w f b β ξ)],
      SourceDecoration.nonseparating w hconn b p ξ hξ replacement decoration⟩
  | @separating P w c₀ c₁ hne h₀ h₁ hall n₀ n₁ leftLeaves rightLeaves
      left right ihleft ihright =>
    intro f x α
    obtain ⟨y₀, hy₀⟩ := (componentPiece w c₀).connected.nonempty
    obtain ⟨y₁, hy₁⟩ := (componentPiece w c₁).connected.nonempty
    let b₀ : (componentPiece w c₀).complex.space := ⟨y₀, hy₀⟩
    let b₁ : (componentPiece w c₁).complex.space := ⟨y₁, hy₁⟩
    let p := corePath P x (componentInclusion w.data c₀ b₀)
    let β := α.trans (p.map f.continuous)
    obtain ⟨q, hstep⟩ := separating_replacement P.connected w.data
      c₀ c₁ hne h₀ h₁ b₀ b₁ f β [] []
    have hreanchor : basedSource f x α = basedSource f (componentInclusion w.data c₀ b₀) β :=
      basedSource_reanchor f p α
    have replacement : Replacement [basedSource f x α]
        [basedSource (f.comp (componentInclusion w.data c₀)) b₀ β,
          basedSource (f.comp (componentInclusion w.data c₁)) b₁
            (β.trans (q.map f.continuous))] := by
      rw [hreanchor]
      simpa only [List.nil_append, List.append_nil] using hstep
    obtain ⟨leftEntries, leftDecoration⟩ :=
      ihleft (f.comp (componentInclusion w.data c₀)) b₀ β
    obtain ⟨rightEntries, rightDecoration⟩ :=
      ihright (f.comp (componentInclusion w.data c₁)) b₁ (β.trans (q.map f.continuous))
    exact ⟨leftEntries ++ rightEntries,
      SourceDecoration.separating w c₀ c₁ hne h₀ h₁ hall b₀ b₁ p q replacement
        leftDecoration rightDecoration⟩

/-- Erasing source decorations retains every actual cut and both children. -/
theorem decoration_tree {P : CorePiece (E := E)} {f : C(P.complex.space, X)}
    {x : P.complex.space} {α : Path z (f x)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} {entries : List (SourceEntry (E := E) X z)}
    (decoration : SourceDecoration P f x α n leaves entries) :
    CompressionTree P n leaves := by
  induction decoration with
  | terminal P h f x α => exact CompressionTree.terminal P h
  | nonseparating w hconn b p ξ hξ replacement child ih =>
    exact CompressionTree.nonseparating w hconn ih
  | separating w c₀ c₁ hne h₀ h₁ hall b₀ b₁ p q replacement left right ihleft ihright =>
    exact CompressionTree.separating w c₀ c₁ hne h₀ h₁ hall ihleft ihright

/-- The component projection is the entire actual leaf list, in its order. -/
theorem decoration_components_exact {P : CorePiece (E := E)} {f : C(P.complex.space, X)}
    {x : P.complex.space} {α : Path z (f x)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} {entries : List (SourceEntry (E := E) X z)}
    (decoration : SourceDecoration P f x α n leaves entries) :
    componentPieces entries = leaves := by
  induction decoration with
  | terminal P h f x α => rfl
  | nonseparating w hconn b p ξ hξ replacement child ih =>
    simp only [componentPieces_append, componentPieces, List.append_nil, ih]
  | separating w c₀ c₁ hne h₀ h₁ hall b₀ b₁ p q replacement left right ihleft ihright =>
    rw [componentPieces_append, ihleft, ihright]

/-- There is exactly one ordered source rewrite per actual compression node. -/
theorem decoration_trace {P : CorePiece (E := E)} {f : C(P.complex.space, X)}
    {x : P.complex.space} {α : Path z (f x)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} {entries : List (SourceEntry (E := E) X z)}
    (decoration : SourceDecoration P f x α n leaves entries) :
    Trace n [basedSource f x α] (entrySources entries) := by
  induction decoration with
  | terminal P h f x α => exact Trace.refl _
  | @nonseparating P f x α w hconn b p ξ hξ replacement n leaves entries child ih =>
    apply Trace.step replacement
    rw [entrySources_append]
    exact trace_context ih [] [{transportedHandleLoop w f b (α.trans (p.map f.continuous)) ξ}]
  | separating w c₀ c₁ hne h₀ h₁ hall b₀ b₁ p q replacement left right ihleft ihright =>
    apply Trace.step replacement
    rw [entrySources_append]
    exact trace_append ihleft ihright

/-- Every stored terminal component map is the literal restriction of the
original root map. The included carrier and its proof are produced here. -/
theorem decoration_maps_literal {P : CorePiece (E := E)} {f : C(P.complex.space, X)}
    {x : P.complex.space} {α : Path z (f x)} {n : ℕ}
    {leaves : List (CorePiece (E := E))} {entries : List (SourceEntry (E := E) X z)}
    (decoration : SourceDecoration P f x α n leaves entries) :
    ∀ B : BasedPiece (E := E) X z, SourceEntry.component B ∈ entries →
      ∃ hsub : B.piece.complex.space ⊆ P.complex.space,
        ∀ y : B.piece.complex.space, B.map y = f ⟨y.val, hsub y.property⟩ := by
  induction decoration with
  | terminal P h f x α =>
    intro B hB
    have heq : B = ⟨P, f, x, α⟩ := by
      exact SourceEntry.component.inj (List.mem_singleton.mp hB)
    subst B
    exact ⟨subset_rfl, fun _ => rfl⟩
  | nonseparating w hconn b p ξ hξ replacement child ih =>
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨hsub, hmap⟩ := ih B hB
      refine ⟨hsub.trans w.data.cut_in_core, ?_⟩
      intro y
      exact hmap y
    · cases List.mem_singleton.mp hB
  | separating w c₀ c₁ hne h₀ h₁ hall b₀ b₁ p q replacement left right ihleft ihright =>
    intro B hB
    rcases List.mem_append.mp hB with hB | hB
    · obtain ⟨hsub, hmap⟩ := ihleft B hB
      refine ⟨hsub.trans
        ((ActualCutComponentPair.component_subset_cut w.data c₀).trans w.data.cut_in_core), ?_⟩
      intro y
      exact hmap y
    · obtain ⟨hsub, hmap⟩ := ihright B hB
      refine ⟨hsub.trans
        ((ActualCutComponentPair.component_subset_cut w.data c₁).trans w.data.cut_in_core), ?_⟩
      intro y
      exact hmap y

/-- Construct the whole actual terminal forest and its exact source trace.
There is no supplied tree, trace, decomposition, or global-generation premise. -/
theorem exists_terminal_source_forest (hdim : Module.finrank ℝ E = 3)
    (P : CorePiece (E := E)) (f : C(P.complex.space, X))
    (x : P.complex.space) (α : Path z (f x)) :
    Nonempty (TerminalSourceForest P f x α) := by
  obtain ⟨n, leaves, tree, hnonempty, hterminal, hinside, hbound⟩ :=
    ActualTerminalForest.exists_terminal_forest hdim P
  obtain ⟨entries, decoration⟩ := decorate_compression_tree tree f x α
  exact ⟨{
    steps := n
    leaves := leaves
    entries := entries
    tree := tree
    decoration := decoration
    components_exact := decoration_components_exact decoration
    leaves_nonempty := hnonempty
    terminal := hterminal
    inside := hinside
    bound := hbound
    trace := decoration_trace decoration }⟩

theorem original_frozen_goal : FrozenForestSourceGoal (E := E) := by
  intro hdim P X instX z f x α
  exact exists_terminal_source_forest hdim P f x α

/-- Full generation propagates to all actual terminal pieces and all loops. -/
theorem terminal_sources_generate {P : CorePiece (E := E)} {f : C(P.complex.space, X)}
    {x : P.complex.space} {α : Path z (f x)}
    (F : TerminalSourceForest P f x α) (hgen : generated [basedSource f x α] = ⊤) :
    generated (componentSources F.entries ++ loopSources (retainedLoops F.entries)) = ⊤ := by
  rw [← entrySources_generated_normalized]
  exact F.trace.generated_eq_top hgen

end RauzyN4.ForestSourceInvariant
