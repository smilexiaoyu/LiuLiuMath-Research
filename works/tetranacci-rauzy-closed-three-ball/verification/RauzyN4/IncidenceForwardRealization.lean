import RauzyN4.IncidenceCompatibleValues

/-! A concrete continuous forward realization of an arbitrary finite
multigraph, constructed by descending compatible maps from its compact
segment cover. The existence of the map is proved, not assumed. No
injectivity, edge-image disjointness or path-lifting hypothesis is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.AbstractGraph.Incidence
set_option maxHeartbeats 3000000
variable {V E X : Type*} [DecidableEq V] [DecidableEq E] [TopologicalSpace X]
variable (D : PathWords.Graph V E X)

abbrev ChartIndex := Node (V := V) (E := E) ⊕ (E × Fin 3)

/-- Each vertex also has a constant interval chart, avoiding any assumption
that the original graph has no isolated vertices. -/
abbrev ChartSource := (c : ChartIndex (V := V) (E := E)) × I

def chartPoint : ChartSource (V := V) (E := E) → Space D
  | ⟨Sum.inl v,_⟩ => vertexPoint (relation D) v
  | ⟨Sum.inr (e,j),t⟩ => leg D e j t

def chartValue : ChartSource (V := V) (E := E) → X
  | ⟨Sum.inl v,_⟩ => nodeValue D v
  | ⟨Sum.inr (e,j),t⟩ => pieceValue D e j t

theorem chartPoint_continuous : Continuous (chartPoint D) := by
  apply continuous_sigma
  intro c
  cases c with
  | inl v => exact continuous_const
  | inr k => exact (leg D k.1 k.2).continuous

theorem chartValue_continuous : Continuous (chartValue D) := by
  apply continuous_sigma
  intro c
  cases c with
  | inl v => exact continuous_const
  | inr k => exact pieceValue_continuous D k.1 k.2

theorem chartPoint_surjective : Function.Surjective (chartPoint D) := by
  intro x
  obtain ⟨a,b,hab,t,he⟩ := x.property
  rcases hab with hab|⟨e,j,ha,hb⟩
  · subst b
    have h : line a a t=vertex a := by funext v; simp only [line]; ring
    rw [h] at he
    exact ⟨⟨Sum.inl a,0⟩,Subtype.ext he⟩
  · subst a
    subst b
    exact ⟨⟨Sum.inr (e,j),t⟩,Subtype.ext he⟩

/-- Every fiber, including original loop endpoints, has one original value. -/
theorem chartValue_factors : Function.FactorsThrough (chartValue D) (chartPoint D) := by
  rintro ⟨a,t⟩ ⟨b,u⟩ h
  cases a with
  | inl a =>
    cases b with
    | inl b =>
      have he : a=b := vertexPoint_injective (relation D) h
      exact congrArg (nodeValue D) he
    | inr k => exact (pieceValue_at_vertex D k.1 k.2 a u h.symm).symm
  | inr k =>
    cases b with
    | inl b => exact pieceValue_at_vertex D k.1 k.2 b t h
    | inr l => exact pieceValue_fiber D k.1 l.1 k.2 l.2 t u h

variable [Fintype V] [Fintype E]

def chartMap : C(ChartSource (V := V) (E := E),Space D) := ⟨chartPoint D,chartPoint_continuous D⟩
def valueMap : C(ChartSource (V := V) (E := E),X) := ⟨chartValue D,chartValue_continuous D⟩

theorem chartMap_quotient : Topology.IsQuotientMap (chartMap D) :=
  (chartPoint_continuous D).isClosedMap.isQuotientMap (chartPoint_continuous D) (chartPoint_surjective D)

/-- The actual continuous map determined by all the original edge paths. -/
def forward : C(Space D,X) := (chartMap_quotient D).lift (valueMap D) (chartValue_factors D)

theorem forward_chart (c : ChartSource (V := V) (E := E)) :
    forward D (chartPoint D c)=chartValue D c :=
  congrArg (fun F : C(ChartSource (V := V) (E := E),X) => F c)
    ((chartMap_quotient D).lift_comp (valueMap D) (chartValue_factors D))

@[simp] theorem forward_vertex (v : V) : forward D (vertexNode D v)=D.point v :=
  forward_chart D ⟨Sum.inl (Sum.inl v),0⟩

@[simp] theorem forward_node (v : Node (V := V) (E := E)) :
    forward D (vertexPoint (relation D) v)=nodeValue D v :=
  forward_chart D ⟨Sum.inl v,0⟩

@[simp] theorem forward_leg (e : E) (j : Fin 3) (t : I) :
    forward D (leg D e j t)=D.edge e (third j t) := forward_chart D ⟨Sum.inr (e,j),t⟩

/-- All of the abstract graph maps into the stated original carrier,
not merely its vertices or sampled edge points. -/
theorem forward_mem {A : Set X} (hv : ∀ v,D.point v ∈ A) (he : ∀ e t,D.edge e t ∈ A)
    (x : Space D) : forward D x ∈ A := by
  obtain ⟨c,rfl⟩ := chartPoint_surjective D x
  rw [forward_chart]
  rcases c with ⟨v,t⟩
  cases v with
  | inl v =>
    cases v with
    | inl v => exact hv v
    | inr q =>
      rcases q with ⟨e,b⟩
      cases b <;> exact he e _
  | inr q => exact he q.1 _

end RauzyN4.AbstractGraph.Incidence
