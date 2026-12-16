import RauzyN4.FiniteQuotientRelations
import RauzyN4.ExteriorSaturationCertified

/-! Actual meridians for the whole finite exterior compression trace.

Each head relation is the accepted handle's actual loop at the original
basepoint, joined by an actual path inside the current connected core.
Tail relations are lifted through the actual head inclusion. The record
retains these precise list-map equations, as well as the geometric witness
for every head meridian.

Local scratch draft; only root compiles and installs Mac source.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualExteriorRelations

open ExteriorSaturationGoal ExteriorSaturationCertified FiniteQuotientRelations

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

section Prepend

variable {G H K : Type*} [Group G] [Group H] [Group K]

private theorem exists_list_lift (q : G →* H) (hq : Function.Surjective q)
    (L : List H) : ∃ M : List G, M.map q = L ∧ M.length = L.length := by
  induction L with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x L ih =>
    obtain ⟨y, hy⟩ := hq x
    obtain ⟨M, hM, hlen⟩ := ih
    refine ⟨y :: M, ?_, ?_⟩
    · simp only [List.map_cons, hy, hM]
    · simp only [List.length_cons, hlen]

private theorem image_relationSet_of_map_eq (q : G →* H)
    (M : List G) (L : List H) (hmap : M.map q = L) :
    q '' relationSet M = relationSet L := by
  subst L
  ext y
  simp only [Set.mem_image, relationSet, Set.mem_setOf_eq, List.mem_map]

/-- A cons-type trace keeps the head meridian and lifts every tail relation
back to the old group through the actual surjective head map. -/
private theorem exists_prepend_relations
    (q : G →* H) (r : H →* K) (hq : Function.Surjective q)
    (γ : G) (hqker : q.ker = Subgroup.normalClosure ({γ} : Set G))
    (L : List H) (hrker : r.ker = Subgroup.normalClosure (relationSet L)) :
    ∃ M : List G, M.map q = L ∧ M.length = L.length ∧
      (r.comp q).ker = Subgroup.normalClosure (relationSet (γ :: M)) := by
  obtain ⟨M, hmap, hlen⟩ := exists_list_lift q hq L
  refine ⟨M, hmap, hlen, ?_⟩
  have hrker' : r.ker = Subgroup.normalClosure (q '' relationSet M) := by
    rw [image_relationSet_of_map_eq q M L hmap]
    exact hrker
  have hrels : relationSet (γ :: M) = ({γ} : Set G) ∪ relationSet M := by
    ext x
    simp [relationSet]
  rw [hrels]
  exact ker_comp_eq_normalClosure_union q r hq {γ} (relationSet M) hqker hrker'

end Prepend

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {U : Set E}

/-- A meridian is recorded by its actual exterior disk, its actual handle,
the equality identifying the next complex, and its path to the retained
basepoint. This is geometric data, not just an unspecified kernel generator. -/
def ActualStepMeridian {next current : CoreIn U} (b : current.carrier)
    (γ : FundamentalGroup current.carrier b) : Prop :=
  ∃ (e : EssentialExteriorDisk current)
    (d : ExteriorHandleGoal.ActualExteriorHandleData current.complex
      e.disk U e.parametrization),
    next.complex = d.complex ∧
    ∃ p : Path b (d.loop 0),
      γ = loopRepresentativeAlong p
        (⟨d.loop, rfl⟩ : basedCircleLoop (d.loop 0))

/-- The accepted one-handle kernel theorem is paid at every actual step.
Connectedness of the finite geometric core supplies the required actual path. -/
theorem actual_step_meridian_kernel {next current : CoreIn U}
    (h : ActualExteriorStep next current) (b : current.carrier) :
    ∃ γ : FundamentalGroup current.carrier b,
      ActualStepMeridian (next := next) b γ ∧
      (FundamentalGroup.map (ContinuousMap.inclusion (actual_step_mono h)) b).ker =
        Subgroup.normalClosure ({γ} : Set (FundamentalGroup current.carrier b)) := by
  obtain ⟨e, d, hnext⟩ := h
  letI : PathConnectedSpace current.complex.space :=
    isPathConnected_iff_pathConnectedSpace.mp
      (SimplicialComplex.isPathConnected_geometricSpace current.complex current.connected)
  let p : Path b (d.loop 0) := PathConnectedSpace.somePath b (d.loop 0)
  let γ : FundamentalGroup current.carrier b :=
    loopRepresentativeAlong p (⟨d.loop, rfl⟩ : basedCircleLoop (d.loop 0))
  refine ⟨γ, ⟨e, d, hnext, p, rfl⟩, ?_⟩
  have hspace : next.carrier = current.carrier ∪ d.ball := by
    change next.complex.space = current.complex.space ∪ d.ball
    rw [hnext, d.union_eq]
  have transport : ∀ (Y : Set E), Y = current.carrier ∪ d.ball →
      ∀ hsub : current.carrier ⊆ Y,
        (FundamentalGroup.map (ContinuousMap.inclusion hsub) b).ker =
          Subgroup.normalClosure ({γ} : Set (FundamentalGroup current.carrier b)) := by
    intro Y hY hsub
    subst Y
    exact d.kernel b p
  exact transport next.carrier hspace _

/-- An audit record tied to the SAME actual trace and original basepoint.
Every tail list is the image of its recorded original lifts under the actual
head inclusion; the first entry is the actual head meridian. -/
inductive MeridianLiftRecord :
    {A B : CoreIn U} → {n : ℕ} → ActualExteriorTrace A B n →
      (b : A.carrier) → List (FundamentalGroup A.carrier b) → Prop
  | refl (C : CoreIn U) (b : C.carrier) :
      MeridianLiftRecord (ActualExteriorTrace.refl C) b []
  | cons {A B C : CoreIn U} {n : ℕ}
      (hs : ActualExteriorStep B A) (ht : ActualExteriorTrace B C n)
      (b : A.carrier) (γ : FundamentalGroup A.carrier b)
      (hγ : ActualStepMeridian (next := B) b γ)
      (L : List (FundamentalGroup B.carrier (Set.inclusion (actual_step_mono hs) b)))
      (M : List (FundamentalGroup A.carrier b))
      (hmap : M.map (FundamentalGroup.map
        (ContinuousMap.inclusion (actual_step_mono hs)) b) = L)
      (tail : MeridianLiftRecord ht (Set.inclusion (actual_step_mono hs) b) L) :
      MeridianLiftRecord (ActualExteriorTrace.cons hs ht) b (γ :: M)

/-- Exactly one original relation is recorded per actual exterior handle.
Their normal closure is the kernel of the literal whole-trace inclusion. -/
theorem actual_trace_relations {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) (b : A.carrier) :
    ∃ L : List (FundamentalGroup A.carrier b),
      L.length = n ∧ MeridianLiftRecord h b L ∧
      (FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono h)) b).ker =
        Subgroup.normalClosure (relationSet L) := by
  induction h with
  | refl C =>
    refine ⟨[], rfl, MeridianLiftRecord.refl C b, ?_⟩
    have hid : FundamentalGroup.map
        (ContinuousMap.inclusion (actual_trace_mono (ActualExteriorTrace.refl C))) b =
        MonoidHom.id (FundamentalGroup C.carrier b) := by
      ext g
      induction g using Path.Homotopic.Quotient.ind with
      | mk p => rfl
    rw [hid]
    exact ker_id_eq_normalClosure_nil
  | @cons A B C n hs ht ih =>
    let hAB : A.carrier ⊆ B.carrier := actual_step_mono hs
    let hBC : B.carrier ⊆ C.carrier := actual_trace_mono ht
    let bB : B.carrier := Set.inclusion hAB b
    let q := FundamentalGroup.map (ContinuousMap.inclusion hAB) b
    let r := FundamentalGroup.map (ContinuousMap.inclusion hBC) bB
    obtain ⟨γ, hγ, hqker⟩ := actual_step_meridian_kernel hs b
    have hq : Function.Surjective q := actual_step_surjective hs b
    obtain ⟨L, hlen, hrecord, hrker⟩ := ih bB
    obtain ⟨M, hmap, hMlen, hker⟩ :=
      exists_prepend_relations q r hq γ hqker L hrker
    refine ⟨γ :: M, ?_, ?_, ?_⟩
    · simp only [List.length_cons, hMlen, hlen]
    · exact MeridianLiftRecord.cons hs ht b γ hγ L M hmap hrecord
    · have hcomp := inclusion_map_comp hAB hBC b
      rw [← hcomp]
      exact hker

/-- The entire actual relation list is null under the SAME original ambient
inclusion. The ambient kernel itself is not asserted to be generated by L. -/
theorem actual_trace_relations_original_ambient {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) (b : A.carrier) :
    ∃ L : List (FundamentalGroup A.carrier b),
      L.length = n ∧ MeridianLiftRecord h b L ∧
      (FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono h)) b).ker =
        Subgroup.normalClosure (relationSet L) ∧
      ∀ g ∈ L, FundamentalGroup.map (ContinuousMap.inclusion A.inside) b g = 1 := by
  obtain ⟨L, hlen, hrecord, hker⟩ := actual_trace_relations h b
  refine ⟨L, hlen, hrecord, hker, ?_⟩
  let q := FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono h)) b
  let α := FundamentalGroup.map (ContinuousMap.inclusion A.inside) b
  let β := FundamentalGroup.map (ContinuousMap.inclusion B.inside)
    (Set.inclusion (actual_trace_mono h) b)
  have hcomm : β.comp q = α := inclusion_map_comp (actual_trace_mono h) B.inside b
  intro g hg
  exact MonoidHom.mem_ker.mp
    (relations_mem_original_ambient_kernel q α β hcomm L hker g hg)

/-- Removing repeated recorded meridians gives at most n actual original
normal generators, each still null in the original ambient target. -/
theorem actual_trace_finite_relations {A B : CoreIn U} {n : ℕ}
    (h : ActualExteriorTrace A B n) (b : A.carrier) :
    ∃ S : Finset (FundamentalGroup A.carrier b), S.card ≤ n ∧
      (FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono h)) b).ker =
        Subgroup.normalClosure (S : Set (FundamentalGroup A.carrier b)) ∧
      ∀ g ∈ S, FundamentalGroup.map (ContinuousMap.inclusion A.inside) b g = 1 := by
  obtain ⟨L, hlen, _, hker⟩ := actual_trace_relations h b
  let q := FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono h)) b
  let α := FundamentalGroup.map (ContinuousMap.inclusion A.inside) b
  let β := FundamentalGroup.map (ContinuousMap.inclusion B.inside)
    (Set.inclusion (actual_trace_mono h) b)
  have hcomm : β.comp q = α := inclusion_map_comp (actual_trace_mono h) B.inside b
  obtain ⟨S, hcard, hS, hmem⟩ :=
    finite_relation_set_of_list q α β hcomm L hker n hlen.le
  exact ⟨S, hcard, hS, fun g hg => MonoidHom.mem_ker.mp (hmem g hg)⟩

/-- The constructed saturated core comes with the complete actual meridian
record, rather than an assumed finite relation presentation. -/
theorem actual_exterior_saturation_with_relations
    (hU : IsOpen U) (hdim : Module.finrank ℝ E = 3) (C : CoreIn U) :
    ∃ (n : ℕ) (R : CoreIn U) (htrace : ActualExteriorTrace C R n),
      ExteriorSaturated R ∧ n + cost R ≤ cost C ∧
      ∀ b : C.carrier, ∃ L : List (FundamentalGroup C.carrier b),
        L.length = n ∧ MeridianLiftRecord htrace b L ∧
        (FundamentalGroup.map (ContinuousMap.inclusion (actual_trace_mono htrace)) b).ker =
          Subgroup.normalClosure (relationSet L) ∧
        ∀ g ∈ L, FundamentalGroup.map (ContinuousMap.inclusion C.inside) b g = 1 := by
  obtain ⟨n, R, ht, hsat⟩ := exists_terminal hU hdim C
  exact ⟨n, R, ht, hsat, actual_trace_length_add_final_le_initial hdim ht,
    fun b => actual_trace_relations_original_ambient ht b⟩

end RauzyN4.ActualExteriorRelations
