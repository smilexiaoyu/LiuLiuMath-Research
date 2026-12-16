import RauzyN4.BoundedLoopFillingSpace
import Mathlib.Topology.TietzeExtension

/-! Simultaneous extension problems with ARBITRARY normal source spaces.
The index records a whole source, closed boundary and prescribed original
map. Bounded continuous functions on the disjoint union of all sources form
a complete space. Only the initial ambient extensions use Tietze; their
values are not claimed to lie in the original carriers. -/
noncomputable section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace RauzyN4.RecursiveExtensor
universe u v
set_option maxHeartbeats 5000000

structure Family (S : Type v) where
  K : S → Set R4
  compact : ∀ s,IsCompact (K s)
  nonempty : ∀ s,(K s).Nonempty
  plane : ∀ s,K s ⊆ stablePlane
  bound : ℝ
  bound_nonneg : 0≤bound
  norm_le : ∀ s x,x∈K s → ‖x‖≤bound

variable {S : Type v} (D : Family S)

structure Problem where
  state : S
  Source : Type u
  [topology : TopologicalSpace Source]
  [normal : NormalSpace Source]
  A : Set Source
  closed : IsClosed A
  boundary : C(A,R4)
  boundary_mem : ∀ a : A,boundary a∈D.K state

attribute [instance] Problem.topology Problem.normal

abbrev Domain := (p : Problem.{u,v} D) × p.Source
abbrev Functions := Domain.{u,v} D →ᵇ R4

def Conditions (F : Functions.{u,v} D) : Prop :=
  (∀ (p : Problem.{u,v} D) (a : p.A),F ⟨p,a.val⟩=p.boundary a) ∧
    ∀ z : Domain.{u,v} D,F z∈stablePlane
abbrev Space := {F : Functions.{u,v} D // Conditions.{u,v} D F}

theorem conditions_closed : IsClosed {F : Functions.{u,v} D | Conditions.{u,v} D F} := by
  have ev (x : Domain.{u,v} D) : Continuous (fun F : Functions.{u,v} D => F x) :=
    ContinuousEvalConst.continuous_eval_const x
  have hb (p : Problem.{u,v} D) (a : p.A) := isClosed_eq (ev ⟨p,a.val⟩)
    (continuous_const : Continuous (fun _ : Functions.{u,v} D => p.boundary a))
  have hp (x : Domain.{u,v} D) := stablePlane_isClosed.preimage (ev x)
  convert (isClosed_iInter (fun p => isClosed_iInter (fun a => hb p a))).inter
    (isClosed_iInter hp) using 1
  ext F
  simp only [Conditions,Set.mem_inter_iff,Set.mem_iInter,Set.mem_setOf_eq,Set.mem_preimage]

instance : CompleteSpace (Space.{u,v} D) := (conditions_closed D).completeSpace_coe

def clip (B : ℝ) (x : R4) : R4 := fun i => max (-B) (min B (x i))

theorem clip_continuous (B : ℝ) : Continuous (clip B) := by
  apply continuous_pi
  intro i
  exact continuous_const.max (continuous_const.min (continuous_apply i))

theorem clip_bound {B : ℝ} (hB : 0≤B) (x : R4) : ‖clip B x‖≤B := by
  rw [pi_norm_le_iff_of_nonneg hB]
  intro i
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

theorem clip_fixed {B : ℝ} {x : R4} (hx : ‖x‖≤B) : clip B x=x := by
  funext i
  have hi : |x i|≤B := (norm_le_pi_norm x i).trans hx
  have hlohi := abs_le.mp hi
  simp only [clip,min_eq_right hlohi.2,max_eq_right hlohi.1]

theorem projected_box_bounded : ∃ B : ℝ,0<B ∧ ∀ x : R4,‖x‖≤D.bound → ‖P x‖≤B := by
  have hc : IsCompact (P '' Metric.closedBall (0:R4) D.bound) :=
    (isCompact_closedBall (0:R4) D.bound).image continuous_P
  obtain ⟨B,hB,h⟩ := hc.isBounded.exists_pos_norm_le
  refine ⟨B,hB,?_⟩
  intro x hx
  exact h _ ⟨x,by simpa only [Metric.mem_closedBall,dist_zero_right] using hx,rfl⟩

def initialBound : ℝ := Classical.choose (projected_box_bounded D)

def ambientExtension (p : Problem.{u,v} D) : C(p.Source,R4) :=
  Classical.choose (p.boundary.exists_restrict_eq p.closed)

theorem ambientExtension_boundary (p : Problem.{u,v} D) (a : p.A) :
    ambientExtension D p a.val=p.boundary a :=
  congrArg (fun q : C(p.A,R4) => q a) (Classical.choose_spec (p.boundary.exists_restrict_eq p.closed))

def initialMap (p : Problem.{u,v} D) : C(p.Source,R4) :=
  ⟨fun x => P (clip D.bound (ambientExtension D p x)),
    continuous_P.comp ((clip_continuous D.bound).comp (ambientExtension D p).continuous)⟩

theorem initialMap_bound (p : Problem.{u,v} D) (x : p.Source) :
    ‖initialMap D p x‖≤ initialBound D :=
  (Classical.choose_spec (projected_box_bounded D)).2 _ (clip_bound D.bound_nonneg _)

def initial : Space.{u,v} D := by
  let F : Functions.{u,v} D := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z => initialMap D z.1 z.2) (continuous_sigma (fun p => (initialMap D p).continuous))
    (initialBound D) (fun z => initialMap_bound D z.1 z.2)
  refine ⟨F,?_,?_⟩
  · intro p a
    change P (clip D.bound (ambientExtension D p a.val))=p.boundary a
    rw [ambientExtension_boundary,clip_fixed (D.norm_le p.state _ (p.boundary_mem a)),
      P_eq_self (D.plane p.state (p.boundary_mem a))]
  · intro z
    exact total_P _

instance : Nonempty (Space.{u,v} D) := ⟨initial D⟩

theorem family_norm_bound (F : Space.{u,v} D) (z : Domain.{u,v} D) : ‖F.val z‖≤‖F.val‖ :=
  BoundedContinuousFunction.norm_coe_le_norm F.val z

def component (F : Space.{u,v} D) (p : Problem.{u,v} D) : C(p.Source,R4) :=
  ⟨fun x => F.val ⟨p,x⟩,F.val.continuous.comp continuous_sigmaMk⟩

end RauzyN4.RecursiveExtensor
