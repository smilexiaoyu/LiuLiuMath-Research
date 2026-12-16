import RauzyN4.MaximumNerveExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Exact extension of a finite CLOSED cover along a map from a closed
subset. Every source intersection is certified by an entire target
intersection, and on the original subset all memberships are preserved
in both directions. No ANR hypothesis on the cover members is used. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.ClosedCarrier
universe u v w
set_option maxHeartbeats 4000000
variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Z : Type w} [MetricSpace Z]

def joint {X : Type*} (D : V → Set X) (s : Finset V) : Set X :=
  {x | ∀ v∈s,x∈D v}

theorem joint_closed {X : Type*} [TopologicalSpace X] (D : V → Set X)
    (hD : ∀ v,IsClosed (D v)) (s : Finset V) : IsClosed (joint D s) := by
  have he : joint D s=⋂ v∈s,D v := by ext x;simp [joint]
  rw [he]
  exact isClosed_iInter (fun v => isClosed_iInter (fun _ => hD v))

theorem joint_antitone {X : Type*} (D : V → Set X) {s t : Finset V} (h : s⊆t) :
    joint D t ⊆ joint D s := fun _ hx v hv => hx v (h hv)

structure Cover (K : Set Z) where
  sets : V → Set Z
  closed : ∀ v,IsClosed (sets v)
  covers : K=⋃ v,sets v
  faces : NerveCollapse.Faces V
  exact_faces : ∀ s,s∈faces ↔ s.Nonempty ∧ (joint sets s).Nonempty
  collapse : NerveCollapse.Certificate faces

namespace Cover
open scoped Classical
variable {K : Set Z} (C : Cover (V := V) K)

def score (v : V) (z : Z) : ℝ := if h : (C.sets v).Nonempty then
  -Metric.infDist z (C.sets v) else -1

theorem score_continuous (v : V) : Continuous (C.score v) := by
  change Continuous (fun z : Z => C.score v z)
  by_cases h : (C.sets v).Nonempty
  · simp only [score,dif_pos h]
    exact (Metric.continuous_infDist_pt (C.sets v)).neg
  · simp only [score,dif_neg h]
    exact continuous_const

theorem score_nonpos (v : V) (z : Z) : C.score v z≤0 := by
  unfold score
  split_ifs
  · exact neg_nonpos.mpr Metric.infDist_nonneg
  · norm_num

theorem score_zero (v : V) (z : Z) : C.score v z=0 ↔ z∈C.sets v := by
  by_cases h : (C.sets v).Nonempty
  · simp only [score,dif_pos h,neg_eq_zero]
    exact ((C.closed v).mem_iff_infDist_zero h).symm
  · have hz : z∉C.sets v := fun hz => h ⟨z,hz⟩
    simp [score,h,hz]

theorem score_top (z : K) : MaxNerve.top (fun v => C.score v z.val)=0 := by
  apply MaxNerve.top_eq_of_bounds
  · intro v;exact C.score_nonpos v z.val
  · have hz : z.val ∈ ⋃ v,C.sets v := by rw [← C.covers];exact z.property
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    exact ⟨v,(C.score_zero v z.val).mpr hv⟩

theorem score_mem (z : K) : (fun v => C.score v z.val)∈MaxNerve.region C.faces := by
  let s : Finset V := Finset.univ.filter (fun v => z.val∈C.sets v)
  have hs : s.Nonempty := by
    have hz : z.val ∈ ⋃ v,C.sets v := by rw [← C.covers];exact z.property
    obtain ⟨v,hv⟩ := mem_iUnion.mp hz
    exact ⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ v,hv⟩⟩
  have hj : (joint C.sets s).Nonempty :=
    ⟨z.val,fun v hv => (Finset.mem_filter.mp hv).2⟩
  refine ⟨s,(C.exact_faces s).mpr ⟨hs,hj⟩,?_⟩
  intro v hv
  rw [C.score_top z]
  have hnot : z.val∉C.sets v := by simpa [s] using hv
  exact lt_of_le_of_ne (C.score_nonpos v z.val) (by
    intro he;exact hnot ((C.score_zero v z.val).mp he))

structure Refinement {Y : Type u} [TopologicalSpace Y] (A : Set Y)
    (f : C(A,K)) where
  piece : V → Set Y
  closed : ∀ v,IsClosed (piece v)
  covers : (⋃ v,piece v)=univ
  trace : ∀ (a : A) v,a.val∈piece v ↔ (f a).val∈C.sets v
  positive : ∀ s,(joint piece s).Nonempty → (joint C.sets s).Nonempty

/-- An actual whole-domain closed cover, exactly anchored to every original
boundary membership, with no spurious target intersection. -/
theorem exists_refinement {Y : Type u} [TopologicalSpace Y] [NormalSpace Y]
    (A : Set Y) (hA : IsClosed A) (f : C(A,K)) : Nonempty (C.Refinement A f) := by
  let W : C(A,MaxNerve.region C.faces) := {
    toFun a := ⟨fun v => C.score v (f a).val,C.score_mem (f a)⟩
    continuous_toFun := (continuous_pi (fun v => (C.score_continuous v).comp
      (continuous_subtype_val.comp f.continuous))).subtype_mk _ }
  letI : TietzeExtension.{u,v} (MaxNerve.region C.faces) := MaxNerve.region_tietze C.collapse
  obtain ⟨g,hg⟩ := W.exists_restrict_eq hA
  let P : V → Set Y := fun v => {y | (g y).val v=MaxNerve.top (g y).val}
  have hp (v : V) : IsClosed (P v) := isClosed_eq
    ((continuous_apply v).comp (continuous_subtype_val.comp g.continuous))
    (MaxNerve.continuous_top.comp (continuous_subtype_val.comp g.continuous))
  have hc : (⋃ v,P v)=univ := by
    apply eq_univ_iff_forall.mpr
    intro y
    obtain ⟨v,hv⟩ := MaxNerve.exists_top (g y).val
    exact mem_iUnion.mpr ⟨v,hv⟩
  refine ⟨⟨P,hp,hc,?_,?_⟩⟩
  · intro a v
    have he : g a.val=W a := congrArg (fun q : C(A,MaxNerve.region C.faces) => q a) hg
    change (g a.val).val v=MaxNerve.top (g a.val).val ↔ _
    rw [he]
    change C.score v (f a).val=MaxNerve.top (fun w => C.score w (f a).val) ↔ _
    rw [C.score_top (f a)]
    exact C.score_zero v (f a).val
  · intro s hs
    obtain ⟨y,hy⟩ := hs
    obtain ⟨t,ht,hmax⟩ := (g y).property
    obtain ⟨z,hz⟩ := ((C.exact_faces t).mp ht).2
    refine ⟨z,?_⟩
    intro v hv
    apply hz v
    by_contra hnot
    have hlt := hmax v hnot
    have he := hy v hv
    change (g y).val v=MaxNerve.top (g y).val at he
    rw [he] at hlt
    exact lt_irrefl _ hlt

end Cover
end RauzyN4.ClosedCarrier
