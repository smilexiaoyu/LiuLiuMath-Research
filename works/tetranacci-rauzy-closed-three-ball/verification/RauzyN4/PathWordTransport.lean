import RauzyN4.PathWordGroups

/-! Pointwise affine transport of checked words. The endpoint chain and
all parameters are preserved; this is stronger than equality of images. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {V E X V' E' Y : Type*} [DecidableEq V] [DecidableEq V']
variable [TopologicalSpace X] [TopologicalSpace Y]
variable (D : Graph V E X) (D' : Graph V' E' Y)

theorem realize_cons_apply (v : V) (a : Letter E) (w : Word E)
    (h : valid D v (a::w)=true) (t : unitInterval) :
    realize D v (a::w) h t=
      if ht : (t:ℝ) ≤ 1/2 then oriented D a
        ⟨2*(t:ℝ),by constructor <;> linarith [t.property.1]⟩
      else realize D (stop D a) w ((Bool.and_eq_true _ _).mp h).2
        ⟨2*(t:ℝ)-1,by constructor <;> linarith [t.property.2]⟩ := by
  change (((oriented D a).cast (congrArg D.point (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1)) rfl).trans
    (realize D (stop D a) w ((Bool.and_eq_true _ _).mp h).2)) t=_
  rw [Path.trans_apply]
  split_ifs <;> rfl

theorem oriented_values_map (em : E → E') (f : X → Y)
    (he : ∀ e t,D'.edge (em e) t=f (D.edge e t)) (a : Letter E) (t : unitInterval) :
    oriented D' (em a.1,a.2) t=f (oriented D a t) := by
  rcases a with ⟨e,b⟩
  cases b <;> exact he e _

theorem realize_values_map (em : E → E') (f : X → Y)
    (he : ∀ e t,D'.edge (em e) t=f (D.edge e t))
    (v : V) (v' : V') (w : Word E) (h : valid D v w=true)
    (h' : valid D' v' (w.map (fun k : Letter E => (em k.1,k.2)))=true)
    (hv : D'.point v'=f (D.point v)) (t : unitInterval) :
    realize D' v' (w.map (fun k : Letter E => (em k.1,k.2))) h' t=f (realize D v w h t) := by
  induction w generalizing v v' t with
  | nil => exact hv
  | cons a w ih =>
    change realize D' v' ((em a.1,a.2)::w.map (fun k : Letter E => (em k.1,k.2))) h' t=_
    rw [realize_cons_apply,realize_cons_apply]
    split_ifs with ht
    · exact oriented_values_map D D' em f he a _
    · apply ih _ _ _ _ _
      have hh := oriented_values_map D D' em f he a 1
      simpa only [Path.target] using hh

theorem path_values_map (em : E → E') (f : X → Y)
    (he : ∀ e t,D'.edge (em e) t=f (D.edge e t))
    (v z : V) (v' z' : V') (w : Word E) (h : checked D v z w=true)
    (h' : checked D' v' z' (w.map (fun k : Letter E => (em k.1,k.2)))=true)
    (hv : D'.point v'=f (D.point v)) (t : unitInterval) :
    path D' v' z' (w.map (fun k : Letter E => (em k.1,k.2))) h' t=f (path D v z w h t) :=
  realize_values_map D D' em f he v v' w _ _ hv t

/-- Word equality transports the endpoint-check proof by proof irrelevance. -/
theorem path_word_congr (v z : V) {w w' : Word E}
    (h : checked D v z w=true) (h' : checked D v z w'=true) (hw : w=w') :
    path D v z w h=path D v z w' h' := by
  subst w'
  rfl


end RauzyN4.PathWords
