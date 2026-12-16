import Mathlib

/-! Finite oriented path words with a kernel-checked endpoint chain. A word
is realized by actual continuous paths, without an embedded graph hypothesis.
Every point remains in the declared carrier when the input edges do. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [TopologicalSpace X]

structure Graph (V E X : Type*) [TopologicalSpace X] where
  point : V → X
  source : E → V
  target : E → V
  edge : ∀ e,Path (point (source e)) (point (target e))

abbrev Letter (E : Type*) := E × Bool
abbrev Word (E : Type*) := List (Letter E)

variable (D : Graph V E X)

def start (a : Letter E) : V := if a.2 then D.source a.1 else D.target a.1
def stop (a : Letter E) : V := if a.2 then D.target a.1 else D.source a.1

def oriented (a : Letter E) : Path (D.point (start D a)) (D.point (stop D a)) :=
  if h : a.2 then (D.edge a.1).cast (by simp [start,h]) (by simp [stop,h])
  else (D.edge a.1).symm.cast (by simp [start,h]) (by simp [stop,h])

def finish : V → Word E → V
  | v,[] => v
  | _,a::w => finish (stop D a) w

def valid : V → Word E → Bool
  | _,[] => true
  | v,a::w => decide (v=start D a) && valid (stop D a) w

def checked (v z : V) (w : Word E) : Bool := valid D v w && decide (finish D v w=z)

private theorem cons_first {v : V} {a : Letter E} {w : Word E}
    (h : valid D v (a::w)=true) : v=start D a := by
  simpa only [valid,Bool.and_eq_true,decide_eq_true_eq] using (Bool.and_eq_true _ _).mp h |>.1

private theorem cons_tail {v : V} {a : Letter E} {w : Word E}
    (h : valid D v (a::w)=true) : valid D (stop D a) w=true := (Bool.and_eq_true _ _).mp h |>.2

def realize : (v : V) → (w : Word E) → valid D v w=true → Path (D.point v) (D.point (finish D v w))
  | v,[],_ => Path.refl (D.point v)
  | v,a::w,h => ((oriented D a).cast (congrArg D.point (cons_first D h)) rfl).trans
      (realize (stop D a) w (cons_tail D h))

def path (v z : V) (w : Word E) (h : checked D v z w=true) : Path (D.point v) (D.point z) :=
  (realize D v w ((Bool.and_eq_true _ _).mp h).1).cast rfl
    (congrArg D.point (of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2)).symm

/-- Reversing an edge reverses its parameter, not merely its endpoint labels. -/
theorem oriented_mem (a : Letter E) {A : Set X}
    (h : ∀ t,D.edge a.1 t ∈ A) (t : unitInterval) : oriented D a t ∈ A := by
  unfold oriented
  split_ifs <;> apply h

theorem realize_mem {A : Set X} (v : V) (w : Word E) (h : valid D v w=true)
    (hv : D.point v ∈ A) (hw : ∀ a ∈ w,∀ t,D.edge a.1 t ∈ A) (t : unitInterval) :
    realize D v w h t ∈ A := by
  induction w generalizing v t with
  | nil => exact hv
  | cons a w ih =>
    have hm : ∀ u,oriented D a u ∈ A := oriented_mem D a (hw a (by simp))
    have hz : D.point (stop D a) ∈ A := by simpa only [Path.target] using hm 1
    change (((oriented D a).cast (congrArg D.point (cons_first D h)) rfl).trans
      (realize D (stop D a) w (cons_tail D h))) t ∈ A
    rw [Path.trans_apply]
    split_ifs
    · exact hm _
    · exact ih _ _ hz (fun b hb => hw b (List.mem_cons_of_mem a hb)) _

theorem path_mem {A : Set X} (v z : V) (w : Word E) (h : checked D v z w=true)
    (hv : D.point v ∈ A) (hw : ∀ a ∈ w,∀ t,D.edge a.1 t ∈ A) (t : unitInterval) :
    path D v z w h t ∈ A := realize_mem D v w _ hv hw t

@[simp] theorem finish_append (v : V) (a b : Word E) : finish D v (a++b)=finish D (finish D v a) b := by
  induction a generalizing v with
  | nil => rfl
  | cons x xs ih => exact ih _

theorem valid_append (v : V) (a b : Word E) :
    valid D v (a++b)=true ↔ valid D v a=true ∧ valid D (finish D v a) b=true := by
  induction a generalizing v with
  | nil => simp [valid,finish]
  | cons x xs ih => simp only [List.cons_append,valid,finish,Bool.and_eq_true,ih]; tauto

/-- The carrier result is independent of intersections between graph edges. -/
theorem closed_word (v : V) (w : Word E) (h : checked D v v w=true) {A : Set X}
    (hv : D.point v ∈ A) (hw : ∀ a ∈ w,∀ t,D.edge a.1 t ∈ A) :
    ∃ p : Path (D.point v) (D.point v),∀ t,p t ∈ A :=
  ⟨path D v v w h,path_mem D v v w h hv hw⟩

end RauzyN4.PathWords
