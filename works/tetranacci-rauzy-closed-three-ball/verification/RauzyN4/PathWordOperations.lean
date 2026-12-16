import RauzyN4.PathWordTransport

/-! Checked endpoint words are closed under concatenation and inversion.
The corresponding path operations agree up to endpoint-fixed homotopy. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {V E X : Type*} [DecidableEq V] [TopologicalSpace X]
variable (D : Graph V E X)

def flipLetter (a : Letter E) : Letter E := (a.1,!a.2)

@[simp] theorem start_flip (a : Letter E) : start D (flipLetter a)=stop D a := by
  rcases a with ⟨e,b⟩; cases b <;> rfl
@[simp] theorem stop_flip (a : Letter E) : stop D (flipLetter a)=start D a := by
  rcases a with ⟨e,b⟩; cases b <;> rfl

theorem checked_nil (v : V) : checked D v v []=true := by simp [checked,valid,finish]

theorem checked_single (a : Letter E) : checked D (start D a) (stop D a) [a]=true := by
  simp [checked,valid,finish]

theorem checked_append {u v z : V} {a b : Word E}
    (ha : checked D u v a=true) (hb : checked D v z b=true) : checked D u z (a++b)=true := by
  have ha' := (Bool.and_eq_true _ _).mp ha
  have hb' := (Bool.and_eq_true _ _).mp hb
  have hav : finish D u a=v := of_decide_eq_true ha'.2
  have hbz : finish D v b=z := of_decide_eq_true hb'.2
  apply (Bool.and_eq_true _ _).mpr
  constructor
  · apply (valid_append D u a b).mpr
    exact ⟨ha'.1,by rw [hav]; exact hb'.1⟩
  · apply decide_eq_true
    rw [finish_append,hav,hbz]

theorem checked_inverse {v z : V} {w : Word E} (hw : checked D v z w=true) :
    checked D z v (FreeGroup.invRev w)=true := by
  induction w generalizing v z with
  | nil =>
    have hz : finish D v ([] : Word E)=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp hw).2
    change v=z at hz
    subst z
    exact checked_nil D v
  | cons a w ih =>
    have hvalid := (Bool.and_eq_true _ _).mp hw |>.1
    have hv : v=start D a := of_decide_eq_true ((Bool.and_eq_true _ _).mp hvalid).1
    have htail : checked D (stop D a) z w=true :=
      (Bool.and_eq_true _ _).mpr ⟨((Bool.and_eq_true _ _).mp hvalid).2,((Bool.and_eq_true _ _).mp hw).2⟩
    have hi := ih htail
    have hs : checked D (stop D a) v [flipLetter a]=true := by
      rw [hv,← start_flip D a,← stop_flip D a]
      exact checked_single D _
    have h := checked_append D hi hs
    simpa only [FreeGroup.invRev,List.reverse_cons,List.map_append,List.map_cons,List.map_nil,flipLetter] using h

variable {base : X} (stem : ∀ v,Path base (D.point v))

include stem in
theorem singleton_path (a : Letter E) :
    (path D (start D a) (stop D a) [a] (checked_single D a)).Homotopic (oriented D a) := by
  change ((oriented D a).trans (Path.refl (D.point (stop D a)))).Homotopic (oriented D a)
  exact Path.Homotopic.trans_refl _

include stem in
theorem whisker_word {b u v : V} (a : Letter E) (hu : u=start D a) (hv : v=stop D a)
    (su sv : Word E) (hsu : checked D b u su=true) (hsv : checked D b v sv=true) :
    ∃ h : checked D b b (su++[a]++FreeGroup.invRev sv)=true,
      (path D b b (su++[a]++FreeGroup.invRev sv) h).Homotopic
        (((path D b u su hsu).trans ((oriented D a).cast (congrArg D.point hu) (congrArg D.point hv))).trans
          (path D b v sv hsv).symm) := by
  subst u
  subst v
  have ha := checked_single D a
  have hab := checked_append D hsu ha
  have hi := checked_inverse D hsv
  have hall := checked_append D hab hi
  refine ⟨hall,?_⟩
  have h1 := append_path_homotopy D stem b (stop D a) b (su++[a]) (FreeGroup.invRev sv) hab hi hall
  have h2 := append_path_homotopy D stem b (start D a) (stop D a) su [a] hsu ha hab
  have h3 := singleton_path D stem a
  have h4 := inverse_path_homotopy D stem b (stop D a) sv hsv hi
  exact h1.trans ((h2.trans ((Path.Homotopic.refl _).hcomp h3)).hcomp h4)

end RauzyN4.PathWords
