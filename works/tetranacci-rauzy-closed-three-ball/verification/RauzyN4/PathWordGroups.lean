import RauzyN4.FinitePathWords

/-! Noncommutative word identities imply genuine endpoint-fixed homotopies
of the corresponding paths. The group operation is traversal in written
order; it is not the reverse-composition convention of FundamentalGroup. -/
noncomputable section
open Set
namespace RauzyN4.PathWords
set_option maxHeartbeats 4000000
variable {X V E : Type*} [TopologicalSpace X] [DecidableEq V]

abbrev Q (x y : X) := Path.Homotopic.Quotient x y

structure LoopClass (x : X) where
  value : Q x x

@[ext] theorem LoopClass.ext {x : X} {a b : LoopClass x} (h : a.value=b.value) : a=b := by
  cases a; cases b; cases h; rfl

instance (x : X) : Group (LoopClass x) where
  mul a b := ⟨a.value.trans b.value⟩
  one := ⟨Path.Homotopic.Quotient.refl x⟩
  inv a := ⟨a.value.symm⟩
  mul_assoc a b c := LoopClass.ext (Path.Homotopic.Quotient.trans_assoc _ _ _)
  one_mul a := LoopClass.ext (Path.Homotopic.Quotient.refl_trans _)
  mul_one a := LoopClass.ext (Path.Homotopic.Quotient.trans_refl _)
  inv_mul_cancel a := LoopClass.ext (Path.Homotopic.Quotient.symm_trans _)

@[simp] theorem LoopClass.mul_value {x : X} (a b : LoopClass x) : (a*b).value=a.value.trans b.value := rfl
@[simp] theorem LoopClass.inv_value {x : X} (a : LoopClass x) : a⁻¹.value=a.value.symm := rfl
@[simp] theorem LoopClass.one_value (x : X) : (1 : LoopClass x).value=Path.Homotopic.Quotient.refl x := rfl

private theorem double_reverse {x y : X} (p : Q x y) : p.symm.symm=p := by
  induction p using Path.Homotopic.Quotient.ind with
  | mk p => change Path.Homotopic.Quotient.mk p.symm.symm=Path.Homotopic.Quotient.mk p; rw [Path.symm_symm]

def classOf {x : X} (p : Path x x) : LoopClass x := ⟨Path.Homotopic.Quotient.mk p⟩

@[simp] theorem classOf_refl (x : X) : classOf (Path.refl x)=1 := rfl
@[simp] theorem classOf_trans {x : X} (p q : Path x x) : classOf (p.trans q)=classOf p*classOf q := rfl
@[simp] theorem classOf_symm {x : X} (p : Path x x) : classOf p.symm=(classOf p)⁻¹ := rfl

theorem classOf_eq_iff {x : X} {p q : Path x x} : classOf p=classOf q ↔ p.Homotopic q := by
  constructor
  · intro h
    exact Path.Homotopic.Quotient.eq.mp (congrArg LoopClass.value h)
  · intro h
    exact LoopClass.ext (Path.Homotopic.Quotient.eq.mpr h)

private theorem cancel_reverse {x y z : X} (p : Q x y) (q : Q y z) :
    p.symm.trans (p.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.symm_trans,Path.Homotopic.Quotient.refl_trans]

private theorem cancel_forward {x y z : X} (p : Q x y) (q : Q x z) :
    p.trans (p.symm.trans q)=q := by
  rw [← Path.Homotopic.Quotient.trans_assoc,Path.Homotopic.Quotient.trans_symm,Path.Homotopic.Quotient.refl_trans]

private theorem reverse_trans {x y z : X} (p : Q x y) (q : Q y z) :
    (p.trans q).symm=q.symm.trans p.symm := by
  have h : (p.trans q).trans (q.symm.trans p.symm)=Path.Homotopic.Quotient.refl x := by
    rw [Path.Homotopic.Quotient.trans_assoc,cancel_forward,Path.Homotopic.Quotient.trans_symm]
  have hh := congrArg (fun r : Q x x => (p.trans q).symm.trans r) h
  simpa only [cancel_reverse,Path.Homotopic.Quotient.trans_refl] using hh.symm

variable (D : Graph V E X) {base : X} (stem : ∀ v,Path base (D.point v))

def based {v z : V} (p : Path (D.point v) (D.point z)) : LoopClass base :=
  classOf (((stem v).trans p).trans (stem z).symm)

@[simp] theorem based_refl (v : V) : based D stem (Path.refl (D.point v))=1 := by
  apply LoopClass.ext
  simp only [based,classOf,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.mk_symm,Path.Homotopic.Quotient.trans_refl,Path.Homotopic.Quotient.trans_symm]
  rfl

theorem based_trans {u v z : V} (p : Path (D.point u) (D.point v)) (q : Path (D.point v) (D.point z)) :
    based D stem (p.trans q)=based D stem p*based D stem q := by
  apply LoopClass.ext
  simp only [based,classOf,LoopClass.mul_value,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,cancel_reverse]

theorem based_symm {v z : V} (p : Path (D.point v) (D.point z)) :
    based D stem p.symm=(based D stem p)⁻¹ := by
  apply LoopClass.ext
  change ((Path.Homotopic.Quotient.mk (stem z)).trans (Path.Homotopic.Quotient.mk p).symm).trans
    (Path.Homotopic.Quotient.mk (stem v)).symm =
    (((Path.Homotopic.Quotient.mk (stem v)).trans (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (stem z)).symm).symm
  simp only [reverse_trans,double_reverse,Path.Homotopic.Quotient.trans_assoc]

theorem based_injective {v z : V} {p q : Path (D.point v) (D.point z)}
    (h : based D stem p=based D stem q) : p.Homotopic q := by
  have hh := congrArg LoopClass.value h
  have he := congrArg (fun r : Q base base => (Path.Homotopic.Quotient.mk (stem v)).symm.trans
    (r.trans (Path.Homotopic.Quotient.mk (stem z)))) hh
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [based,classOf,Path.Homotopic.Quotient.mk_trans,Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc,cancel_reverse,Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl] using he

def edgeClass (e : E) : LoopClass base := based D stem (D.edge e)

def evalWord (w : Word E) : LoopClass base := (FreeGroup.lift (edgeClass D stem)) (FreeGroup.mk w)

@[simp] theorem evalWord_nil : evalWord D stem []=1 := by simp [evalWord,FreeGroup.lift_mk]

theorem evalWord_cons (a : Letter E) (w : Word E) :
    evalWord D stem (a::w)=(if a.2 then edgeClass D stem a.1 else (edgeClass D stem a.1)⁻¹)*evalWord D stem w := by
  rcases a with ⟨e,b⟩
  cases b <;> simp [evalWord,FreeGroup.lift_mk]

theorem oriented_class (a : Letter E) :
    based D stem (oriented D a)=if a.2 then edgeClass D stem a.1 else (edgeClass D stem a.1)⁻¹ := by
  rcases a with ⟨e,b⟩
  cases b
  · exact based_symm D stem (D.edge e)
  · rfl

/-- The exact endpoint chain converts a finite free word to an actual path
class. The stems merely conjugate endpoints and do not add relators. -/
theorem realize_class (v : V) (w : Word E) (h : valid D v w=true) :
    based D stem (realize D v w h)=evalWord D stem w := by
  induction w generalizing v with
  | nil => exact based_refl D stem v
  | cons a w ih =>
    have hv : v=start D a := by
      have hh := (Bool.and_eq_true _ _).mp h |>.1
      exact of_decide_eq_true hh
    subst v
    change based D stem ((oriented D a).trans (realize D (stop D a) w _))=_
    rw [based_trans,oriented_class,ih,evalWord_cons]

theorem path_class (v z : V) (w : Word E) (h : checked D v z w=true) :
    based D stem (path D v z w h)=evalWord D stem w := by
  have hz : finish D v w=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
  subst z
  exact realize_class D stem v w _

include stem in
/-- Equal words in the FREE group give endpoint-fixed homotopies, with no
assumption that the graph injects into X. Taking X to be a carrier subtype
keeps every point of the homotopy in that exact original carrier. -/
theorem paths_homotopic_of_free_eq (v z : V) (a b : Word E)
    (ha : checked D v z a=true) (hb : checked D v z b=true)
    (he : FreeGroup.mk a=FreeGroup.mk b) :
    (path D v z a ha).Homotopic (path D v z b hb) := by
  apply based_injective D stem
  rw [path_class,path_class]
  exact congrArg (FreeGroup.lift (edgeClass D stem)) he

include stem in
theorem closed_word_null_of_reduce [DecidableEq E] (v : V) (w : Word E)
    (h : checked D v v w=true) (hred : FreeGroup.reduce w=[]) :
    (path D v v w h).Homotopic (Path.refl (D.point v)) := by
  have hz : checked D v v []=true := by simp [checked,valid,finish]
  have he : FreeGroup.mk w=FreeGroup.mk ([] : Word E) := by
    rw [← FreeGroup.reduce.self,hred]
  exact paths_homotopic_of_free_eq D stem v v w [] h hz he

include stem in
theorem append_path_homotopy (v z q : V) (a b : Word E)
    (ha : checked D v z a=true) (hb : checked D z q b=true)
    (hab : checked D v q (a++b)=true) :
    (path D v q (a++b) hab).Homotopic ((path D v z a ha).trans (path D z q b hb)) := by
  apply based_injective D stem
  rw [path_class,based_trans,path_class,path_class]
  unfold evalWord
  rw [← FreeGroup.mul_mk,map_mul]

include stem in
theorem inverse_path_homotopy (v z : V) (a : Word E)
    (ha : checked D v z a=true) (hi : checked D z v (FreeGroup.invRev a)=true) :
    (path D z v (FreeGroup.invRev a) hi).Homotopic (path D v z a ha).symm := by
  apply based_injective D stem
  rw [path_class,based_symm,path_class]
  unfold evalWord
  rw [← FreeGroup.inv_mk,map_inv]

end RauzyN4.PathWords
