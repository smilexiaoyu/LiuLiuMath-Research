import Mathlib

/-! Sound finite NONCOMMUTATIVE relator elimination. Computation verifies an
explicit trace; a kernel theorem proves that every evaluation in ANY group
satisfying the ORIGINAL relators kills the specified targets. No matrix rank,
abelianization, native_decide, or assumed geometric nullhomotopy is used. -/
noncomputable section
namespace RauzyN4.Relator
set_option maxHeartbeats 3000000
abbrev Word := List (ℕ × Bool)

def eval {G : Type*} [Group G] (v : ℕ → G) (w : Word) : G :=
  (FreeGroup.lift v) (FreeGroup.mk w)

@[simp] theorem eval_nil {G : Type*} [Group G] (v : ℕ → G) : eval v []=1 := by
  simp [eval,FreeGroup.lift_mk]

@[simp] theorem eval_append {G : Type*} [Group G] (v : ℕ → G) (a b : Word) :
    eval v (a++b)=eval v a*eval v b := by
  simp only [eval,← FreeGroup.mul_mk,map_mul]

@[simp] theorem eval_singleton {G : Type*} [Group G] (v : ℕ → G) (g : ℕ) (s : Bool) :
    eval v [(g,s)]=(if s then v g else (v g)⁻¹) := by
  cases s <;> simp [eval,FreeGroup.lift_mk]

@[simp] theorem eval_inverse {G : Type*} [Group G] (v : ℕ → G) (a : Word) :
    eval v (FreeGroup.invRev a)=(eval v a)⁻¹ := by
  simp only [eval,← FreeGroup.inv_mk,map_inv]

@[simp] theorem eval_reduce {G : Type*} [Group G] (v : ℕ → G) (a : Word) :
    eval v (FreeGroup.reduce a)=eval v a := by
  unfold eval
  rw [FreeGroup.reduce.self]

def substLetter (g : ℕ) (r : Word) (a : ℕ × Bool) : Word :=
  if a.1=g then if a.2 then r else FreeGroup.invRev r else [a]

def subst (g : ℕ) (r w : Word) : Word := FreeGroup.reduce (w.flatMap (substLetter g r))

theorem eval_subst {G : Type*} [Group G] (v : ℕ → G) (g : ℕ) (r w : Word)
    (h : v g=eval v r) : eval v (subst g r w)=eval v w := by
  unfold subst
  rw [eval_reduce]
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.flatMap_cons,eval_append,ih]
    have ha : eval v (substLetter g r a)=eval v [a] := by
      unfold substLetter
      by_cases he : a.1=g
      · rw [if_pos he]
        have hsingle : eval v [a]=(if a.2 then v a.1 else (v a.1)⁻¹) := eval_singleton v a.1 a.2
        rw [hsingle]
        cases hs : a.2 <;> simp [hs,he,h]
      · rw [if_neg he]
    rw [ha]
    change eval v [a]*eval v w=eval v ([a]++w)
    rw [eval_append]

structure Step where
  relator : ℕ
  generator : ℕ
  sign : Bool
  before : Word
  after : Word
  deriving DecidableEq

def equation (s : Step) : Word := s.before++[(s.generator,s.sign)]++s.after

def replacement (s : Step) : Word := FreeGroup.reduce
  (if s.sign then FreeGroup.invRev s.before++FreeGroup.invRev s.after else s.after++s.before)

def valid (rels : List Word) (s : Step) : Bool :=
  decide (rels[s.relator]?=some (equation s)) &&
  s.before.all (fun a => a.1 != s.generator) && s.after.all (fun a => a.1 != s.generator)

theorem replacement_sound {G : Type*} [Group G] (v : ℕ → G) (s : Step)
    (hs : eval v (equation s)=1) : v s.generator=eval v (replacement s) := by
  unfold equation at hs
  simp only [eval_append,eval_singleton] at hs
  unfold replacement
  rw [eval_reduce]
  cases he : s.sign
  · simp only [he,Bool.false_eq_true,ite_false] at hs ⊢
    rw [eval_append]
    have hh : (v s.generator)⁻¹=(eval v s.before)⁻¹*(eval v s.after)⁻¹ := by
      calc
        (v s.generator)⁻¹ = (eval v s.before)⁻¹*
            (eval v s.before*(v s.generator)⁻¹*eval v s.after)*(eval v s.after)⁻¹ := by group
        _ = (eval v s.before)⁻¹*(eval v s.after)⁻¹ := by rw [hs]; group
    have hi := congrArg Inv.inv hh
    simpa using hi
  · simp only [he,ite_true] at hs ⊢
    rw [eval_append,eval_inverse,eval_inverse]
    calc
      v s.generator = (eval v s.before)⁻¹*
          (eval v s.before*v s.generator*eval v s.after)*(eval v s.after)⁻¹ := by group
      _ = (eval v s.before)⁻¹*(eval v s.after)⁻¹ := by rw [hs]; group

def applyStep (s : Step) (ws : List Word) : List Word := ws.map (subst s.generator (replacement s))

def check : List Word → List Word → List Step → Bool
  | rels,targets,[] => targets.all (fun w => w == []) && rels.all (fun w => w == [])
  | rels,targets,s::ss => valid rels s && check (applyStep s rels) (applyStep s targets) ss

/-- Universal semantic soundness. The input hrels refers ONLY to the initial
relators. Every intermediate mixed relation is derived rather than assumed. -/
theorem check_sound {G : Type*} [Group G] (v : ℕ → G) (rels targets : List Word)
    (steps : List Step) (hc : check rels targets steps=true)
    (hrels : ∀ w ∈ rels,eval v w=1) : ∀ w ∈ targets,eval v w=1 := by
  induction steps generalizing rels targets with
  | nil =>
    have ht := (Bool.and_eq_true _ _).mp hc |>.1
    intro w hw
    have he := List.all_eq_true.mp ht w hw
    have he' : w=[] := by simpa using he
    rw [he',eval_nil]
  | cons s ss ih =>
    have hs := (Bool.and_eq_true _ _).mp hc
    have hv := (Bool.and_eq_true _ _).mp hs.1
    have heq : rels[s.relator]?=some (equation s) := by
      have h := (Bool.and_eq_true _ _).mp hv.1 |>.1
      simpa only [decide_eq_true_eq] using h
    have hg := replacement_sound v s (hrels (equation s) (List.mem_of_getElem? heq))
    have hnew : ∀ w ∈ applyStep s rels,eval v w=1 := by
      rintro w hw
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
      rw [eval_subst v s.generator (replacement s) u hg]
      exact hrels u hu
    have hout := ih (applyStep s rels) (applyStep s targets) hs.2 hnew
    intro w hw
    have hh := hout (subst s.generator (replacement s) w) (List.mem_map.mpr ⟨w,hw,rfl⟩)
    rwa [eval_subst v s.generator (replacement s) w hg] at hh

def generators (rank : ℕ) : List Word := (List.range rank).map (fun i => [(i+1,true)])

theorem generators_sound {G : Type*} [Group G] (rank : ℕ) (rels : List Word)
    (steps : List Step) (hc : check rels (generators rank) steps=true)
    (v : ℕ → G) (hrels : ∀ w ∈ rels,eval v w=1) : ∀ i : Fin rank,v (i.val+1)=1 := by
  intro i
  have h := check_sound v rels (generators rank) steps hc hrels [(i.val+1,true)]
    (List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩)
  simpa only [eval_singleton,ite_true] using h

/-- A deliberately noncommutative check. The commutator relation alone does
NOT pass as a certificate that both generators vanish. -/
theorem commutator_is_not_triviality_certificate :
    check [[(1,true),(2,true),(1,false),(2,false)]] (generators 2) []=false := by decide

/-- A wrong replacement cannot be supplied: replacement is derived inside
Lean from the exact selected signed occurrence of an original-derived word. -/
theorem inverse_sign_replacement (a b : Word) (g i : ℕ) :
    replacement ⟨i,g,false,a,b⟩=FreeGroup.reduce (b++a) := rfl

structure Certificate where
  rank : ℕ
  relators : List Word
  steps : List Step
  checked : check relators (generators rank) steps=true

/-- A certificate is data PLUS an actual Lean proof that its computation
passed. This field cannot be replaced by an unverified external truth flag. -/
theorem Certificate.trivial (c : Certificate) {G : Type*} [Group G] (v : ℕ → G)
    (h : ∀ w ∈ c.relators,eval v w=1) : ∀ i : Fin c.rank,v (i.val+1)=1 :=
  generators_sound c.rank c.relators c.steps c.checked v h

end RauzyN4.Relator
