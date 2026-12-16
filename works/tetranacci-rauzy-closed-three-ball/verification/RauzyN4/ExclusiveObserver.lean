import RauzyN4.RootLocalTopology

/-! A finite observer excludes every third original lattice tile.
Both original primary addresses and the full infinite tail are retained. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

abbrev PairWord := List (Bool × Bool)

def prefixLeft : PairWord → Digits → Digits
  | [],d => d
  | a::w,d => cons a.1 (prefixLeft w d)
def prefixRight : PairWord → Digits → Digits
  | [],e => e
  | a::w,e => cons a.2 (prefixRight w e)
def wordCarry : Z4 → PairWord → Z4
  | q,[] => q
  | q,a::w => wordCarry (carryNext q a.1 a.2) w

def possibleThird (q : Z4) : Finset Z4 := twentyEightCarries.filter (fun r => r-q ∈ twentyEightCarries)
def observerStep (q : Z4) (R : Finset Z4) (a : Bool × Bool) : Finset Z4 :=
  (R.biUnion (fun r => Finset.univ.image (fun h : Bool => carryNext r h a.2))).filter
    (fun t => t ∈ twentyEightCarries ∧ t-carryNext q a.1 a.2 ∈ twentyEightCarries)
def observe : Z4 → Finset Z4 → PairWord → Finset Z4
  | _,R,[] => R
  | q,R,a::w => observe (carryNext q a.1 a.2) (observerStep q R a) w

theorem carryNext_difference (q r : Z4) (a b h : Bool) :
    carryNext r h b-carryNext q a b=carryNext (r-q) h a := by
  ext i
  fin_cases i <;> simp [carryNext] <;> ring

theorem intCarry_drop_one (q : Z4) (d e : Digits) (n : ℕ) :
    intCarry (carryNext q (d 0) (e 0)) (drop 1 d) (drop 1 e) n=intCarry q d e (n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [intCarry,intCarry,ih]
    simp [drop,Nat.add_comm]

theorem prefix_difference (q : Z4) (w : PairWord) (d e : Digits)
    (h : originalCode e-originalCode d=proj (wordCarry q w)) :
    originalCode (prefixRight w e)-originalCode (prefixLeft w d)=proj q := by
  induction w generalizing q with
  | nil => exact h
  | cons a w ih =>
    have ht := ih (carryNext q a.1 a.2) h
    change originalCode (cons a.2 (prefixRight w e))-originalCode (cons a.1 (prefixLeft w d))=proj q
    rw [code_cons,code_cons]
    have hh := carryNext_projection q a.1 a.2
    have hsub : H (originalCode (prefixRight w e)-originalCode (prefixLeft w d))=
        H (originalCode (prefixRight w e))-H (originalCode (prefixLeft w d)) := by simp [H,M_sub,P_sub]
    have he : H (originalCode (prefixRight w e))-H (originalCode (prefixLeft w d))=
        proj q+((if a.1 then (1:ℝ) else 0)-(if a.2 then 1 else 0)) • v := by
      rw [← hsub,ht]
      exact hh
    rw [sub_smul] at he
    ext i
    have hi := congrFun he i
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul] at hi ⊢
    linarith

theorem observerStep_mem {q r : Z4} {R : Finset Z4} (a : Bool × Bool) (h : Bool)
    (hr : r ∈ R) (h1 : carryNext r h a.2 ∈ twentyEightCarries)
    (h2 : carryNext (r-q) h a.1 ∈ twentyEightCarries) : carryNext r h a.2 ∈ observerStep q R a := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨r,hr,Finset.mem_image.mpr ⟨h,Finset.mem_univ _,rfl⟩⟩,h1,?_⟩
  rwa [carryNext_difference]

theorem observer_sound (w : PairWord) (q r : Z4) (R : Finset Z4) (d e f : Digits)
    (hr : r ∈ R)
    (h1 : ∀ n,intCarry r f (prefixRight w e) n ∈ twentyEightCarries)
    (h2 : ∀ n,intCarry (r-q) f (prefixLeft w d) n ∈ twentyEightCarries) :
    intCarry r f (prefixRight w e) w.length ∈ observe q R w := by
  induction w generalizing q r R f with
  | nil => exact hr
  | cons a w ih =>
    let r' := carryNext r (f 0) a.2
    let q' := carryNext q a.1 a.2
    have hr' : r' ∈ observerStep q R a := observerStep_mem a (f 0) hr (h1 1) (h2 1)
    have hh1 (n : ℕ) : intCarry r' (drop 1 f) (prefixRight w e) n ∈ twentyEightCarries := by
      have ht := intCarry_drop_one r f (prefixRight (a::w) e) n
      simp only [prefixRight,cons_zero,drop_one_cons] at ht
      rw [ht]
      exact h1 (n+1)
    have hh2 (n : ℕ) : intCarry (r'-q') (drop 1 f) (prefixLeft w d) n ∈ twentyEightCarries := by
      dsimp only [r',q']
      rw [carryNext_difference]
      have ht := intCarry_drop_one (r-q) f (prefixLeft (a::w) d) n
      simp only [prefixLeft,cons_zero,drop_one_cons] at ht
      rw [ht]
      exact h2 (n+1)
    have h := ih q' r' (observerStep q R a) (drop 1 f) hr' hh1 hh2
    have ht := intCarry_drop_one r f (prefixRight (a::w) e) w.length
    simp only [prefixRight,cons_zero,drop_one_cons] at ht
    rw [ht] at h
    exact h

end RauzyN4
