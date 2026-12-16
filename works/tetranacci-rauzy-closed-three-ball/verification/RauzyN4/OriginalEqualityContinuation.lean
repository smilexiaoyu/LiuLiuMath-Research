import RauzyN4.BinaryCarry
import RauzyN4.ExclusiveObserver
import RauzyN4.ColouredPairDynamics
import RauzyN4.R148CarryInputVectors

/-! Algebraic soundness for a finite equality-carry continuation.

The finite checker supplies a pair word and a carry path separately.  This
file only states the exact bridge which the checker must instantiate: the
native `intCarry` recurrence controls the two dropped tails, while
`prefix_difference` transports the endpoint equation through the actual
binary address prefixes.  No finite checker table is imported here.
-/
noncomputable section
open Set
namespace RauzyN4.OriginalEqualityContinuation
set_option autoImplicit false
set_option maxHeartbeats 4000000

theorem intCarry_zero_tail_code_eq
    {q : Z4} {d e : Digits} {n : ℕ}
    (hcode : originalCode e-originalCode d=P (latticeVec q))
    (hzero : intCarry q d e n=0) :
    originalCode (drop n e)=originalCode (drop n d) := by
  have htail := intCarry_projection_tail d e hcode n
  have hP : P (latticeVec (intCarry q d e n))=0 := by
    rw [hzero]
    simp
  rw [hP] at htail
  exact sub_eq_zero.mp htail.symm

theorem intCarry_zero_tail_code_eq_of_legal
    {q : Z4} {d e : Digits} {n : ℕ}
    (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode e-originalCode d=P (latticeVec q))
    (hzero : intCarry q d e n=0) :
    Admissible (drop n d) ∧ Admissible (drop n e) ∧
      originalCode (drop n e)=originalCode (drop n d) := by
  exact ⟨admissible_drop hd n, admissible_drop he n,
    intCarry_zero_tail_code_eq hcode hzero⟩

theorem intCarry_run_mem_binary
    {q : Z4} {d e : Digits}
    (hq : q ∈ binaryCarries)
    (hcode : originalCode e-originalCode d=P (latticeVec q)) :
    ∀ k, intCarry q d e k ∈ binaryCarries := by
  intro k
  exact actual_binary_carry_mem hq hcode k

/-- Soundness of an arbitrary bounded native carry path.  There is no
initial code-difference hypothesis: the backwards `H`-orbit forces the
difference at time zero. -/
theorem infinite_carry_code_difference_of_bounded_projection
    (q : ℕ → Z4) (d e : Digits)
    (hstep : ∀ n, q (n+1)=carryNext (q n) (d n) (e n))
    (hbounded : Bornology.IsBounded
      (range (fun n => proj (q n)))) :
    originalCode e-originalCode d=proj (q 0) := by
  let z : ℕ → R4 := fun n =>
    originalCode (drop n e)-originalCode (drop n d)-proj (q n)
  have hzP : ∀ n,z n ∈ stablePlane := fun n =>
    stable_difference
      (stable_difference (originalCode_mem_plane _) (originalCode_mem_plane _))
      (total_P _)
  obtain ⟨M,hM⟩ := hbounded.exists_norm_le
  have hzb : Bornology.IsBounded (range z) := by
    apply (Metric.isBounded_closedBall (x := (0:R4)) (r := 18+M)).subset
    rintro x ⟨n,rfl⟩
    change dist (z n) 0≤18+M
    rw [dist_zero_right]
    exact (norm_sub_le _ _).trans
      (add_le_add (code_difference_norm _ _) (hM _ ⟨n,rfl⟩))
  have hzs : ∀ n,z n=H (z (n+1)) := by
    intro n
    have hq := carryNext_projection (q n) (d n) (e n)
    rw [← hstep n] at hq
    change H (proj (q (n+1))) = proj (q n) +
      ((if d n then (1:ℝ) else 0)-(if e n then (1:ℝ) else 0)) • v at hq
    have heq : proj (q n)=
        (if e n then (1:ℝ) else 0) • v+H (proj (q (n+1)))-
          (if d n then (1:ℝ) else 0) • v := by
      rw [hq,sub_smul]
      abel
    dsimp only [z]
    rw [code_tail_step e n,code_tail_step d n,heq]
    simp only [H,M_sub,P_sub]
    abel
  have hz0 :=
    RauzyN4.Coloured.Kernel.bounded_H_orbit_zero z hzb hzP hzs 0
  have hdrop (t : Digits) : drop 0 t=t := by
    funext k
    simp [drop]
  dsimp only [z] at hz0
  rw [hdrop,hdrop] at hz0
  exact sub_eq_zero.mp hz0

/-- A finite native carry range supplies the bounded-projection hypothesis
without any geometric estimate on the integer coordinates. -/
theorem infinite_carry_code_difference_of_finite_range
    (q : ℕ → Z4) (d e : Digits)
    (hstep : ∀ n, q (n+1)=carryNext (q n) (d n) (e n))
    (hfinite : (range q).Finite) :
    originalCode e-originalCode d=proj (q 0) := by
  apply infinite_carry_code_difference_of_bounded_projection q d e hstep
  have himage : range (fun n => proj (q n))=proj '' range q := by
    ext x
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨q n,⟨n,rfl⟩,rfl⟩
    · rintro ⟨y,⟨n,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
  rw [himage]
  exact (hfinite.image proj).isCompact.isBounded

/-- Finite-state paths are a direct instance of the bounded-projection
theorem.  The state space is abstract so the checker can instantiate it
with its native finite state table without importing a JSON representation. -/
theorem infinite_carry_code_difference_of_finite_state
    {S : Type} [Fintype S] (state : S → Z4) (s : ℕ → S)
    (d e : Digits) (q : ℕ → Z4)
    (hq : ∀ n,q n=state (s n))
    (hstep : ∀ n, q (n+1)=carryNext (q n) (d n) (e n)) :
    originalCode e-originalCode d=proj (q 0) := by
  apply infinite_carry_code_difference_of_finite_range q d e hstep
  have hrange : (range q).Finite := by
    apply (Set.finite_range state).subset
    intro x hx
    obtain ⟨n,rfl⟩ := hx
    exact ⟨s n,(hq n).symm⟩
  exact hrange

/-- A finite pair prefix followed by a real infinite terminal-tail pair has
the exact native initial displacement.  The terminal tail equation is
derived from its bounded infinite carry path, rather than assumed. -/
theorem prefixed_difference_of_bounded_terminal_tail
    (q₀ : Z4) (w : PairWord) (q : ℕ → Z4) (d e : Digits)
    (hstart : q 0=wordCarry q₀ w)
    (hstep : ∀ n, q (n+1)=carryNext (q n) (d n) (e n))
    (hbounded : Bornology.IsBounded
      (range (fun n => proj (q n)))) :
    originalCode (prefixRight w e)-originalCode (prefixLeft w d)=
      P (latticeVec q₀) := by
  have htail :=
    infinite_carry_code_difference_of_bounded_projection q d e hstep hbounded
  apply prefix_difference q₀ w d e
  rw [hstart] at htail
  simpa [proj] using htail

/-- A pair-word endpoint equation transports an exact native carry equation
to the two actual prefixed infinite addresses.  `q` is the carry before the
word and `q'` is the carry after it; the direction of the pair is exactly the
one used by `prefix_difference` (right minus left). -/
theorem prefixed_difference_of_terminal_carry
    (q q' : Z4) (w : PairWord) (d e : Digits)
    (hword : wordCarry q w=q')
    (hcode : originalCode e-originalCode d=P (latticeVec q')) :
    originalCode (prefixRight w e)-originalCode (prefixLeft w d)=
      P (latticeVec q) := by
  apply prefix_difference q w d e
  rw [hword]
  simpa [proj] using hcode

/-- The preceding theorem with its endpoint supplied by the proved integer
carry recurrence.  The finite checker need only prove `hword`, namely that
its concrete pair-word trace is the same native `wordCarry` trace. -/
theorem prefixed_difference_of_intCarry
    {q : Z4} {d e : Digits} (w : PairWord) (n : ℕ)
    (hcode : originalCode e-originalCode d=P (latticeVec q))
    (hword : wordCarry q w=intCarry q d e n) :
    originalCode (prefixRight w (drop n e))-
        originalCode (prefixLeft w (drop n d))=P (latticeVec q) := by
  apply prefixed_difference_of_terminal_carry q (intCarry q d e n) w
    (drop n d) (drop n e) hword
  exact (intCarry_projection_tail d e hcode n).symm

/-- Special terminal form: if the native continuation actually reaches the
zero carry, the pair prefix has exactly the initial projected displacement.
This intentionally retains the initial `q`; equality of the full addresses
requires `q=0`. -/
theorem prefixed_difference_of_intCarry_zero
    {q : Z4} {d e : Digits} (w : PairWord) (n : ℕ)
    (hcode : originalCode e-originalCode d=P (latticeVec q))
    (hword : wordCarry q w=intCarry q d e n)
    (hzero : intCarry q d e n=0) :
    originalCode (prefixRight w (drop n e))-
        originalCode (prefixLeft w (drop n d))=P (latticeVec q) := by
  have hword_zero : wordCarry q w=0 := hword.trans hzero
  have htail :
      originalCode (drop n e)-originalCode (drop n d)=P (latticeVec (0 : Z4)) := by
    have h := intCarry_projection_tail d e hcode n
    rw [hzero] at h
    exact h.symm
  exact prefixed_difference_of_terminal_carry q 0 w
    (drop n d) (drop n e) hword_zero htail

/-- Full equality for the zero-initial, zero-terminal case, with legal input
tails retained as explicit hypotheses.  The two prefixed addresses are the
actual left/right address functions, not a finite symbolic surrogate. -/
theorem prefixed_code_eq_of_intCarry_zero_of_legal
    {d e : Digits} (w : PairWord) (n : ℕ)
    (hd : Admissible d) (he : Admissible e)
    (hcode : originalCode e-originalCode d=P (latticeVec (0 : Z4)))
    (hword : wordCarry 0 w=intCarry 0 d e n)
    (hzero : intCarry 0 d e n=0) :
    Admissible (drop n d) ∧ Admissible (drop n e) ∧
      originalCode (prefixRight w (drop n e))=
        originalCode (prefixLeft w (drop n d)) := by
  have hlegal := intCarry_zero_tail_code_eq_of_legal hd he hcode hzero
  have hdiff := prefixed_difference_of_intCarry_zero w n hcode hword hzero
  have hP : P (latticeVec (0 : Z4))=0 := by simp
  rw [hP] at hdiff
  exact ⟨hlegal.1,hlegal.2.1,sub_eq_zero.mp hdiff⟩

end RauzyN4.OriginalEqualityContinuation
