import RauzyN4.BinaryCarryCertificate
import RauzyN4.Coverage

noncomputable section
open Set
namespace RauzyN4
set_option maxHeartbeats 3000000

theorem intCarry_mem_binary (q : Z4) (d e : Digits)
    (hq : q ∈ binaryCarries) (hb : ∀ n j,|intCarry q d e n j| ≤ 4) (n : ℕ) :
    intCarry q d e n ∈ binaryCarries := by
  induction n with
  | zero => exact hq
  | succ n ih =>
    obtain ⟨i,hi⟩ := signedStep_digits (intCarry q d e n) (d n) (e n)
    have hs := intCarry_survives_at q d e hb (n+1)
    rw [intCarry,hi] at hs ⊢
    exact binary_live_successor ih i hs

theorem actual_binary_carry_mem {q : Z4} {d e : Digits} (hq : q ∈ binaryCarries)
    (h : originalCode e-originalCode d=P (latticeVec q)) (n : ℕ) :
    intCarry q d e n ∈ binaryCarries :=
  intCarry_mem_binary q d e hq (intCarry_finite_bound (binaryCarries_expansion hq) h) n

def proj (q : Z4) : R4 := P (latticeVec q)
@[simp] theorem proj_zero : proj 0=0 := by simp [proj]
theorem proj_add (q r : Z4) : proj (q+r)=proj q+proj r := by rw [proj,latticeVec_add,P_add]; rfl
theorem proj_sub (q r : Z4) : proj (q-r)=proj q-proj r := by rw [proj,latticeVec_sub,P_sub]; rfl

theorem proj_integerM (q : Z4) : proj (integerM q)=H (proj q) := by
  simp only [proj,latticeVec_integerM,H_P]
  rfl

def intE0 : Z4 := ![1,0,0,0]
@[simp] theorem proj_intE0 : proj intE0=v := by
  have he : latticeVec intE0=e0 := by ext i; fin_cases i <;> norm_num [latticeVec,intE0,e0]
  rw [proj,he]; rfl

def shiftedSet (q : Z4) : Set R4 := {x | x-proj q ∈ originalTile}

theorem shiftedSet_isClosed (q : Z4) : IsClosed (shiftedSet q) :=
  originalTile_isClosed.preimage (continuous_id.sub continuous_const)

@[simp] theorem shiftedSet_zero : shiftedSet 0=originalTile := by ext x; simp [shiftedSet]

def chosenCode (x : R4) : Digits := by
  classical
  exact if h : x ∈ originalTile then Classical.choose h else fun _ => false

theorem chosenCode_value {x : R4} (hx : x ∈ originalTile) : originalCode (chosenCode x)=x := by
  simp only [chosenCode,dif_pos hx]
  exact (Classical.choose_spec hx).2

theorem chosenCode_admissible {x : R4} (hx : x ∈ originalTile) : Admissible (chosenCode x) := by
  simp only [chosenCode,dif_pos hx]
  exact (Classical.choose_spec hx).1

end RauzyN4
