import RauzyN4.OriginalStoppingPortalPaths

/-! Exact integral coordinates for the frozen R148 carry certificates.

The frozen companion coordinates are NOT the project's original coordinates.
The difference transform below conjugates the two recurrences exactly.  Only
after this change of coordinates may a frozen carry be interpreted by `proj`.
This file asserts no automaton soundness or interior-portal existence. -/
noncomputable section
open Set
namespace RauzyN4.R148CarryCoordinates
set_option autoImplicit false
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

def toNative (q : Z4) : Z4 := ![q 0,q 1-q 0,q 2-q 1,q 3-q 2]
def toArchive (q : Z4) : Z4 :=
  ![q 0,q 0+q 1,q 0+q 1+q 2,q 0+q 1+q 2+q 3]

@[simp] theorem toNative_toArchive (q : Z4) : toNative (toArchive q)=q := by
  ext i
  fin_cases i <;> simp [toNative,toArchive] <;> ring

@[simp] theorem toArchive_toNative (q : Z4) : toArchive (toNative q)=q := by
  ext i
  fin_cases i <;> simp [toNative,toArchive] <;> ring

theorem toNative_injective : Function.Injective toNative := by
  intro q r h
  simpa using congrArg toArchive h

@[simp] theorem toNative_zero : toNative 0=0 := by ext i; fin_cases i <;> simp [toNative]

theorem toNative_add (q r : Z4) : toNative (q+r)=toNative q+toNative r := by
  ext i
  fin_cases i <;> simp [toNative] <;> ring

theorem toNative_sub (q r : Z4) : toNative (q-r)=toNative q-toNative r := by
  ext i
  fin_cases i <;> simp [toNative] <;> ring

theorem toNative_neg (q : Z4) : toNative (-q) = -toNative q := by
  simpa only [zero_sub, toNative_zero] using toNative_sub 0 q

theorem mass_toNative (q : Z4) : mass (toNative q)=q 3 := by
  simp [mass,toNative]

theorem isA3_toNative_iff (q : Z4) : IsA3 (toNative q) ↔ q 3=0 := by
  simp [IsA3,toNative]

def step (q : Z4) (a b : Bool) : Z4 :=
  ![-q 0+q 1,-q 0+q 2,-q 0+q 3,q 0+(if a then 1 else 0)-(if b then 1 else 0)]

theorem step_toNative (q : Z4) (a b : Bool) :
    toNative (step q a b)=carryNext (toNative q) a b := by
  ext i
  fin_cases i <;> simp [toNative,step,carryNext] <;> ring

def forward (q : Z4) : Z4 := ![q 3,q 0+q 3,q 1+q 3,q 2+q 3]

theorem forward_toNative (q : Z4) :
    toNative (forward q)=integerM (toNative q) := by
  ext i
  fin_cases i <;> simp [forward,toNative,integerM,mass] <;> ring

def wordStep : Z4 → PairWord → Z4
  | q,[] => q
  | q,a::w => wordStep (step q a.1 a.2) w

theorem wordStep_toNative (q : Z4) (w : PairWord) :
    toNative (wordStep q w)=wordCarry (toNative q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
    simp only [wordStep,wordCarry,ih,step_toNative]

/-- A whole finite frozen recurrence is interpreted in the unchanged original
code, with the exact transformed terminal carry. -/
theorem original_prefix_difference (q : Z4) (w : PairWord) (d e : Digits)
    (h : originalCode e-originalCode d=proj (toNative (wordStep q w))) :
    originalCode (prefixRight w e)-originalCode (prefixLeft w d)=proj (toNative q) := by
  apply prefix_difference
  rwa [← wordStep_toNative]

end RauzyN4.R148CarryCoordinates
