import RauzyNonball.GeometryPaths
import RauzyNonball.ArithmeticLinear
import RauzyNonball.ModelCoding
import Mathlib.Analysis.Normed.Operator.Banach

/-! Parent refinement and the exact identification of root descendants with
full standard cylinders. -/

namespace RauzyNonball.Geometry
open Finset Set Function Filter
open scoped BigOperators Topology

variable {n p : ℕ}
noncomputable section

def projectedCorner (n : ℕ) (z : Fin n → ℤ) : Plane n := project n (fun i => (z i:ℝ))

theorem H_surjective (n : ℕ) : Surjective (H n) := by
  exact RauzyNonball.H_surjective n

theorem H_pow_surjective (n k : ℕ) : Surjective (H n ^ k) := by
  induction k with
  | zero => exact fun x => ⟨x,rfl⟩
  | succ k ih => simpa [pow_succ',ContinuousLinearMap.mul_apply] using (H_surjective n).comp ih

theorem H_pow_open (n k : ℕ) : IsOpenMap (H n ^ k) :=
  (H n ^ k).isOpenMap (H_pow_surjective n k)

def prependBit (b : Bool) (a : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | t+1 => a t

def prependWord : List Bool → (ℕ → Bool) → ℕ → Bool
  | [], a => a
  | b::w, a => prependBit b (prependWord w a)

def wordState (z : Fin n → ℤ) : List Bool → Fin n → ℤ
  | [] => z
  | b::w => wordState (carryStep z (bitInt b)) w

def PrefixAllowed (r : ℝ) (z : Fin n → ℤ) : List Bool → Prop
  | [] => InStrip r z
  | b::w => InStrip r z ∧ PrefixAllowed r (carryStep z (bitInt b)) w

theorem pathState_prependBit (z : Fin n → ℤ) (b : Bool) (a : ℕ → Bool) (k : ℕ) :
    pathState z (prependBit b a) (k+1) = pathState (carryStep z (bitInt b)) a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change carryStep (pathState z (prependBit b a) (k+1)) (bitInt (a k)) = _
    rw [ih]; rfl

theorem admissible_prependBit {r : ℝ} (z : Fin n → ℤ) (b : Bool) (a : ℕ → Bool) :
    AdmissibleFrom r z (prependBit b a) ↔ InStrip r z ∧ AdmissibleFrom r (carryStep z (bitInt b)) a := by
  constructor
  · intro h
    exact ⟨h 0,fun k => pathState_prependBit z b a k ▸ h (k+1)⟩
  · rintro ⟨hz,ht⟩ k
    cases k with
    | zero => exact hz
    | succ k => rw [pathState_prependBit]; exact ht k

theorem admissible_prependWord {r : ℝ} (z : Fin n → ℤ) (w : List Bool) (a : ℕ → Bool) :
    AdmissibleFrom r z (prependWord w a) ↔
      PrefixAllowed r z w ∧ AdmissibleFrom r (wordState z w) a := by
  induction w generalizing z with
  | nil => exact ⟨fun h => ⟨h 0,h⟩, And.right⟩
  | cons b w ih => rw [prependWord,admissible_prependBit,ih]; exact and_assoc.symm

theorem prefix_prependWord (w : List Bool) (a : ℕ → Bool) : HasPrefix w (prependWord w a) := by
  induction w with
  | nil => exact fun i => Fin.elim0 i
  | cons b w ih =>
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · exact ih j

theorem prefix_decompose {w : List Bool} {a : ℕ → Bool} (h : HasPrefix w a) :
    ∃ b : ℕ → Bool, a = prependWord w b := by
  induction w generalizing a with
  | nil => exact ⟨a,rfl⟩
  | cons c w ih =>
    obtain ⟨b,hb⟩ := ih (a := fun t => a (t+1)) (fun i => h i.succ)
    refine ⟨b,funext fun t => ?_⟩
    cases t with
    | zero => exact h 0
    | succ t => exact congrFun hb t

theorem projected_carryStep (n : ℕ) (z : Fin n → ℤ) (d : ℤ) :
    H n (projectedCorner n (carryStep z d)) = projectedCorner n z + (d:ℝ) • digitPoint n := by
  unfold projectedCorner digitPoint
  rw [H_project,← map_smul,← map_add]
  apply congrArg (project n)
  rw [← intCast_companion,companion_carryStep]
  funext i
  simp [unitVec]

theorem address_prependBit (hn : 0 < n) (b : Bool) (a : ℕ → Bool) :
    address n (prependBit b a) = (bitInt b:ℝ) • digitPoint n + H n (address n a) := by
  rw [address_split hn _ 1]
  cases b <;> simp [digitTerm,bitInt,prependBit,Nat.one_add]

theorem projected_prependWord (hn : 0 < n) (z : Fin n → ℤ) (w : List Bool) (a : ℕ → Bool) :
    projectedCorner n z + address n (prependWord w a) =
      (H n ^ w.length) (projectedCorner n (wordState z w) + address n a) := by
  induction w generalizing z with
  | nil => simp [prependWord,wordState]
  | cons b w ih =>
    rw [prependWord,address_prependBit hn,← add_assoc,← projected_carryStep,
      ← map_add,ih,List.length_cons,pow_succ',ContinuousLinearMap.mul_apply,wordState]

/-- At any admissible finite path, the image of the entire endpoint tile under
the corresponding power is precisely the restricted stream image. -/
theorem image_pathTile_at_prefix (hn : 0 < n) (z : Fin n → ℤ) (w : List Bool)
    (ha : PrefixAllowed (rho n) z w) :
    (H n ^ w.length) '' pathTile n (wordState z w) =
      (fun a => projectedCorner n z + address n a) '' {a | AdmissibleFrom (rho n) z a ∧ HasPrefix w a} := by
  ext x
  constructor
  · rintro ⟨_,⟨a,had,rfl⟩,rfl⟩
    exact ⟨prependWord w a,⟨(admissible_prependWord z w a).mpr ⟨ha,had⟩,prefix_prependWord w a⟩,
      projected_prependWord hn z w a⟩
  · rintro ⟨a,⟨had,hpref⟩,rfl⟩
    obtain ⟨b,rfl⟩ := prefix_decompose hpref
    exact ⟨_,⟨b,((admissible_prependWord z w b).mp had).2,rfl⟩,(projected_prependWord hn z w b).symm⟩

theorem cylinder_eq_pathTile (p : ℕ) (w : List Bool)
    (ha : PrefixAllowed (rho (p+1)) (0 : Fin (p+1) → ℤ) w) :
    cylinder (p+1) w = (H (p+1) ^ w.length) '' pathTile (p+1) (wordState 0 w) := by
  rw [image_pathTile_at_prefix (Nat.succ_pos p) 0 w ha]
  have hz : project (p+1) (fun _ : Fin (p+1) => (0:ℝ)) = 0 := map_zero _
  simp [cylinder,projectedCorner,admissible_standard_iff_legal,hz]

theorem zero_tail_admissible {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hroot : partialWeight r (p+1) = 1) {z : Fin (p+1) → ℤ} (hz : InStrip r z) :
    AdmissibleFrom r z (fun _ => false) := by
  intro t; induction t with
  | zero => exact hz
  | succ t ih =>
    rw [InStrip,pathState,height_carryStep hroot]
    simp only [bitInt,Bool.false_eq_true,if_false,Int.cast_zero,add_zero]
    exact ⟨mul_nonneg hr.le ih.1,(mul_le_of_le_one_left ih.1 hr').trans_lt ih.2⟩

theorem projectedCorner_mem_pathTile {p : ℕ} (hp : 0 < p) {z : Fin (p+1) → ℤ}
    (hz : InStrip (rho (p+1)) z) : projectedCorner (p+1) z ∈ pathTile (p+1) z :=
  ⟨fun _ => false, zero_tail_admissible (rho_spec (Nat.succ_pos p)).1 (rho_lt_one (by omega)).le
    (standard_root (Nat.succ_pos p)) hz,by simp [projectedCorner,address,digitTerm]⟩

theorem H_image_pathTile_parent {p : ℕ} {z : Fin (p+1) → ℤ} (hz : InStrip (rho (p+1)) z) :
    H (p+1) '' pathTile (p+1) z ⊆ pathTile (p+1) (parent (rho (p+1)) z) := by
  let r := rho (p+1)
  let b := decide (parentDigit r z = 1)
  have hd : bitInt b = parentDigit r z := by
    have hb := parentDigit_bounds (half_lt_rho (Nat.succ_pos p)) hz
    change 0 ≤ parentDigit r z ∧ parentDigit r z ≤ 1 at hb
    by_cases h : parentDigit r z = 1 <;> simp [b,bitInt,h] <;> omega
  have he : carryStep (parent r z) (bitInt b) = z := by rw [hd,parent_carry]
  rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
  refine ⟨prependBit b a,(admissible_prependBit _ _ _).mpr
    ⟨parent_mem_strip (rho_spec (Nat.succ_pos p)).1.ne' (standard_root (Nat.succ_pos p)) _,by rw [he]; exact ha⟩,?_⟩
  change projectedCorner (p+1) (parent r z) + address (p+1) (prependBit b a) =
    H (p+1) (projectedCorner (p+1) z + address (p+1) a)
  have hh := projected_prependWord (Nat.succ_pos p) (parent r z) [b] a
  simpa only [prependWord,wordState,he,List.length_singleton,pow_one] using hh

theorem iterate_image_pathTile_parent {p : ℕ} {z : Fin (p+1) → ℤ} (hz : InStrip (rho (p+1)) z)
    (k : ℕ) : (H (p+1)^k) '' pathTile (p+1) z ⊆ pathTile (p+1) ((parent (rho (p+1)))^[k] z) := by
  induction k generalizing z with
  | zero => simpa
  | succ k ih =>
    rintro _ ⟨y,hy,rfl⟩
    rw [pow_succ,ContinuousLinearMap.mul_apply,Function.iterate_succ_apply]
    exact ih (parent_mem_strip (rho_spec (Nat.succ_pos p)).1.ne' (standard_root (Nat.succ_pos p)) _)
      ⟨_,H_image_pathTile_parent hz ⟨y,hy,rfl⟩,rfl⟩

theorem continuous_pathState (z : Fin n → ℤ) (k : ℕ) :
    Continuous (fun a : ℕ → Bool => pathState z a k) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    exact (continuous_of_discreteTopology (f := fun t : (Fin n → ℤ) × Bool =>
      carryStep t.1 (bitInt t.2))).comp (ih.prodMk (continuous_apply k))

theorem isClosed_admissible (r : ℝ) (z : Fin n → ℤ) :
    IsClosed {a | AdmissibleFrom r z a} := by
  unfold AdmissibleFrom
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun k => (isClosed_discrete {w | InStrip r w}).preimage (continuous_pathState z k)

theorem isCompact_pathTile (hn : 0 < n) (z : Fin n → ℤ) : IsCompact (pathTile n z) :=
  (isClosed_admissible _ _).isCompact.image (continuous_const.add (continuous_address hn))

#print axioms H_pow_open
#print axioms cylinder_eq_pathTile
#print axioms iterate_image_pathTile_parent
#print axioms isCompact_pathTile
end
end RauzyNonball.Geometry
