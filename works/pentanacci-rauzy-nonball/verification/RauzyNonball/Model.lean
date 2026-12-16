import RauzyNonball.Arithmetic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-! The standard n-bonacci quotient, full address set, and ordinary Euclidean ball. -/

namespace RauzyNonball
open Finset Set
open scoped BigOperators Topology

noncomputable section

/-- The reciprocal root equation in the normalized right-eigenvector coordinates. -/
def rootSum (n : ℕ) (r : ℝ) : ℝ := ∑ i : Fin n, r ^ (i.val+1)

@[simp] theorem rootSum_zero (n : ℕ) : rootSum n 0 = 0 := by simp [rootSum]
@[simp] theorem rootSum_one (n : ℕ) : rootSum n 1 = n := by simp [rootSum]

theorem rootSum_strictMonoOn {n : ℕ} (hn : 0 < n) :
    StrictMonoOn (rootSum n) (Ici 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  intro a ha b _ hab
  exact Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    fun i _ => pow_lt_pow_left₀ hab ha (by omega : i.val + 1 ≠ 0)

theorem existsUnique_reciprocalRoot {n : ℕ} (hn : 0 < n) :
    ∃! r : ℝ, 0 < r ∧ rootSum n r = 1 := by
  have hc : Continuous (rootSum n) := by unfold rootSum; fun_prop
  have hm : (1 : ℝ) ∈ Icc (rootSum n 0) (rootSum n 1) := by
    simp only [rootSum_zero, rootSum_one, Set.mem_Icc]
    exact ⟨by norm_num, by exact_mod_cast hn⟩
  obtain ⟨r, hr, he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 1) hc.continuousOn hm
  have hr' : 0 < r := lt_of_le_of_ne hr.1 fun h => by subst r; simp at he
  exact ⟨r, ⟨hr', he⟩, fun s hs => (rootSum_strictMonoOn hn).injOn hs.1.le hr'.le
    (hs.2.trans he.symm)⟩

def rho (n : ℕ) : ℝ :=
  if hn : 0 < n then (existsUnique_reciprocalRoot hn).exists.choose else 0

theorem rho_spec {n : ℕ} (hn : 0 < n) : 0 < rho n ∧ rootSum n (rho n) = 1 := by
  simpa [rho, hn] using (existsUnique_reciprocalRoot hn).exists.choose_spec

theorem rho_lt_one {n : ℕ} (hn : 2 ≤ n) : rho n < 1 := by
  have hp := rho_spec (n := n) (by omega)
  by_contra! h
  have hs := (rootSum_strictMonoOn (n := n) (by omega)).monotoneOn
    (show (1:ℝ) ∈ Set.Ici (0:ℝ) by norm_num) hp.1.le h
  rw [hp.2, rootSum_one] at hs
  exact (show (1:ℝ) < n by exact_mod_cast (show 1 < n by omega)).not_ge hs

def beta (n : ℕ) : ℝ := (rho n)⁻¹

def perronVector (n : ℕ) (i : Fin n) : ℝ := rho n ^ (i.val+1)

theorem perronVector_pos {n : ℕ} (i : Fin n) : 0 < perronVector n i :=
  pow_pos (rho_spec (Nat.zero_lt_of_lt i.isLt)).1 _

theorem sum_perronVector {n : ℕ} (hn : 0 < n) : ∑ i, perronVector n i = 1 :=
  (rho_spec hn).2

theorem companion_perronVector (n : ℕ) :
    companion (perronVector n) = beta n • perronVector n := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    have hr := (rho_spec (n := k+1) (by omega)).1.ne'
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [companion_zero, sum_perronVector (Nat.succ_pos k)]
      simp [beta, perronVector, hr]
    · simp only [companion_succ, Pi.smul_apply, smul_eq_mul, beta, perronVector,
        Fin.val_castSucc, Fin.val_succ]
      rw [pow_succ (rho _) (j.val+1)]
      field_simp

/-- The sum-zero complementary plane carries the subspace topology of the finite product. -/
def sumZero (n : ℕ) : Submodule ℝ (Fin n → ℝ) where
  carrier := {x | ∑ i, x i = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy; change ∑ i, (x i + y i) = 0
                 rw [Finset.sum_add_distrib, hx, hy, add_zero]
  smul_mem' := by intro r x hx; change ∑ i, r * x i = 0; rw [← Finset.mul_sum, hx, mul_zero]

abbrev Plane (n : ℕ) := ↥(sumZero n)

theorem plane_sum {n : ℕ} (x : Plane n) : ∑ i, x.val i = 0 := x.property

def companionCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := companion
      map_add' := by
        intro x y; cases n with
        | zero => exact Subsingleton.elim _ _
        | succ k =>
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.sum_add_distrib]
      map_smul' := by
        intro r x; cases n with
        | zero => exact Subsingleton.elim _ _
        | succ k =>
          funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp [Finset.mul_sum] }

@[simp] theorem companionCLM_apply (n : ℕ) (x : Fin n → ℝ) : companionCLM n x = companion x := rfl

/-- Projection along the right Perron eigenline, normalized by the sum of its entries. -/
def project (n : ℕ) : (Fin n → ℝ) →L[ℝ] Plane n :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => ⟨x - (∑ i, x i) • perronVector n, by
        change ∑ i, (x i - (∑ j, x j) * perronVector n i) = 0
        cases n with
        | zero => simp
        | succ k => rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_perronVector (Nat.succ_pos k)]
                    ring⟩
      map_add' := by intro x y; apply Subtype.ext; ext i; simp [Finset.sum_add_distrib]; ring
      map_smul' := by intro r x; apply Subtype.ext; ext i; simp [← Finset.mul_sum]; ring }

@[simp] theorem project_val (n : ℕ) (x : Fin n → ℝ) :
    (project n x).val = x - (∑ i, x i) • perronVector n := rfl

@[simp] theorem project_plane {n : ℕ} (x : Plane n) : project n x.val = x := by
  apply Subtype.ext; simp [plane_sum]

@[simp] theorem project_perronVector (n : ℕ) : project n (perronVector n) = 0 := by
  apply Subtype.ext
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ k => simp [sum_perronVector (Nat.succ_pos k)]

def H (n : ℕ) : Plane n →L[ℝ] Plane n :=
  (project n).comp ((companionCLM n).comp (sumZero n).subtypeL)

theorem H_apply {n : ℕ} (x : Plane n) : H n x = project n (companion x.val) := rfl

theorem H_project (n : ℕ) (x : Fin n → ℝ) :
    H n (project n x) = project n (companion x) := by
  change project n (companionCLM n (project n x).val) = _
  rw [project_val, map_sub, map_smul]
  simp only [companionCLM_apply, companion_perronVector, map_sub, map_smul,
    project_perronVector, smul_zero, sub_zero]

def digitPoint (n : ℕ) : Plane n := project n unitVec

/-- Every block of length n contains a zero, including every block crossing a prefix boundary. -/
def Legal (n : ℕ) (a : ℕ → Bool) : Prop := ∀ k, ∃ i : Fin n, a (k+i.val) = false

def digitTerm (n : ℕ) (a : ℕ → Bool) (j : ℕ) : Plane n :=
  if a j then (H n ^ j) (digitPoint n) else 0

def address (n : ℕ) (a : ℕ → Bool) : Plane n := ∑' j, digitTerm n a j

def fullTile (n : ℕ) : Set (Plane n) := address n '' {a | Legal n a}

def HasPrefix (w : List Bool) (a : ℕ → Bool) : Prop :=
  ∀ i : Fin w.length, a i.val = w[i.val]

def cylinder (n : ℕ) (w : List Bool) : Set (Plane n) :=
  address n '' {a | Legal n a ∧ HasPrefix w a}

def closedBallTarget (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n-1))) := Metric.closedBall 0 1

theorem cylinder_subset_fullTile (n : ℕ) (w : List Bool) : cylinder n w ⊆ fullTile n :=
  Set.image_mono fun _ h => h.1

@[simp] theorem cylinder_nil (n : ℕ) : cylinder n [] = fullTile n := by
  simp [cylinder, fullTile, HasPrefix]

#print axioms existsUnique_reciprocalRoot
#print axioms rho_lt_one
#print axioms companion_perronVector
#print axioms H_project
#print axioms cylinder_subset_fullTile
end
end RauzyNonball
