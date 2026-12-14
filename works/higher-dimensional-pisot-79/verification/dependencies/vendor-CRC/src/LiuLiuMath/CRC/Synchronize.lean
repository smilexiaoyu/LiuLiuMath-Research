import LiuLiuMath.CRC.NativeAPI
import LiuLiuMath.CRC.NineMEFUniversal
import LiuLiuMath.CRC.NineMEFFibres

/-! # A one-block factor intertwining the rules preserves the canonical odometer.
The proof needs only positivity on the target and the two tower axioms.
No assumption about which level cuts survive the factor is needed. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology

variable {A C : Type*} {σ : A → List A} {φ : C → List C} {q : ℕ}
variable (p : C → A) (h : ∀ b, (φ b).map p = σ (p b))
include h in
lemma map_iter (n : ℕ) (b : C) :
    (blockWord φ n b).map p = blockWord σ n (p b) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [blockWord, List.map_flatMap, ih]
    rw [← h b, List.flatMap_map]

def project (h : ∀ b, (φ b).map p = σ (p b)) (x : X φ) : X σ :=
  ⟨fun j => p (x.val j), by
    intro k w hw
    let v := List.ofFn (fun i : Fin w.length => x.val (k+i.val))
    have hv : Spells x.val k v := by
      intro i hi
      simp [v]
    have he : v.map p = w := by
      apply List.ext_getElem
      · simp [v]
      · intro i _ hi
        simpa [v] using hw i hi
    obtain ⟨n,b,u,r,hu⟩ := x.property k v hv
    exact ⟨n,p b,u.map p,r.map p,by rw [← map_iter p h,hu,List.map_append,List.map_append,he]⟩⟩

variable [TopologicalSpace A] [TopologicalSpace C]
variable (B : Tower σ q) (D : Tower φ q)

lemma Tower.at_cut {x : X σ} {n m : ℕ} (le : m ≤ n) (i : ℤ) :
    pos (B.addr (shift (-(pos (B.addr x) n : ℤ) + i * (q^n : ℕ)) x)) m = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (pos_mono _ le).trans ?_
  suffices (pos (B.addr (shift (-(pos (B.addr x) n : ℤ) + i * (q^n : ℕ)) x)) n : ℤ) = 0 by
    omega
  rw [B.step, ← add_assoc, add_neg_cancel, zero_add, Int.mul_emod_left]

lemma Tower.addr_cont (m : ℕ) : Continuous (fun x => (pos (B.addr x) m : ℕ)) := by
  induction m with
  | zero => exact continuous_const
  | succ m ih =>
    simp only [pos]
    exact ih.add (continuous_const.mul
      ((continuous_of_discreteTopology (f := fun i : Fin q => (i.val : ℕ))).comp
        ((continuous_apply m).comp B.cont)))

variable [Finite A] [DiscreteTopology A]
theorem synchronized (hp : Positive σ) (x : X φ) :
    B.addr (project p h x) = D.addr x := by
  let y := project p h x
  have align (m : ℕ) : pos (B.addr y) m = pos (D.addr x) m := by
    let F := fun (t : ℤ) (z : X σ) => (pos (B.addr (shift t z)) m : ℝ)
    have he : Equicontinuous F := by
      intro z U hU
      have H : ∀ᶠ a in 𝓝 z, pos (B.addr a) m = pos (B.addr z) m :=
        (B.addr_cont m).continuousAt.preimage_mem_nhds
          ((isOpen_discrete {pos (B.addr z) m}).mem_nhds rfl)
      filter_upwards [H] with a ha t
      have eq : pos (B.addr (shift t a)) m = pos (B.addr (shift t z)) m :=
        Int.ofNat_inj.mp (by rw [B.step, B.step, ha])
      simp only [F, eq]
      exact refl_mem_uniformity hU
    obtain ⟨r,hw⟩ := window he (show (0:ℝ) < 1 by norm_num)
    let n := 2*r+m
    let b := (D.parent n x).val 0
    let k := -(pos (D.addr x) n : ℤ)
    have hs : Spells y.val k (blockWord σ n (p b)) := by
      rw [← map_iter p h]
      intro i hi
      rw [List.getElem_map]
      exact congrArg p (D.origin x n i (by simpa only [List.length_map] using hi))
    obtain ⟨i,_,hc⟩ := B.find_copy hp y n (p b)
    have hh := hw _ _ (center_agree hs hc (by
      rw [block_length B.len]
      exact lt_of_le_of_lt (by unfold n;omega) (Nat.lt_pow_self D.large))) (-(r:ℤ))
    have zero := B.at_cut (x := y) (show m ≤ n by unfold n;omega)
        ((i:ℤ) - ((B.addr y n).val : ℤ))
    have off : -(pos (B.addr y) (n+1) : ℤ) + i * (q^n : ℕ) =
        -(pos (B.addr y) n : ℤ) + ((i:ℤ) - ((B.addr y n).val : ℤ)) * (q^n : ℕ) := by
      rw [pos,Nat.cast_add,Nat.cast_mul]
      ring
    simp only [F,shift_shift,add_neg_cancel_right] at hh
    rw [off,zero,Nat.cast_zero,dist_zero_right,Real.norm_natCast] at hh
    have zz : pos (B.addr (shift k y)) m = 0 := Nat.eq_zero_of_le_zero
      (Nat.le_of_lt_succ (by exact_mod_cast hh))
    have zd : pos (D.addr (shift k x)) m = 0 := by
      simpa only [zero_mul,add_zero,k] using D.at_cut (x := x) (show m ≤ n by unfold n;omega) 0
    have hy : y = shift (-k) (shift k y) := by rw [shift_shift, add_neg_cancel,shift_zero]
    have hx : x = shift (-k) (shift k x) := by rw [shift_shift, add_neg_cancel,shift_zero]
    apply Int.ofNat_inj.mp
    calc
      _ = (pos (B.addr (shift (-k) (shift k y))) m : ℤ) := by rw [← hy]
      _ = (pos (D.addr (shift (-k) (shift k x))) m : ℤ) := by rw [B.step,D.step,zz,zd]
      _ = _ := by rw [← hx]
  exact funext fun i => digit_eq (align i) (align (i+1))

variable {T V : Type*} [TopologicalSpace T] [TopologicalSpace V]
  [DecidableEq T] [DecidableEq V] [Finite T] [DiscreteTopology T]
  {τ : T → List T} {ψ : T × V → List (T × V)}
def CoverRules.extension (E : CoverRules τ ψ q) (U : Tower τ q) (W : Tower ψ q) :
    Extension U W where
  z := E.z
  P := E.P
  rule := E.rule
  start := E.start
  path := E.path
  p := project Prod.fst E.rule
  forget := fun _ _ => rfl
  sync := synchronized Prod.fst E.rule U W E.base.pos

end LiuLiuMath.CRC.Nine
