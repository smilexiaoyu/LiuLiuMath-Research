import RauzyNonball.LowSourcesBounds

namespace RauzyNonball.LowSources

def mask (n : ℕ) : Row := 1 :: (List.replicate n (1:ℤ)).map ((-1:ℤ)*·)

def push (a : ℤ) : Row → Row
  | [] => [a]
  | b::p => (b+a) :: push a p

def rowStep : Row → Row
  | [] => []
  | a::p => push a p

theorem push_length (a : ℤ) (p : Row) : (push a p).length=p.length+1 := by
  induction p with
  | nil => simp [push]
  | cons b p ih => simp [push,ih]

theorem rowStep_length (g : Row) : (rowStep g).length=g.length := by
  cases g <;> simp [rowStep,push_length]

theorem eval_push (a : ℤ) (p : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (push a p) z t = eval p z t + a*eval (List.replicate (p.length+1) 1) z t := by
  induction p generalizing t with
  | nil => simp [push,eval]
  | cons c p ih => simp [push,eval,List.replicate_succ,ih]; ring

theorem eliminate_head (a : ℤ) (p : Row) (z : ℤ → ℤ) (t : ℤ) :
    eval (a::p) z t = a*eval (mask (p.length+1)) z t + eval (rowStep (a::p)) z (t+1) := by
  rw [eval,mask,eval,eval_scale,rowStep,eval_push]
  ring

structure Band where
  neg : ℤ
  pos : ℤ
  err : ℤ
  deriving DecidableEq, Repr, Inhabited

/-- Accumulated lower and upper input supports and the exact absolute row sum
of the terminal row after k forward eliminations. -/
def scan : ℕ → Row → Band
  | 0, g => ⟨0,0,l1 g⟩
  | k+1, g =>
    let b := scan k (rowStep g)
    let c := g.headD 0
    ⟨min c 0 + b.neg,max c 0+b.pos,b.err⟩

private theorem abs_eval_tail (g : Row) (z : ℤ → ℤ) {B t : ℤ} (h : ∀ s ≥ t, |z s| ≤ B) :
    |eval g z t| ≤ l1 g * B := by
  induction g generalizing t with
  | nil => simp [eval,l1]
  | cons a g ih =>
    calc |eval (a::g) z t| ≤ |a*z t| + |eval g z (t+1)| := abs_add_le ..
         _ ≤ |a| * B + l1 g * B := add_le_add
            (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h _ le_rfl) (abs_nonneg _))
            (ih (fun s hs => h s (by omega)))
         _ = _ := by simp [l1,add_mul]

theorem scan_bound (z : ℤ → ℤ) (g : Row) (k n : ℕ) (D B t : ℤ)
    (hn : 0<n) (hg : g.length=n) (bounded : ∀ s ≥ t + k, |z s| ≤ B)
    (forced : ∀ s ≥ t, 0 ≤ eval (mask n) z s ∧ eval (mask n) z s ≤ D) :
    (scan k g).neg * D - (scan k g).err * B ≤ eval g z t ∧
    eval g z t ≤ (scan k g).pos * D + (scan k g).err * B := by
  induction k generalizing g t with
  | zero => simpa [scan] using abs_le.mp (abs_eval_tail g z (t:=t) (B:=B) (fun s hs => bounded s (by omega)))
  | succ k ih =>
    cases g with
    | nil => simp at hg; omega
    | cons a p =>
      have h := ih (rowStep (a::p)) (t+1) (by rw [rowStep_length,hg])
        (fun s hs => bounded s (by omega)) (fun s hs => forced s (by omega))
      have nn : p.length+1=n := hg
      have f := forced t le_rfl
      have half : min a 0*D ≤ a*eval (mask n) z t ∧ a*eval (mask n) z t ≤ max a 0*D := by
        rcases le_total 0 a with ha | ha
        · rw [min_eq_right ha,max_eq_left ha,zero_mul]
          exact ⟨mul_nonneg ha f.1,mul_le_mul_of_nonneg_left f.2 ha⟩
        · rw [min_eq_left ha,max_eq_right ha,zero_mul]
          exact ⟨mul_le_mul_of_nonpos_left f.2 ha,mul_nonpos_of_nonpos_of_nonneg ha f.1⟩
      rw [eliminate_head,nn]
      simp only [scan,List.headD_cons,add_mul]
      constructor <;> omega

#print axioms scan_bound
end RauzyNonball.LowSources

