import APathObstruction

/-! Exact subdivision of the actual compact supports, obtained from finite
vertical-address bands. The finite first-edge choice is retained at all depths. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

theorem VPath.append {m i j : Fin 2} {a b : ℕ} {y h z g : ℝ}
    (p : VPath m a i y h) (q : VPath i b j z g) :
    VPath m (a+b) j (beta^b*y+z) (alpha^b*h+g) := by
  induction q with
  | root => simpa using p
  | @next n k z g e q he ih =>
    have hh := ih.next he
    convert hh using 1 <;> simp [pow_succ] <;> ring

theorem VPath.first {m j : Fin 2} {n : ℕ} {y h : ℝ}
    (p : VPath m (n+1) j y h) :
    ∃ e ∈ vDigits m, ∃ z g, VPath e.1 n j z g ∧
      y=beta^n*e.2.1+z ∧ h=alpha^n*(e.2.2:ℝ)+g := by
  induction n generalizing j y h with
  | zero =>
    cases p with
    | @next _ k z g e p he =>
      cases p
      exact ⟨e,he,0,0,.root,by simp,by simp⟩
  | succ n ih =>
    cases p with
    | @next _ k z g f p hf =>
      obtain ⟨e,he,y,h,q,hz,hg⟩ := ih p
      refine ⟨e,he,beta*y+f.2.1,alpha*h+(f.2.2:ℝ),q.next hf,?_,?_⟩
      · rw [hz,pow_succ]; ring
      · rw [hg,pow_succ]; ring

theorem VPath.prepend {m j : Fin 2} {n : ℕ} {y h : ℝ}
    {e : Fin 2 × (ℝ × ℤ)} (he : e ∈ vDigits m)
    (p : VPath e.1 n j y h) :
    VPath m (n+1) j (beta^n*e.2.1+y) (alpha^n*(e.2.2:ℝ)+h) := by
  have h0 : VPath m 1 e.1 e.2.1 (e.2.2:ℝ) := by
    simpa using (VPath.root (m:=m)).next he
  simpa [Nat.add_comm] using h0.append p

end Aperiodic76.Concrete
