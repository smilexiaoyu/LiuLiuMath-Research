import APathObstruction

/-! Exact finite paths witnessing the actual return and the permanent overlap.
These certificates use the actual rule and never enumerate an overapproximation. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

private theorem next_mk {K : Label → Set P} {m i : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n i (point x y))
    (h : Fin 2 × QR) (hh : h ∈ hDigits i.1)
    (v : Fin 2 × (ℝ × ℤ)) (hv : v ∈ vDigits i.2) :
    Path (rule K) m (n+1) (h.1,v.1)
      (point (alpha*x+2*eval alpha h.2+(v.2.2:ℝ)) (beta*y+v.2.1)) := by
  have he : digitMap (h,v) ∈ (rule K).digits i :=
    mem_digits.mpr ⟨h,hh,v,hv,rfl⟩
  have hp := p.next he
  convert hp using 1
  · rfl
  · apply Complex.ext <;> simp [child_re,child_im,digitMap] <;> ring

private theorem CC0 {K : Label → Set P} {m : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n AC (point x y)) :
    Path (rule K) m (n+1) AC (point (alpha*x) (beta*y)) := by
  simpa [eval] using next_mk p (0,(0,0)) (by simp [hDigits])
    (0,(0,0)) (by simp [vDigits])

private theorem CD0 {K : Label → Set P} {m : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n AC (point x y)) :
    Path (rule K) m (n+1) AD (point (alpha*x) (beta*y+beta)) := by
  simpa [eval] using next_mk p (0,(0,0)) (by simp [hDigits])
    (1,(beta,0)) (by simp [vDigits])

private theorem DC0 {K : Label → Set P} {m : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n AD (point x y)) :
    Path (rule K) m (n+1) AC (point (alpha*x+1) (beta*y)) := by
  simpa [eval] using next_mk p (0,(0,0)) (by simp [hDigits])
    (0,(0,1)) (by simp [vDigits])

private theorem CD1 {K : Label → Set P} {m : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n AC (point x y)) :
    Path (rule K) m (n+1) AD (point (alpha*x+2*alpha) (beta*y+beta)) := by
  simpa [eval] using next_mk p (0,(0,1)) (by simp [hDigits])
    (1,(beta,0)) (by simp [vDigits])

private theorem DC1 {K : Label → Set P} {m : Label} {n : ℕ} {x y : ℝ}
    (p : Path (rule K) m n AD (point x y)) :
    Path (rule K) m (n+1) AC (point (alpha*x+2*alpha+1) (beta*y)) := by
  simpa [eval] using next_mk p (0,(0,1)) (by simp [hDigits])
    (0,(0,1)) (by simp [vDigits])

private theorem alpha_cube : alpha^3=5*alpha+2 := by
  calc alpha^3=alpha*alpha^2 := by ring
       _=5*alpha+2 := by rw [alpha_sq]; nlinarith [alpha_sq]
private theorem beta_cube : beta^3=2*beta+1 := by
  calc beta^3=beta*beta^2 := by ring
       _=2*beta+1 := by rw [beta_sq]; nlinarith [beta_sq]
private theorem beta_four : beta^4=3*beta+2 := by
  calc beta^4=beta*beta^3 := by ring
       _=3*beta+2 := by rw [beta_cube]; nlinarith [beta_sq]

/-- The four anchors are literal fifth-level paths in the same AC supertile. -/
theorem witness_a (K : Label → Set P) :
    Path (rule K) AC 5 AC (point 1 (beta+1)) := by
  have p0 : Path (rule K) AC 0 AC (point 0 0) := .root
  have p := DC0 (CD0 (CC0 (CC0 (CC0 p0))))
  convert p using 1
  apply Complex.ext <;> simp [point]
  nlinarith [beta_sq]

theorem witness_b (K : Label → Set P) :
    Path (rule K) AC 5 AC (point alpha (2*beta+1)) := by
  have p0 : Path (rule K) AC 0 AC (point 0 0) := .root
  have p := CC0 (DC0 (CD0 (CC0 (CC0 p0))))
  convert p using 1
  apply Complex.ext <;> simp [point]
  nlinarith [beta_cube]

theorem witness_c (K : Label → Set P) :
    Path (rule K) AC 5 AC (point (4*alpha+2) (4*beta+3)) := by
  have p0 : Path (rule K) AC 0 AC (point 0 0) := .root
  have p := DC1 (CD0 (DC0 (CD0 (CC0 p0))))
  convert p using 1
  apply Complex.ext <;> simp [point]
  · nlinarith [alpha_sq]
  · nlinarith [beta_sq,beta_four]

theorem witness_d (K : Label → Set P) :
    Path (rule K) AC 5 AC (point (5*alpha+2) (5*beta+3)) := by
  have p0 : Path (rule K) AC 0 AC (point 0 0) := .root
  have p := CC0 (CC0 (CC0 (DC0 (CD0 p0))))
  convert p using 1
  apply Complex.ext <;> simp [point]
  · nlinarith [alpha_cube]
  · have hb5 : beta^5=5*beta+3 := by
      calc beta^5=beta*beta^4 := by ring
           _=5*beta+3 := by rw [beta_four]; nlinarith [beta_sq]
    nlinarith [hb5]

/-- An interior descendant used to grow a complete legal plane tiling. -/
theorem interior_child (K : Label → Set P) :
    Path (rule K) AC 3 AC (point (6*alpha+3) (beta^2)) := by
  have p0 : Path (rule K) AC 0 AC (point 0 0) := .root
  have p := DC1 (CD1 (CC0 p0))
  convert p using 1
  apply Complex.ext <;> simp [point]
  · nlinarith [alpha_sq]
  · ring

def returnVector : P := point (alpha-1) beta

theorem actual_return (K : Label → Set P) : Return (rule K) returnVector := by
  refine ⟨AC,5,AC,point 1 (beta+1),point alpha (2*beta+1),
    witness_a K,witness_b K,?_⟩
  apply Complex.ext <;> simp [returnVector,point] <;> ring

def badLeft : P := point (4*alpha+2) (4*beta+3)
def badRight : P := point (5*alpha+2) (5*beta+3)

theorem witness_shift : badRight-returnVector-badLeft=point 1 0 := by
  apply Complex.ext <;> simp [badRight,badLeft,returnVector,point] <;> ring

/-- The same actual returned overlap has no coincidence at any depth,
    along any two legal descendant paths. -/
theorem permanent_witness {K : Label → Set P} {n : ℕ} {i j : Label} {x y : P}
    (p : Path (rule K) AC n i x) (q : Path (rule K) AC n j y) :
    inflate (rule K) n badRight+y-inflate (rule K) n returnVector ≠
      inflate (rule K) n badLeft+x := by
  intro he
  apply path_anchors_ne p q
  have hs : inflate (rule K) n (point 1 0)=
      inflate (rule K) n badRight-inflate (rule K) n returnVector-
      inflate (rule K) n badLeft := by
    rw [←witness_shift,inflate_sub,inflate_sub]
  rw [hs]
  linear_combination he

private theorem first_digit (i : Label) :
    (AC,point (if i.2=0 then 0 else 1) 0) ∈ digits i := by
  rcases i with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [digits,hDigits,vDigits,digitMap,eval,point]

private theorem target_digit (j : Label) :
    (j,point (if j.1=0 then 0 else 4*alpha)
      (if j.2=0 then 0 else beta)) ∈ digits AC := by
  rcases j with ⟨i,j⟩
  fin_cases i <;> fin_cases j <;>
    simp [digits,hDigits,vDigits,digitMap,eval,point] <;> ring

theorem primitive (K : Label → Set P) : Primitive (rule K) := by
  refine ⟨2,?_⟩
  intro i j
  have p0 : Path (rule K) i 0 i 0 := .root
  have p1 := p0.next (first_digit i)
  have p2 := p1.next (target_digit j)
  exact ⟨_,p2⟩

#print axioms actual_return
#print axioms interior_child
#print axioms permanent_witness
#print axioms primitive
end Aperiodic76.Concrete
