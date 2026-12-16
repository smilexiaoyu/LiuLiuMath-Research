import RauzyN4.SurfaceSplitBettiCompatible
import Mathlib.Tactic.Linarith

/-! A well-founded complexity for ALL components of an essential surface split.

For a nonseparating split beta_1 drops by two. For a separating split the two
positive Betti numbers add to the original one, so their squared sum is
strictly smaller. Both resulting components are retained. The actual
SurfaceSplitAndCap hypotheses are explicit; identifying these surface inputs
with a given three-dimensional core boundary is a separate geometric task. -/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceBettiComplexity

set_option autoImplicit false
set_option Elab.async false

def complexity (weights : List ℕ) : ℕ := (weights.map (fun k => k * k)).sum

@[simp] theorem complexity_nil : complexity [] = 0 := by simp [complexity]

@[simp] theorem complexity_cons (k : ℕ) (rest : List ℕ) :
    complexity (k :: rest) = k * k + complexity rest := by simp [complexity]

@[simp] theorem complexity_append (a b : List ℕ) :
    complexity (a ++ b) = complexity a + complexity b := by
  simp [complexity]

theorem square_drop_of_add_two {a k : ℕ} (h : a + 2 = k) :
    a * a < k * k := by
  rw [← h]
  nlinarith

theorem square_sum_drop_of_positive_split {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = k) :
    a * a + b * b < k * k := by
  rw [← hsum]
  have hab : 0 < a * b := Nat.mul_pos ha hb
  nlinarith

/-- Prefix and suffix retain every unaffected surface component. -/
theorem replace_one_strict (pre post : List ℕ) {a k : ℕ}
    (h : a + 2 = k) :
    complexity (pre ++ [a] ++ post) < complexity (pre ++ [k] ++ post) := by
  have hs := square_drop_of_add_two h
  simp only [complexity_append, complexity_cons, complexity_nil, Nat.add_zero]
  omega

/-- A separating move keeps both descendants; no component is discarded to
make the complexity decrease. -/
theorem replace_two_strict (pre post : List ℕ) {a b k : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hsum : a + b = k) :
    complexity (pre ++ [a, b] ++ post) < complexity (pre ++ [k] ++ post) := by
  have hs := square_sum_drop_of_positive_split ha hb hsum
  simp only [complexity_append, complexity_cons, complexity_nil, Nat.add_zero]
  omega

theorem complexity_wellFounded :
    WellFounded (fun a b : List ℕ => complexity a < complexity b) :=
  (measure complexity).wf

/-- A supplied finite sequence of strict surface moves is bounded by its
initial all-component complexity, with final complexity retained in the bound. -/
theorem length_add_final_le_initial (states : ℕ → List ℕ) (n : ℕ)
    (h : ∀ i, i < n → complexity (states (i + 1)) < complexity (states i)) :
    n + complexity (states n) ≤ complexity (states 0) := by
  revert h
  induction n with
  | zero => intro h; simp
  | succ n ih =>
      intro h
      have hprev : ∀ i, i < n →
          complexity (states (i + 1)) < complexity (states i) :=
        fun i hi => h i (by omega)
      have hi := ih hprev
      have hlast := h n (by omega)
      omega

section ActualSurfaceSplit

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
variable {source split result : Geometry.SimplicialComplex ℝ E}
    [Finite source.faces] [Finite split.faces] [Finite result.faces]

/-- The exact connected SurfaceSplitAndCap Euler/Betti theorem pays the
arithmetic premise for the nonseparating move. -/
theorem connected_surface_split_strict
    (h : SurfaceSplitAndCap source split result)
    (hsource : IsCombinatorialManifold 2 source)
    (hsourceConn : IsConnected source.space) (hsourceOr : IsOrientable 2 source)
    (hresult : IsCombinatorialManifold 2 result)
    (hresultConn : IsConnected result.space) (hresultOr : IsOrientable 2 result)
    (pre post : List ℕ) :
    complexity (pre ++ [DifferentialGeometry.Homology.bettiOne result.space] ++ post) <
      complexity (pre ++ [DifferentialGeometry.Homology.bettiOne source.space] ++ post) := by
  exact replace_one_strict pre post
    (h.bettiOne_add_two_eq_of_isConnected hsource hsourceConn hsourceOr
      hresult hresultConn hresultOr)

/-- The exact disjoint-union theorem supplies the sum identity, and actual
nonsphericity of both capped components supplies positivity. The complexity
keeps BOTH components of the same actual split result. -/
theorem separating_surface_split_strict
    (h : SurfaceSplitAndCap source split result)
    (hsource : IsCombinatorialManifold 2 source)
    (hsourceConn : IsConnected source.space) (hsourceOr : IsOrientable 2 source)
    (A B : Geometry.SimplicialComplex ℝ E) [Finite A.faces] [Finite B.faces]
    (hA : IsCombinatorialManifold 2 A) (hAConn : IsConnected A.space)
    (hAOr : IsOrientable 2 A)
    (hB : IsCombinatorialManifold 2 B) (hBConn : IsConnected B.space)
    (hBOr : IsOrientable 2 B)
    (hfaces : result.faces = A.faces ∪ B.faces) (hdis : Disjoint A.faces B.faces)
    (hASphere : ¬ IsPLSphere 2 A.space) (hBSphere : ¬ IsPLSphere 2 B.space)
    (pre post : List ℕ) :
    complexity (pre ++ [DifferentialGeometry.Homology.bettiOne A.space,
      DifferentialGeometry.Homology.bettiOne B.space] ++ post) <
      complexity (pre ++ [DifferentialGeometry.Homology.bettiOne source.space] ++ post) := by
  have hsum := h.bettiOne_add_eq_of_disjoint_union hsource hsourceConn hsourceOr
    A B hA hAConn hAOr hB hBConn hBOr hfaces hdis
  have hlt := h.bettiOne_lt_of_disjoint_union_of_not_isPLSphere
    hsource hsourceConn hsourceOr A B hA hAConn hAOr hB hBConn hBOr
    hfaces hdis hASphere hBSphere
  apply replace_two_strict pre post (hsum := hsum)
  · omega
  · omega

end ActualSurfaceSplit

end RauzyN4.SurfaceBettiComplexity
