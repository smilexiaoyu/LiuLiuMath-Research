import RauzyN4.PinnedLoopCompatible

/-!
Finite Euler-defect accounting for the ACTUAL boundary components of a
connected orientable finite PL three-manifold.  The public alternative
internally splits on the actual mod-two first Betti number: either it
is at least two, or every nonspherical component has Euler number zero
and every other actual component is a PL sphere.
-/

noncomputable section
open Set Topology Classical
open scoped BigOperators
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TopBoundaryLowBetti

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Nonnegative even Euler defects with total at most two allow at
most one nonzero defect, and that one is exactly two. -/
theorem finite_even_defects
    {α : Type*} [Fintype α] (χ : α → ℤ)
    (hle : ∀ a, χ a ≤ 2) (heven : ∀ a, Even (χ a))
    (hsum : (∑ a, (2 - χ a)) ≤ 2) :
    (∀ a, χ a = 0 ∨ χ a = 2) ∧
    ∀ a, χ a ≠ 2 → χ a = 0 ∧ ∀ b, b ≠ a → χ b = 2 := by
  classical
  have hnonneg (a : α) : 0 ≤ 2 - χ a := sub_nonneg.mpr (hle a)
  have hvalues (a : α) : χ a = 0 ∨ χ a = 2 := by
    have hsingle : 2 - χ a ≤ ∑ b, (2 - χ b) :=
      Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
    obtain ⟨m, hm⟩ := heven a
    have hle' := hle a
    omega
  refine ⟨hvalues, ?_⟩
  intro a ha
  have ha0 : χ a = 0 := (hvalues a).resolve_right ha
  refine ⟨ha0, ?_⟩
  intro b hba
  rcases hvalues b with hb0 | hb2
  · have hpair : Finset.sum ({a, b} : Finset α) (fun x => 2 - χ x) ≤
        ∑ x, (2 - χ x) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun x _ _ => hnonneg x)
    have hab : a ≠ b := Ne.symm hba
    have hfour : (4 : ℤ) ≤ ∑ x, (2 - χ x) := by
      simpa [Finset.sum_pair hab, ha0, hb0] using hpair
    omega
  · exact hb2

section ActualBoundary

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

local instance boundaryFacesFinite
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] :
    Finite (boundaryComplex 3 K).faces := (boundaryComplex_faces_finite 3 K).to_subtype

local instance componentFacesFinite
    (B : Geometry.SimplicialComplex ℝ E) [Finite B.faces]
    (c : ConnectedComponents B.space) : Finite (connectedComponentComplex B c).faces :=
  (connectedComponentComplex_faces_finite B c).to_subtype

local instance twoPrime : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- This is an internally decided rank alternative, not an additional
rank hypothesis on the original geometric problem.  In the low-rank
branch there is at most one nonspherical actual boundary component,
its Euler characteristic is zero, and every other component is an
actual PL sphere. -/
theorem boundary_rank_or_unique_nonsphere
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) (hconn : IsConnected K.space)
    (hor : IsOrientable 3 K) :
    2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 ∨
      ((∀ c : ConnectedComponents (boundaryComplex 3 K).space,
          eulerChar (connectedComponentComplex (boundaryComplex 3 K) c) = 0 ∨
            IsPLSphere 2 (connectedComponentComplex (boundaryComplex 3 K) c).space) ∧
        ∀ c : ConnectedComponents (boundaryComplex 3 K).space,
          ¬ IsPLSphere 2 (connectedComponentComplex (boundaryComplex 3 K) c).space →
          eulerChar (connectedComponentComplex (boundaryComplex 3 K) c) = 0 ∧
            ∀ c', c' ≠ c →
              IsPLSphere 2 (connectedComponentComplex (boundaryComplex 3 K) c').space) := by
  by_cases hlarge :
      2 ≤ DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1
  · exact Or.inl hlarge
  right
  have hsmall : DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 ≤ 1 :=
    by omega
  let B := boundaryComplex 3 K
  let C := fun c : ConnectedComponents B.space => connectedComponentComplex B c
  let β := ConnectedComponents B.space
  letI : Finite β := finite_connectedComponents_space B
  letI : Fintype β := Fintype.ofFinite β
  by_cases hne : Nonempty β
  swap
  · constructor
    · intro c
      exact False.elim (hne ⟨c⟩)
    · intro c
      exact False.elim (hne ⟨c⟩)
  obtain ⟨c₀⟩ := hne
  obtain ⟨o⟩ := hor
  have hB : IsCombinatorialManifold 2 B := isCombinatorialManifold_boundaryComplex K hK
  have hBo : IsOrientable 2 B := IsOrientable.boundary K hK ⟨o⟩
  have hC (c : β) : IsCombinatorialManifold 2 (C c) := hB.connectedComponentComplex c
  have hCc (c : β) : IsConnected (C c).space := isConnected_connectedComponentComplex_space B c
  have hCo (c : β) : IsOrientable 2 (C c) :=
    IsOrientable.of_le B (C c) (by intro s hs; exact hs.1)
      hB.isCombinatorialManifoldWithBoundary (hC c).isCombinatorialManifoldWithBoundary hBo
  have hle (c : β) : eulerChar (C c) ≤ 2 := (hC c).faceEulerChar_le_two (C c) (hCc c)
  have heven (c : β) : Even (eulerChar (C c)) :=
    (hC c).even_eulerChar_of_isOrientable (C c) (hCc c) (hCo c)
  have hrecognize (c : β) (hχ : eulerChar (C c) = 2) : IsPLSphere 2 (C c).space :=
    (hC c).isPLSphere_two_of_faceEulerChar_eq_two (C c) (hCc c) hχ
  have hsumχ : eulerChar B = ∑ c : β, eulerChar (C c) := by
    simpa only [eulerChar] using faceEulerChar_eq_sum_connectedComponentComplex B c₀
  letI : Unique {c : β // c = c₀} :=
    { default := ⟨c₀, rfl⟩
      uniq := fun c => Subtype.ext c.property }
  have hother : Nat.card (OtherBoundaryComponent B c₀) = Fintype.card β - 1 := by
    rw [Nat.card_eq_fintype_card]
    change Fintype.card {c : β // ¬ c = c₀} = Fintype.card β - 1
    rw [Fintype.card_subtype_compl]
    simp
  have hother_bound := card_otherBoundaryComponent_le_bettiNumber_two
    (k := ZMod 2) K hK hconn o c₀
  change Nat.card (OtherBoundaryComponent B c₀) ≤ _ at hother_bound
  rw [hother] at hother_bound
  have hnpos : 0 < Fintype.card β := Fintype.card_pos_iff.mpr ⟨c₀⟩
  have hn : Fintype.card β ≤
      DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 2 + 1 := by omega
  have hnInt : (Fintype.card β : ℤ) ≤
      (DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 2 : ℤ) + 1 :=
    by exact_mod_cast hn
  have hsmallInt :
      (DifferentialGeometry.Homology.bettiNumber (ZMod 2) (TopCat.of K.space) 1 : ℤ) ≤ 1 :=
    by exact_mod_cast hsmall
  have hKχ := eulerChar_eq_one_sub_bettiNumber_one_add_bettiNumber_two_of_coherentOrientation
    (k := ZMod 2) K hK hconn o c₀
  have hBχ : eulerChar B = 2 * eulerChar K := eulerChar_boundaryComplex_eq_two_mul K hK
  have hdefect : (∑ c : β, (2 - eulerChar (C c))) ≤ 2 := by
    have heq : (∑ c : β, (2 - eulerChar (C c))) =
        2 * (Fintype.card β : ℤ) - eulerChar B := by
      rw [Finset.sum_sub_distrib, ← hsumχ]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    rw [heq, hBχ, hKχ]
    linarith
  obtain ⟨hvalues, hsingle⟩ := finite_even_defects (fun c : β => eulerChar (C c)) hle heven hdefect
  constructor
  · intro c
    rcases hvalues c with hzero | htwo
    · exact Or.inl hzero
    · exact Or.inr (hrecognize c htwo)
  · intro c hc
    have hcne : eulerChar (C c) ≠ 2 := fun htwo => hc (hrecognize c htwo)
    obtain ⟨hc0, hothers⟩ := hsingle c hcne
    exact ⟨hc0, fun c' hne => hrecognize c' (hothers c' hne)⟩

end ActualBoundary

end RauzyN4.TopBoundaryLowBetti
