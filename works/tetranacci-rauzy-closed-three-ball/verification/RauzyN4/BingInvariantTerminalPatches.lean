import RauzyN4.BingActualSharedFace
import Mathlib.Data.Set.Finite.Powerset

noncomputable section

open Set Metric Topology
open scoped ContinuousMap
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingInvariantTerminalPatches

open BingRadialSuccessor (E A S2)
open BingTerminalHistory (Frame)
open BingInheritedChart (Chart terminal)
open BingClosedCellSuccessor (BoundaryMatching)
open BingSharedFacePhysical (PhysicalWitness face)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2500000

def chartStep {S T : Set E} (H₁ : Chart S) (H₂ : Chart T) : E ≃ₜ E :=
  H₁.map.symm.trans H₂.map

/-- Pull the compact filling back along the very chart whose sphere image
is its frontier. The pulled-back solid is the closed unit ball. -/
theorem chart_fills {S D : Set E} (H : Chart S) (hD : IsPLBall 3 D)
    (hfront : frontier D = S) : H.map '' closedBall (0 : E) 1 = D := by
  have hc := hD.isPolyhedron.isCompact.image H.map.symm.continuous
  have hi : (interior (H.map.symm '' D)).Nonempty := by
    rw [← H.map.symm.image_interior]
    exact hD.interior_nonempty.image H.map.symm
  have hf : frontier (H.map.symm '' D) = frontier (closedBall (0 : E) 1) := by
    calc
      frontier (H.map.symm '' D) = H.map.symm '' frontier D := (H.map.symm.image_frontier D).symm
      _ = H.map.symm '' S := congrArg (Set.image (H.map.symm : E → E)) hfront
      _ = H.map.symm '' (H.map '' A) := congrArg (Set.image (H.map.symm : E → E)) H.image.symm
      _ = A := H.map.toEquiv.symm_image_image A
      _ = frontier (closedBall (0 : E) 1) :=
        (frontier_closedBall (0 : E) (by norm_num : (1 : ℝ) ≠ 0)).symm
  have hball : H.map.symm '' D = closedBall (0 : E) 1 :=
    DifferentialGeometry.Analysis.IsCompact.eq_of_frontier_eq_convex_closed hc hi
      (convex_closedBall _ _) isClosed_closedBall hf
  rw [← hball]
  exact H.map.toEquiv.image_symm_image D

/-- The two actual charts carry the same closed unit ball onto the two
strictly nested physical fillings furnished by protection of the history. -/
theorem actual_terminal_step_solids {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H₁ : Chart (terminal s k)) (H₂ : Chart (terminal s l)) :
    ∃ D₁ D₂ : Set E, IsPLBall 3 D₁ ∧ IsPLBall 3 D₂ ∧
      frontier D₁ = terminal s k ∧ frontier D₂ = terminal s l ∧
      D₁ ⊆ interior D₂ ∧ chartStep H₁ H₂ '' D₁ = D₂ := by
  obtain ⟨D,hD,hfront,_,nested⟩ := BingNestedTerminalFlags.actual_inside_filled_terminals ha s
  have hk : frontier (D k) = terminal s k := hfront k
  have hl : frontier (D l) = terminal s l := hfront l
  refine ⟨D k,D l,hD k,hD l,hk,hl,nested k l hkl,?_⟩
  change (H₂.map ∘ H₁.map.symm) '' D k = D l
  rw [Set.image_comp]
  have back : H₁.map.symm '' D k = closedBall (0 : E) 1 := by
    rw [← chart_fills H₁ (hD k) hk]
    exact H₁.map.toEquiv.symm_image_image _
  rw [back]
  exact chart_fills H₂ (hD l) hl

private theorem iterate_image_succ (f : E → E) (n : ℕ) (D : Set E) :
    f^[n+1] '' D = f '' (f^[n] '' D) := by
  rw [Function.iterate_succ',Set.image_comp]

private theorem disjoint_iterated_frontiers (G : E ≃ₜ E) {D B : Set E}
    (hD : IsClosed D) (nested : D ⊆ interior B) (step : G '' D = B) :
    ∀ n : ℕ, 0 < n → Disjoint (frontier D) ((G : E → E)^[n] '' frontier D) := by
  have growing (n : ℕ) : B ⊆ (G : E → E)^[n+1] '' D := by
    induction n with
    | zero => simpa only [Nat.zero_add,Function.iterate_one] using step.symm.subset
    | succ n ih =>
      rw [iterate_image_succ]
      exact step.symm.subset.trans (image_mono ((nested.trans interior_subset).trans ih))
  have front (n : ℕ) : (G : E → E)^[n] '' frontier D = frontier ((G : E → E)^[n] '' D) := by
    induction n with
    | zero => simp only [Function.iterate_zero,image_id]
    | succ n ih => rw [iterate_image_succ,iterate_image_succ,ih,G.image_frontier]
  intro n hn
  cases n with
  | zero => exact (Nat.lt_irrefl 0 hn).elim
  | succ n =>
    rw [front]
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hy.2 (interior_mono (growing n) (nested (hD.frontier_subset hx)))

/-- Every positive iterate of the actual old terminal is already outside
that terminal. This also controls every nonempty closed portion of it. -/
theorem actual_terminal_no_return {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H₁ : Chart (terminal s k)) (H₂ : Chart (terminal s l)) :
    ∀ n : ℕ, 0 < n → Disjoint (terminal s k) ((chartStep H₁ H₂ : E → E)^[n] '' terminal s k) := by
  obtain ⟨D₁,D₂,hD,_,hfront,_,nested,step⟩ := actual_terminal_step_solids ha s hkl H₁ H₂
  let G := chartStep H₁ H₂
  have h := disjoint_iterated_frontiers G hD.isPolyhedron.isClosed nested step
  exact Eq.mp (congrArg (fun U : Set E => ∀ n : ℕ, 0 < n → Disjoint U ((G : E → E)^[n] '' U)) hfront) h

private theorem finite_patch_orbit_impossible (G : E ≃ₜ E) {U : Set E} (hne : U.Nonempty)
    (hmove : ∀ n : ℕ, 0 < n → Disjoint U ((G : E → E)^[n] '' U))
    {P J : Set (Set E)} (hP : P.Finite) (hJ : J ⊆ P) (cover : ⋃₀ J = U)
    (retained : ∀ V ∈ P, G '' V ∈ P) : False := by
  let orbit (n : ℕ) := (G : E → E)^[n] '' U
  have faces (n : ℕ) (V : Set E) (hV : V ∈ P) : (G : E → E)^[n] '' V ∈ P := by
    induction n with
    | zero => simpa only [Function.iterate_zero,image_id] using hV
    | succ n ih => rw [iterate_image_succ]; exact retained _ ih
  have family (n : ℕ) : orbit n ∈ Set.sUnion '' {J' | J' ⊆ P} := by
    refine ⟨Set.image ((G : E → E)^[n]) '' J,?_,?_⟩
    · rintro _ ⟨V,hV,rfl⟩
      exact faces n V (hJ hV)
    · change (⋃₀ (Set.image ((G : E → E)^[n]) '' J)) = ((G : E → E)^[n]) '' U
      rw [← Set.image_sUnion,cover]
  have never {i j : ℕ} (hij : i < j) (he : orbit i = orbit j) : False := by
    have split : j = i + (j-i) := by omega
    have hd : 0 < j-i := by omega
    have hcomp : (G : E → E)^[j] = (G : E → E)^[i] ∘ (G : E → E)^[j-i] := by
      calc
        (G : E → E)^[j] = (G : E → E)^[i+(j-i)] := congrArg _ split
        _ = (G : E → E)^[i] ∘ (G : E → E)^[j-i] := Function.iterate_add _ _ _
    change (G : E → E)^[i] '' U = (G : E → E)^[j] '' U at he
    rw [hcomp,Set.image_comp] at he
    have same := (Set.image_eq_image (G.injective.iterate i)).mp he
    obtain ⟨x,hx⟩ := hne
    exact Set.disjoint_left.mp (hmove _ hd) hx (same.subset hx)
  have inj : Function.Injective orbit := by
    intro i j he
    rcases lt_trichotomy i j with lt | rfl | gt
    · exact (never lt he).elim
    · rfl
    · exact (never gt he.symm).elim
  exact (Set.infinite_of_injective_forall_mem inj family) (hP.finite_subsets.image Set.sUnion)

/-- A finite family retained as a family can have moving interfaces. Any
nonempty portion of the old terminal that is a full union of family
members would nevertheless have a finite orbit, which is impossible. -/
theorem actual_terminal_finite_patches_impossible {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H₁ : Chart (terminal s k)) (H₂ : Chart (terminal s l))
    {U : Set E} (hne : U.Nonempty) (hU : U ⊆ terminal s k)
    {P J : Set (Set E)} (hP : P.Finite) (hJ : J ⊆ P) (cover : ⋃₀ J = U)
    (retained : ∀ V ∈ P, chartStep H₁ H₂ '' V ∈ P) : False :=
  finite_patch_orbit_impossible (chartStep H₁ H₂) hne
    (fun n hn => (actual_terminal_no_return ha s hkl H₁ H₂ n hn).mono hU (image_mono hU))
    hP hJ cover retained

private theorem iterate_eq_on_face {G φ : E → E} {U : Set E}
    (eval : EqOn G φ U) (stays : MapsTo φ U U) (n : ℕ) : EqOn G^[n] φ^[n] U := by
  induction n with
  | zero => exact Set.eqOn_refl _ _
  | succ n ih =>
    intro x hx
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih hx]
    exact eval (stays.iterate n hx)

/-- Every positive iterate of the actual face map sends the entire old
rim to a set disjoint from it. Face invariance identifies the iterates
with those of the same ambient update on the rim. -/
theorem actual_rim_no_return {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H₁ : Chart (terminal s k)) (H₂ : Chart (terminal s l))
    {C : Bool → Set E} {S₀ Outer : Set E}
    {m₀ : BoundaryMatching C S₀ (terminal s k)} {m₁ : BoundaryMatching C (terminal s k) (terminal s l)}
    (p : PhysicalWitness C m₀ m₁ Outer)
    (eval : EqOn (chartStep H₁ H₂) (m₁.boundary false) (face C))
    (n : ℕ) (hn : 0 < n) : Disjoint (terminal s k ∩ face C)
      ((m₁.boundary false)^[n] '' (terminal s k ∩ face C)) := by
  have same := ((iterate_eq_on_face eval p.face_pl.bijOn.mapsTo n).mono
    (show terminal s k ∩ face C ⊆ face C from inter_subset_right)).image_eq
  rw [← same]
  exact (actual_terminal_no_return ha s hkl H₁ H₂ n hn).mono inter_subset_left
    (image_mono inter_subset_left)

/-- The restriction to the actual shared face has the same obstruction.
The matching can carry all seams coherently and permute the pieces.
The contradiction uses the hypothesis that the rim is a full subunion. -/
theorem actual_rim_finite_patches_impossible {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (F n) (F (n+1)))
    {k l : ℕ} (hkl : k < l) (H₁ : Chart (terminal s k)) (H₂ : Chart (terminal s l))
    {C : Bool → Set E} {S₀ Outer : Set E}
    {m₀ : BoundaryMatching C S₀ (terminal s k)} {m₁ : BoundaryMatching C (terminal s k) (terminal s l)}
    (p : PhysicalWitness C m₀ m₁ Outer)
    (eval : EqOn (chartStep H₁ H₂) (m₁.boundary false) (face C))
    {P J : Set (Set E)} (hP : P.Finite) (hJ : J ⊆ P)
    (cover : ⋃₀ J = terminal s k ∩ face C) (inside : ∀ V ∈ P, V ⊆ face C)
    (retained : ∀ V ∈ P, m₁.boundary false '' V ∈ P) : False := by
  apply actual_terminal_finite_patches_impossible ha s hkl H₁ H₂ p.source_circle.nonempty
    inter_subset_left hP hJ cover
  intro V hV
  rw [(eval.mono (inside V hV)).image_eq]
  exact retained V hV

end RauzyN4.BingInvariantTerminalPatches
