import RauzyN4.BingClosedCellSuccessor
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingBisectedTerminalRims
open BingClosedCellSuccessor (BoundaryMatching CellTrace)
abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Tri := Fin 3 → ℝ
set_option autoImplicit false
set_option Elab.async false

/-- In an interior two-cell realization, the proper disk rim is precisely
the intersection of the whole surface with the common closed face. -/
private theorem rim {C : Bool → Set E} {S T V : Set E} (m : BoundaryMatching C S T)
    (hV : V ⊆ interior (C false ∪ C true)) (i : Bool) :
    (V ∩ C i) ∩ frontier (C i) = V ∩ (C false ∩ C true) := by
  have one (a b : Bool) (hne : a ≠ b) (hu : C a ∪ C b = C false ∪ C true) :
      (V ∩ C a) ∩ frontier (C a) = V ∩ (C a ∩ C b) := by
    ext x
    constructor
    · rintro ⟨⟨hv,ha⟩,hf⟩
      refine ⟨hv,ha,?_⟩
      by_contra hb
      have sub : interior (C a ∪ C b) ∩ (C b)ᶜ ⊆ C a := by
        intro y hy
        exact (interior_subset hy.1).resolve_right hy.2
      have ho : IsOpen (interior (C a ∪ C b) ∩ (C b)ᶜ) :=
        isOpen_interior.inter (m.ball b).isPolyhedron.isClosed.isOpen_compl
      exact hf.2 (interior_maximal sub ho ⟨hu.symm ▸ hV hv,hb⟩)
    · rintro ⟨hv,h⟩
      exact ⟨⟨hv,h.1⟩,BingClosedCellSuccessor.shared_subset_frontier m hne h⟩
  cases i with
  | false => exact one false true (by decide) rfl
  | true =>
    have h := one true false (by decide) (union_comm _ _)
    rwa [inter_comm (C true) (C false)] at h

private theorem trace_nonempty {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T)
    (hS : IsPLSphere 2 S) (hV : S ⊆ interior (C false ∪ C true)) (i : Bool) :
    (S ∩ C i).Nonempty := by
  have one (a b : Bool) (hu : C a ∪ C b = C false ∪ C true) : (S ∩ C a).Nonempty := by
    by_contra hn
    have hB : S ⊆ C b := by
      intro x hx
      have hh : x ∈ C a ∪ C b := hu.symm ▸ interior_subset (hV hx)
      exact hh.resolve_left (fun h => hn ⟨x,hx,h⟩)
    have eq : S ∩ C b = S := inter_eq_left.mpr hB
    rcases m.trace b with ⟨hem,_⟩ | ⟨r,_,hr,_,_,_,_⟩
    · exact hS.nonempty.ne_empty (eq.symm.trans hem)
    · exact hS.not_isPLBall (⟨r,eq ▸ hr⟩ : IsPLBall 2 S)
  cases i with
  | false => exact one false true rfl
  | true => exact one true false (union_comm _ _)

/-- Exposes both complete cap charts, their actual common-face circles, and
the effect of the very same matching on every point of those rims. -/
theorem complete_traces {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T)
    (hS : IsPLSphere 2 S) (hs : S ⊆ interior (C false ∪ C true))
    (ht : T ⊆ interior (C false ∪ C true)) (i : Bool) :
    ∃ r s : Tri → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (S ∩ C i) ∧
      IsPLHomeomorphOn s (stdSimplex ℝ (Fin 3)) (T ∩ C i) ∧
      r '' stdSimplexBoundary 2 = S ∩ (C false ∩ C true) ∧
      s '' stdSimplexBoundary 2 = T ∩ (C false ∩ C true) ∧
      IsPLSphere 1 (S ∩ (C false ∩ C true)) ∧ IsPLSphere 1 (T ∩ (C false ∩ C true)) ∧
      m.boundary i '' (S ∩ (C false ∩ C true)) = T ∩ (C false ∩ C true) := by
  rcases m.trace i with ⟨he,_⟩ | ⟨r,s,hr,hs',h₀,h₁,hseam⟩
  · exact ((trace_nonempty m hS hs i).ne_empty he).elim
  · have rJ := h₀.symm.trans (rim m hs i)
    have sJ := h₁.symm.trans (rim m ht i)
    exact ⟨r,s,hr,hs',rJ,sJ,rJ ▸ hr.isPLSphere_image_stdSimplexBoundary (n := 1),
      sJ ▸ hs'.isPLSphere_image_stdSimplexBoundary (n := 1),by rwa [← rJ,← sJ]⟩

end RauzyN4.BingBisectedTerminalRims
