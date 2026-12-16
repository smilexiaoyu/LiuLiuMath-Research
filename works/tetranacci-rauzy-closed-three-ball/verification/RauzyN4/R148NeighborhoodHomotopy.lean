import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic

/-! Shrinking an ambient homotopy into a prescribed open neighborhood.
Compactness is used only for the parameter interval.  The fixed subset may
be noncompact, as are the actual open boundary-puncture buffers. -/
noncomputable section
namespace RauzyN4.R148NeighborhoodHomotopy
open Set Topology unitInterval
set_option autoImplicit false
set_option Elab.async false

universe u v
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- All points whose entire parameter track stays in the open target. -/
def trackNeighborhood (H : C(I × X, Y)) (U : Set Y) : Set X :=
  {x | ∀ t : I, H (t, x) ∈ U}

/-- Projection along a compact interval is closed; no compactness of X or
of the intended retract is needed. -/
theorem trackNeighborhood_isOpen (H : C(I × X, Y))
    (U : Set Y) (hU : IsOpen U) : IsOpen (trackNeighborhood H U) := by
  have hc : IsClosed (Prod.snd '' (H ⁻¹' Uᶜ)) :=
    isClosedMap_snd_of_compactSpace _ (hU.isClosed_compl.preimage H.continuous)
  have heq : trackNeighborhood H U = (Prod.snd '' (H ⁻¹' Uᶜ))ᶜ := by
    ext x
    simp only [trackNeighborhood, mem_setOf_eq, mem_compl_iff, mem_image,
      mem_preimage, Prod.exists, exists_and_right, exists_eq_right]
    simp
  rw [heq]
  exact hc.isOpen_compl

theorem subset_trackNeighborhood (H : C(I × X, Y)) (U : Set Y)
    (A : Set X) (hA : ∀ x ∈ A, ∀ t : I, H (t, x) ∈ U) :
    A ⊆ trackNeighborhood H U := hA

theorem start_mem {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) (U : Set Y)
    (x : trackNeighborhood H.toContinuousMap U) : f x.val ∈ U := by
  have hx := x.property (0 : I)
  change H (0, x.val) ∈ U at hx
  rwa [H.apply_zero] at hx

theorem end_mem {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) (U : Set Y)
    (x : trackNeighborhood H.toContinuousMap U) : g x.val ∈ U := by
  have hx := x.property (1 : I)
  change H (1, x.val) ∈ U at hx
  rwa [H.apply_one] at hx

/-- The restricted endpoint maps retain their actual inclusions. -/
def startMap {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) (U : Set Y) :
    C(trackNeighborhood H.toContinuousMap U, U) where
  toFun x := ⟨f x.val, start_mem H U x⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

def endMap {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) (U : Set Y) :
    C(trackNeighborhood H.toContinuousMap U, U) where
  toFun x := ⟨g x.val, end_mem H U x⟩
  continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _

/-- A genuine homotopy into U on the entire open track neighborhood. -/
def restrictedHomotopy {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g)
    (U : Set Y) : ContinuousMap.Homotopy (startMap H U) (endMap H U) where
  toFun tx := ⟨H (tx.1, tx.2.val), tx.2.property tx.1⟩
  continuous_toFun := (H.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := Subtype.ext (H.apply_zero x.val)
  map_one_left x := Subtype.ext (H.apply_one x.val)

section Linear
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Ambient straight-line homotopy for two actual continuous maps. -/
def linearHomotopy (f g : C(X,E)) : ContinuousMap.Homotopy f g where
  toFun tx := (1 - (tx.1 : ℝ)) • f tx.2 + (tx.1 : ℝ) • g tx.2
  continuous_toFun := by fun_prop
  map_zero_left x := by simp
  map_one_left x := by simp

/-- Equal endpoints give a constant track, with no local uniform radius. -/
theorem linearHomotopy_eq_of_eq (f g : C(X,E)) (x : X)
    (hfg : f x = g x) (t : I) : linearHomotopy f g (t,x) = f x := by
  change (1 - (t : ℝ)) • f x + (t : ℝ) • g x = f x
  rw [← hfg, ← add_smul]
  simp

/-- The neighborhood comparison needed after an ANR retraction: every
open U around a subset where f=g receives an open source neighborhood and
an actual U-valued homotopy.  This does not assert any duality theorem. -/
theorem linear_trackNeighborhood_contains (f g : C(X,E)) (A : Set X)
    (hfg : ∀ x ∈ A, f x = g x) (U : Set E) (hAU : ∀ x ∈ A, f x ∈ U) :
    A ⊆ trackNeighborhood (linearHomotopy f g).toContinuousMap U := by
  intro x hx t
  change linearHomotopy f g (t,x) ∈ U
  rw [linearHomotopy_eq_of_eq f g x (hfg x hx) t]
  exact hAU x hx


/-- The genuine inclusion and the given neighborhood retraction, viewed in
ambient E.  No deformation-retraction property is assumed. -/
def retractionLinearHomotopy (A N : Set E) (r : C(N,A)) :
    ContinuousMap.Homotopy
      (⟨Subtype.val, continuous_subtype_val⟩ : C(N,E))
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(A,E)).comp r) :=
  linearHomotopy _ _

def retractionNeighborhood (A N U : Set E) (r : C(N,A)) : Set N :=
  trackNeighborhood (retractionLinearHomotopy A N r).toContinuousMap U

theorem retractionNeighborhood_isOpen (A N U : Set E) (r : C(N,A))
    (hU : IsOpen U) : IsOpen (retractionNeighborhood A N U r) :=
  trackNeighborhood_isOpen _ U hU

/-- The entire retract is contained in the shrinking neighborhood, even
when that retract is noncompact. -/
theorem retractionNeighborhood_contains (A N U : Set E) (r : C(N,A))
    (hAN : A ⊆ N) (hAU : A ⊆ U)
    (hr : ∀ a : A, r ⟨a.val, hAN a.property⟩ = a) (a : A) :
    (⟨a.val, hAN a.property⟩ : N) ∈ retractionNeighborhood A N U r := by
  intro t
  have heq : (a.val : E) = (r ⟨a.val, hAN a.property⟩).val :=
    (congrArg Subtype.val (hr a)).symm
  change linearHomotopy
    (⟨Subtype.val, continuous_subtype_val⟩ : C(N,E))
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(A,E)).comp r)
    (t, ⟨a.val, hAN a.property⟩) ∈ U
  rw [linearHomotopy_eq_of_eq _ _ _ heq]
  exact hAU a.property

/-- The resulting actual U-valued homotopy between inclusion and retraction. -/
def retractionHomotopyInOpen (A N U : Set E) (r : C(N,A)) :
    ContinuousMap.Homotopy
      (startMap (retractionLinearHomotopy A N r) U)
      (endMap (retractionLinearHomotopy A N r) U) :=
  restrictedHomotopy _ U

end Linear
end RauzyN4.R148NeighborhoodHomotopy
