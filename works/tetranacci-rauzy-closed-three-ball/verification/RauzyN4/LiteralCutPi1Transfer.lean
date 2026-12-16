import RauzyN4.PinnedLoopCompatible
import RauzyN4.ClosedCutCarrierIdentification

/-!
Fundamental groups of the actual finite cut carriers are compared by
pointwise identity with the relative closed subsets used in a collared
cover.  The map on the actual carriers is the original restricted map.
No independently chosen carrier, marking or fundamental-group map is
substituted in this transfer.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.LiteralCutPi1Transfer

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

private theorem mapOfEq_rfl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) :
    FundamentalGroup.mapOfEq f (rfl : f x = f x) = FundamentalGroup.map f x := by
  apply MonoidHom.ext
  intro p
  simp only [FundamentalGroup.mapOfEq_apply, Path.Homotopic.Quotient.cast_rfl_rfl]
  rfl

private theorem map_comp {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) (x : X) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro p
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map p f) g = Path.Homotopic.Quotient.map p (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem homeomorph_bijective {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    Function.Bijective (FundamentalGroup.map (⟨e, e.continuous⟩ : C(X, Y)) x) := by
  have h := fundamentalGroup_mapOfEq_bijective_of_homotopyEquiv
    e.toHomotopyEquiv x (e x) rfl
  change Function.Bijective
    (FundamentalGroup.mapOfEq (⟨e, e.continuous⟩ : C(X, Y)) rfl) at h
  rwa [mapOfEq_rfl] at h

variable {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
  {N R : Set E} {M S : Set F}

/-- The literal restriction between the original actual carriers. -/
def actualRestriction (f : C(N, M)) (hRN : R ⊆ N)
    (hmaps : ∀ x : R, ((f ⟨x.val, hRN x.property⟩ : M) : F) ∈ S) : C(R, S) where
  toFun x := ⟨(f ⟨x.val, hRN x.property⟩).val, hmaps x⟩
  continuous_toFun := (continuous_subtype_val.comp
    (f.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- The equalities of actual subsets manufacture the restriction's
mapping property directly from the original map on the relative cuts. -/
theorem mapsTo_actual (f : C(N, M)) (hRN : R ⊆ N)
    {P : Set N} {Q : Set M}
    (hR : ((↑) : N → E) ⁻¹' R = P) (hS : ((↑) : M → F) ⁻¹' S = Q)
    (hf : MapsTo f P Q) :
    ∀ x : R, ((f ⟨x.val, hRN x.property⟩ : M) : F) ∈ S := by
  intro x
  exact hS.symm.subset (hf (hR.subset x.property))

def relativeRestriction (f : C(N, M)) {P : Set N} {Q : Set M}
    (hf : MapsTo f P Q) : C(P, Q) where
  toFun x := ⟨f x.val, hf x.property⟩
  continuous_toFun := (f.continuous.comp continuous_subtype_val).subtype_mk _

/-- Transfer the original map's isomorphism from the relative closed
cut to the actual finite cut carrier, at every actual basepoint. -/
theorem actual_restriction_bijective (f : C(N, M)) (hRN : R ⊆ N) (hSM : S ⊆ M)
    {P : Set N} {Q : Set M}
    (hR : ((↑) : N → E) ⁻¹' R = P) (hS : ((↑) : M → F) ⁻¹' S = Q)
    (hf : MapsTo f P Q)
    (hcut : ∀ x : P, Function.Bijective
      (FundamentalGroup.map (relativeRestriction f hf) x)) :
    ∀ x : R, Function.Bijective (FundamentalGroup.map
      (actualRestriction f hRN (mapsTo_actual f hRN hR hS hf)) x) := by
  let eR : R ≃ₜ P :=
    (ClosedCutCarrierIdentification.subspaceHomeomorph hRN).trans (Homeomorph.setCongr hR)
  let eS : S ≃ₜ Q :=
    (ClosedCutCarrierIdentification.subspaceHomeomorph hSM).trans (Homeomorph.setCongr hS)
  let g := actualRestriction f hRN (mapsTo_actual f hRN hR hS hf)
  let q := relativeRestriction f hf
  let r : C(R, P) := ⟨eR, eR.continuous⟩
  let s : C(S, Q) := ⟨eS, eS.continuous⟩
  have hcomm : q.comp r = s.comp g := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  intro x
  have hcomp := (hcut (eR x)).comp (homeomorph_bijective eR x)
  change Function.Bijective
    ((FundamentalGroup.map q (r x)).comp (FundamentalGroup.map r x)) at hcomp
  rw [map_comp] at hcomp
  have hcomp' : Function.Bijective (FundamentalGroup.map (s.comp g) x) :=
    Eq.mp (congrArg (fun k : C(R, Q) =>
      Function.Bijective (FundamentalGroup.map k x)) hcomm) hcomp
  rw [← map_comp] at hcomp'
  have hs := homeomorph_bijective eS (g x)
  constructor
  · intro a b hab
    apply hcomp'.1
    exact congrArg (FundamentalGroup.map s (g x)) hab
  · intro b
    obtain ⟨a, ha⟩ := hcomp'.2 (FundamentalGroup.map s (g x) b)
    exact ⟨a, hs.1 ha⟩

/-- The same pointwise identifications preserve incompressibility. -/
theorem actual_restriction_injective (f : C(N, M)) (hRN : R ⊆ N) (hSM : S ⊆ M)
    {P : Set N} {Q : Set M}
    (hR : ((↑) : N → E) ⁻¹' R = P) (hS : ((↑) : M → F) ⁻¹' S = Q)
    (hf : MapsTo f P Q)
    (hcut : ∀ x : P, Function.Injective
      (FundamentalGroup.map (relativeRestriction f hf) x)) :
    ∀ x : R, Function.Injective (FundamentalGroup.map
      (actualRestriction f hRN (mapsTo_actual f hRN hR hS hf)) x) := by
  let eR : R ≃ₜ P :=
    (ClosedCutCarrierIdentification.subspaceHomeomorph hRN).trans (Homeomorph.setCongr hR)
  let eS : S ≃ₜ Q :=
    (ClosedCutCarrierIdentification.subspaceHomeomorph hSM).trans (Homeomorph.setCongr hS)
  let g := actualRestriction f hRN (mapsTo_actual f hRN hR hS hf)
  let q := relativeRestriction f hf
  let r : C(R, P) := ⟨eR, eR.continuous⟩
  let s : C(S, Q) := ⟨eS, eS.continuous⟩
  have hcomm : q.comp r = s.comp g := by
    apply ContinuousMap.ext
    intro x
    apply Subtype.ext
    apply Subtype.ext
    rfl
  intro x a b hab
  have hinj := (hcut (eR x)).comp (homeomorph_bijective eR x).1
  change Function.Injective
    ((FundamentalGroup.map q (r x)).comp (FundamentalGroup.map r x)) at hinj
  rw [map_comp] at hinj
  have hinj' : Function.Injective (FundamentalGroup.map (s.comp g) x) :=
    Eq.mp (congrArg (fun k : C(R, Q) =>
      Function.Injective (FundamentalGroup.map k x)) hcomm) hinj
  rw [← map_comp] at hinj'
  exact hinj' (congrArg (FundamentalGroup.map s (g x)) hab)

end RauzyN4.LiteralCutPi1Transfer
