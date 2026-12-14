/-
Copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license.

The same original full legal hull, with its ordinary local matching
topology and literal R² anchor translation, is the diagonal quotient.
-/
import NativeTopology
import NativeOmegaQ

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace Pisot79.Native

open Pisot79.Rule
open Set Topology

def nativeQuotientMap : OmegaQ → Omega :=
  Quotient.lift nativeMap (by
    intro p q hpq
    obtain ⟨g,hg⟩ := hpq
    exact ((nativeMap_fibres q p).mpr ⟨g,hg⟩).symm)

@[simp] theorem nativeQuotientMap_project (p : X × X) :
    nativeQuotientMap (quotientMap p) = nativeMap p := rfl

theorem continuous_nativeQuotientMap : Continuous nativeQuotientMap :=
  quotientMap_isQuotientMap.continuous_iff.mpr continuous_nativeMap

theorem nativeQuotientMap_bijective : Function.Bijective nativeQuotientMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        intro h
        obtain ⟨g,hg⟩ := (nativeMap_fibres p q).mp h
        apply Quotient.sound
        exact (MulAction.orbitRel G (X × X)).symm ⟨g,hg⟩
  · intro T
    obtain ⟨p,hp⟩ := nativeMap_surjective T
    exact ⟨quotientMap p,hp⟩

def nativeHomeomorph : OmegaQ ≃ₜ Omega :=
  (show Continuous (Equiv.ofBijective nativeQuotientMap nativeQuotientMap_bijective) from
    continuous_nativeQuotientMap).homeoOfEquivCompactToT2

@[simp] theorem nativeHomeomorph_project (p : X × X) :
    nativeHomeomorph (quotientMap p) = nativeMap p := rfl

theorem nativeHomeomorph_physical (t : Plane) (q : OmegaQ) :
    nativeHomeomorph (t +ᵥ q) = t +ᵥ nativeHomeomorph q := by
  induction q using Quotient.inductionOn with
  | _ p =>
    change nativeHomeomorph (t +ᵥ quotientMap (p.1,p.2)) =
      t +ᵥ nativeHomeomorph (quotientMap (p.1,p.2))
    rw [← quotientMap_physical t p.1 p.2,nativeHomeomorph_project,nativeHomeomorph_project]
    exact nativeMap_physical t p.1 p.2

instance : SecondCountableTopology Omega := nativeHomeomorph.symm.secondCountableTopology

theorem nativeHomeomorph_symm_physical (t : Plane) (T : Omega) :
    nativeHomeomorph.symm (t +ᵥ T) = t +ᵥ nativeHomeomorph.symm T := by
  apply nativeHomeomorph.injective
  rw [nativeHomeomorph.apply_symm_apply,nativeHomeomorph_physical,
    nativeHomeomorph.apply_symm_apply]

#print axioms nativeHomeomorph
#print axioms nativeHomeomorph_physical

end Pisot79.Native
