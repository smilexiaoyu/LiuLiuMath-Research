import RauzyN4.FinitelyPresentedOriginalMapLift

/-! Relative finite-presentation lifting.  A lift can be made to agree with
a prescribed actual root map on the whole finitely generated root group,
at one common later original layer.  Agreement only after projection to the
end is not substituted for this exact same-stage triangle. -/
noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology
namespace RauzyN4.RelativeFinitelyPresentedOriginalMapLift
open SphericalCoreDomains OriginalPLSurfaceCore OriginalComplementComponents
open OriginalSurfaceCoreExhaustion OriginalIncompressibleEndSurfaces
open OriginalLayerExhaustion OriginalLayerMaps OriginalEndLayerKernel OriginalEndPi1Goal
open FinitelyPresentedOriginalMapLift
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- Equality of maps from an FG source is detected in one later original
layer, because finitely many generator relations suffice. -/
theorem fg_maps_eventually_equal
    (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m n : ℕ) (i : Index O)
    (b : layer O hO p hp m n i)
    {H : Type*} [Group H] [Group.FG H]
    (u v : H →* FundamentalGroup (layer O hO p hp m n i) b)
    (he : (branchMap O hO p hp m n i b).comp u =
      (branchMap O hO p hp m n i b).comp v) :
    ∃ k : ℕ, ∃ hnk : n ≤ k,
      (transitionMap O hO p hp m n i b k hnk).comp u =
      (transitionMap O hO p hp m n i b k hnk).comp v := by
  obtain ⟨S, hS, hSf⟩ := Group.fg_iff.mp (inferInstance : Group.FG H)
  let w : H → FundamentalGroup (layer O hO p hp m n i) b :=
    fun a => u a * (v a)⁻¹
  have hw : w '' S ⊆ (branchMap O hO p hp m n i b).ker := by
    rintro g ⟨a, _, rfl⟩
    have ha := DFunLike.congr_fun he a
    change branchMap O hO p hp m n i b (u a) =
      branchMap O hO p hp m n i b (v a) at ha
    change branchMap O hO p hp m n i b (w a) = 1
    simp only [w, map_mul, map_inv, ha, mul_inv_cancel]
  obtain ⟨k, hnk, hk⟩ := finite_kernel_batch O hO p hp m n i b
    (w '' S) (hSf.image w) hw
  refine ⟨k, hnk, MonoidHom.eq_of_eqOn_dense hS ?_⟩
  intro a ha
  have hh := hk (w a) ⟨a, ha, rfl⟩
  apply mul_inv_eq_one.mp
  simpa only [w, MonoidHom.comp_apply, map_mul, map_inv] using hh

/-- A finite-presentation lift retaining the entire prescribed root map.
The two conclusions concern the same literal later stage and basepoint. -/
theorem original_relative_map_lifts
    (O : Set SphereThree) (hO : ControlledDomain O)
    (p : SphereThree) (hp : p ∉ O) (m n : ℕ) (i : Index O)
    (b : layer O hO p hp m n i)
    (hcap : LayerCapture (core O hO p hp m) (core O hO p hp n) i)
    {H P : Type*} [Group H] [Group.FG H] [Group P] [Group.IsFinitelyPresented P]
    (a : H →* FundamentalGroup (layer O hO p hp m n i) b)
    (β : H →* P)
    (f : P →* FundamentalGroup (closedEndBranch (core O hO p hp m) i)
      (layerToBranch (core O hO p hp m) (core O hO p hp n) i b))
    (ht : f.comp β = (branchMap O hO p hp m n i b).comp a) :
    ∃ k : ℕ, ∃ hnk : n ≤ k,
      ∃ s : P →* FundamentalGroup (layer O hO p hp m k i)
        (laterLayerInclusion O hO p hp m hnk i b),
      (FundamentalGroup.map
        (layerToBranch (core O hO p hp m) (core O hO p hp k) i)
        (laterLayerInclusion O hO p hp m hnk i b)).comp s = f ∧
      s.comp β = (transitionMap O hO p hp m n i b k hnk).comp a := by
  obtain ⟨k, hnk, s, hs⟩ := original_map_lifts O hO p hp m n i b hcap f
  let bk := laterLayerInclusion O hO p hp m hnk i b
  let τ := transitionMap O hO p hp m n i b k hnk
  have he : (branchMap O hO p hp m k i bk).comp (s.comp β) =
      (branchMap O hO p hp m k i bk).comp (τ.comp a) := by
    ext z
    change branchMap O hO p hp m k i bk (s (β z)) =
      branchMap O hO p hp m k i bk (τ (a z))
    calc
      _ = f (β z) := DFunLike.congr_fun hs (β z)
      _ = branchMap O hO p hp m n i b (a z) := DFunLike.congr_fun ht z
      _ = _ := (actual_map_naturality O hO p hp m n i b k hnk (a z)).symm
  obtain ⟨l, hkl, hl⟩ := fg_maps_eventually_equal O hO p hp m k i bk
    (s.comp β) (τ.comp a) he
  let σ := transitionMap O hO p hp m k i bk l hkl
  refine ⟨l, hnk.trans hkl, σ.comp s, ?_, ?_⟩
  · ext z
    change branchMap O hO p hp m l i
      (laterLayerInclusion O hO p hp m hkl i bk) (σ (s z)) = f z
    calc
      _ = branchMap O hO p hp m k i bk (s z) :=
        actual_map_naturality O hO p hp m k i bk l hkl (s z)
      _ = f z := DFunLike.congr_fun hs z
  · ext z
    have hz := DFunLike.congr_fun hl z
    change σ (s (β z)) = σ (τ (a z)) at hz
    change σ (s (β z)) = transitionMap O hO p hp m n i b l (hnk.trans hkl) (a z)
    refine hz.trans ?_
    induction a z using Path.Homotopic.Quotient.ind with
    | mk q => rfl

end RauzyN4.RelativeFinitelyPresentedOriginalMapLift
