import RauzyN4.BingPuncturedDiskAttachmentHomotopy
import RauzyN4.BingOpenPolyhedronMapApproximation
import RauzyN4.BingPAImageDiskInteriorAvoidance
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies

/-!
Research candidate; native elaboration and foundation audit are pending.

Every actual continuous loop in an open part of a disk attachment has
an actual retained-part representative.  The whole homotopy is confined
to that original open part together with the one actual attached disk.
The PA approximation, the point avoided by its complete image, and the
rim-fixed disk homotopy are all produced inside this proof.

In particular the original continuous loop may fill the attached disk.
No point is chosen outside that original loop.  The missing point is
chosen only after the domain-preserving PA approximation, using the
actual one-dimensional source complex.
-/

noncomputable section
open Set Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingDiskAttachmentLoopReduction

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3600000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A continuous loop in the new attachment is homotoped to the actual
retained part; only the actual replacement disk is added to its domain. -/
theorem exists_retained_loop_with_disk_controlled_homotopy
    {P F J V : Set E} (hP : IsPolyhedron P) (hV : IsOpen V)
    {f : (Fin 3 → ℝ) → E}
    (hf : IsPLHomeomorphOn f (stdSimplex ℝ (Fin 3)) F)
    (hfJ : f '' stdSimplexBoundary 2 = J) (hPF : P ∩ F = J)
    (gamma : C(loopCircle, ↥((P ∪ F) ∩ V))) :
    ∃ (beta : C(loopCircle, ↥(P ∩ (V ∪ F))))
      (H : C(unitInterval × loopCircle, ↥((P ∪ F) ∩ (V ∪ F)))),
      (∀ x : loopCircle, (H (0, x) : E) = gamma x) ∧
      ∀ x : loopCircle, (H (1, x) : E) = beta x := by
  classical
  have hC : IsPLSphere 1 (stdSimplexBoundary 2 : Set (Fin 3 → ℝ)) := by
    simpa only [simplexBoundary_stdVertices_space] using isPLSphere_simplexBoundary_std 1
  obtain ⟨K, hKfin, hKspace⟩ := hC.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hKfin.to_subtype
  have hK : IsPLSphere 1 K.space := hKspace.symm ▸ hC
  obtain ⟨c⟩ := nonempty_homeomorph_loopCircle_of_isPLSphere_one hK
  let gammaK : C(↥K.space, ↥((P ∪ F) ∩ V)) :=
    gamma.comp (c.symm : C(↥K.space, loopCircle))
  let u : (Fin 3 → ℝ) → E := fun x =>
    if hx : x ∈ K.space then (gammaK ⟨x, hx⟩ : E) else 0
  have huval (x : K.space) : u x = (gammaK x : E) := by
    simp only [u, dif_pos x.property]
  have hu : ContinuousOn u K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : K.space.domRestrict u = fun x => (gammaK x : E) := funext huval
    rw [heq]
    exact continuous_subtype_val.comp gammaK.continuous
  have humap : MapsTo u K.space ((P ∪ F) ∩ V) := by
    intro x hx
    rw [huval ⟨x, hx⟩]
    exact (gammaK ⟨x, hx⟩).property
  have hPFpoly : IsPolyhedron (P ∪ F) :=
    hP.union (show IsPLBall 2 F from ⟨f, hf⟩).isPolyhedron
  obtain ⟨g, Happrox, hg, hgmap, _hgclose, happrox0, happrox1, _happroxclose⟩ :=
    BingOpenPolyhedronMapApproximation.exists_open_polyhedron_map_approximation
      K hPFpoly hV u hu humap zero_lt_one
  obtain ⟨a, ha, hga⟩ :=
    BingPAImageDiskInteriorAvoidance.exists_disk_interior_point_avoiding_one_dimensional_PA_image
      K (fun s hs => card_le_of_isPLSphere K hK hs) g hg hf
  obtain ⟨R, Hdisk, hHdisk0, hHdisk1, _hRfix, _hHfix, htrack⟩ :=
    BingPuncturedDiskAttachmentHomotopy.exists_retained_homotopy_of_punctured_disk_attachment
      hP.isClosed hf hfJ hPF ⟨ha.1, fun hx => ha.2 (hfJ.symm.subset hx)⟩
  let X := ↥((P ∪ F) \ {a})
  let Z := ↥((P ∪ F) ∩ (V ∪ F))
  let gK : C(↥K.space, E) := ⟨fun x => g x, hg.continuousOn.domRestrict⟩
  have hgavoid (x : K.space) : g x ≠ a := by
    intro h
    exact hga ⟨x, x.property, h⟩
  let delta : C(loopCircle, X) :=
    ⟨fun z => ⟨g (c z), (hgmap (c z).property).1, hgavoid (c z)⟩,
      (gK.continuous.comp c.continuous).subtype_mk _⟩
  have hbetamem (z : loopCircle) : (R (delta z) : E) ∈ V ∪ F := by
    have ht := htrack 1 (delta z)
    rw [hHdisk1] at ht
    rcases ht with heq | hF
    · rw [heq]
      exact Or.inl (hgmap (c z).property).2
    · exact Or.inr hF
  let beta : C(loopCircle, ↥(P ∩ (V ∪ F))) :=
    ⟨fun z => ⟨R (delta z), (R (delta z)).property, hbetamem z⟩,
      (continuous_subtype_val.comp (R.continuous.comp delta.continuous)).subtype_mk _⟩
  let gammaZ : C(loopCircle, Z) :=
    ⟨fun z => ⟨gamma z, (gamma z).property.1, Or.inl (gamma z).property.2⟩,
      (continuous_subtype_val.comp gamma.continuous).subtype_mk _⟩
  let deltaZ : C(loopCircle, Z) :=
    ⟨fun z => ⟨g (c z), (hgmap (c z).property).1, Or.inl (hgmap (c z).property).2⟩,
      (gK.continuous.comp c.continuous).subtype_mk _⟩
  let betaZ : C(loopCircle, Z) :=
    ⟨fun z => ⟨beta z, Or.inl (beta z).property.1, (beta z).property.2⟩,
      (continuous_subtype_val.comp beta.continuous).subtype_mk _⟩
  have huc (z : loopCircle) : u (c z) = (gamma z : E) := by
    rw [huval (c z)]
    change (gamma (c.symm (c z)) : E) = (gamma z : E)
    rw [c.symm_apply_apply]
  let HA : ContinuousMap.Homotopy gammaZ deltaZ :=
    { toFun := fun z => ⟨Happrox (z.1, c z.2),
        (Happrox (z.1, c z.2)).property.1, Or.inl (Happrox (z.1, c z.2)).property.2⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (Happrox.continuous.comp
          (continuous_fst.prodMk (c.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun z => Subtype.ext ((happrox0 (c z)).trans (huc z))
      map_one_left := fun z => Subtype.ext (happrox1 (c z)) }
  have hmove (z : unitInterval × loopCircle) :
      (Hdisk (z.1, delta z.2) : E) ∈ (P ∪ F) ∩ (V ∪ F) := by
    refine ⟨(Hdisk (z.1, delta z.2)).property, ?_⟩
    rcases htrack z.1 (delta z.2) with heq | hF
    · rw [heq]
      exact Or.inl (hgmap (c z.2).property).2
    · exact Or.inr hF
  let HB : ContinuousMap.Homotopy deltaZ betaZ :=
    { toFun := fun z => ⟨Hdisk (z.1, delta z.2), hmove z⟩
      continuous_toFun :=
        (continuous_subtype_val.comp (Hdisk.continuous.comp
          (continuous_fst.prodMk (delta.continuous.comp continuous_snd)))).subtype_mk hmove
      map_zero_left := fun z => Subtype.ext (hHdisk0 (delta z))
      map_one_left := fun z => Subtype.ext (hHdisk1 (delta z)) }
  obtain ⟨HC⟩ := (show gammaZ.Homotopic deltaZ from ⟨HA⟩).trans
    (show deltaZ.Homotopic betaZ from ⟨HB⟩)
  refine ⟨beta, ⟨fun z => HC z, HC.continuous⟩, ?_, ?_⟩
  · intro z
    exact congrArg Subtype.val (HC.apply_zero z)
  · intro z
    exact congrArg Subtype.val (HC.apply_one z)

end RauzyN4.BingDiskAttachmentLoopReduction
