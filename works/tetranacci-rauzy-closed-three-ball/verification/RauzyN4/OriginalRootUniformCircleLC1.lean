import RauzyN4.OriginalRootLC1FromAtlas
import RauzyN4.ControlledCircleFilling

/-! Uniform LC1 has a single radius for all twelve original roots and every
center in them. Every continuous map of the whole actual circle extends to
the closed disk with the same original small-neighborhood bound. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
set_option maxHeartbeats 5000000
variable (E : ∀ i : CoId,Expanded i)

include E in
theorem twelve_root_uniform_loop_control :
    ∀ ε>0,∃ δ>0,δ≤ε ∧ ∀ r : Fin 12,∀ x a : rootContact r,∀ p : Path a a,
      (∀ t : unitInterval,dist (p t) x<δ) →
      ∃ H : p.Homotopy (Path.refl a),∀ t : AllLoopFill.Square,dist (H t) x<ε := by
  intro ε hε
  choose d hd hle hf using (fun r : Fin 12 => RootCovers.uniform_original_root_LC1 E r ε hε)
  let δ := (Finset.univ : Finset (Fin 12)).inf' Finset.univ_nonempty d
  have hδ : 0<δ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr (fun r _ => hd r)
  have hδr (r : Fin 12) : δ≤d r := Finset.inf'_le d (Finset.mem_univ r)
  refine ⟨δ,hδ,(hδr 0).trans (hle 0),?_⟩
  intro r x a p hp
  exact hf r x a p (fun t => lt_of_lt_of_le (hp t) (hδr r))

include E in
theorem twelve_root_uniform_circle_extensions :
    ∀ ε>0,∃ δ>0,δ≤ε ∧ ∀ r : Fin 12,∀ x : rootContact r,
      ∀ f : C(PathDisk.Sphere,rootContact r),
      (∀ z : PathDisk.Sphere,dist (f z) x<δ) →
      ∃ F : C(PathDisk.Disk,rootContact r),
        F.comp (ContinuousMap.inclusion Metric.sphere_subset_closedBall)=f ∧
        ∀ z : PathDisk.Disk,dist (F z) x<ε := by
  intro ε hε
  obtain ⟨δ,hδ,hle,hfill⟩ := twelve_root_uniform_loop_control E ε hε
  refine ⟨δ,hδ,hle,?_⟩
  intro r x f hf
  obtain ⟨H,hH⟩ := hfill r x (f (PathDisk.boundaryPoint 0)) (ControlledCircle.spherePath f)
    (fun t => by rw [ControlledCircle.spherePath_value]; exact hf _)
  exact ControlledCircle.disk_of_controlled_contraction f x ε H hH

include E in
theorem twelve_root_original_value_LC1 :
    ∀ ε>0,∃ δ>0,δ≤ε ∧ ∀ r : Fin 12,∀ x ∈ rootContact r,
      ∀ a : R4,∀ p : Path a a,
      (∀ t : unitInterval,p t ∈ rootContact r ∧ dist (p t) x<δ) →
      ∃ H : p.Homotopy (Path.refl a),∀ t : AllLoopFill.Square,
        H t ∈ rootContact r ∧ dist (H t) x<ε := by
  intro ε hε
  obtain ⟨δ,hδ,hle,hfill⟩ := twelve_root_uniform_loop_control E ε hε
  refine ⟨δ,hδ,hle,?_⟩
  intro r x hx a p hp
  have ha : a ∈ rootContact r := by simpa only [Path.source] using (hp 0).1
  let q : Path (⟨a,ha⟩ : rootContact r) ⟨a,ha⟩ := {
    toFun t := ⟨p t,(hp t).1⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  obtain ⟨H,hH⟩ := hfill r ⟨x,hx⟩ ⟨a,ha⟩ q (fun t => (hp t).2)
  let H' := H.map (⟨Subtype.val,continuous_subtype_val⟩ : C(rootContact r,R4))
  have he : q.map continuous_subtype_val=p := by apply Path.ext; funext t; rfl
  exact ⟨H'.cast he rfl,fun t => ⟨(H t).property,hH t⟩⟩

end RauzyN4.Coloured.Common.OriginalLC1
