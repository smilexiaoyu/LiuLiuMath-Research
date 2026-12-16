import RauzyN4.AnnularAmalgamDescent

/-! Naturality for actual amalgam diagrams with different, isomorphic
overlap groups.  This is the form used by an actual continuous map of
two open covers. -/

noncomputable section
open Set Classical

namespace RauzyN4.AnnularAmalgamDescent

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {ι H H' : Type*} {G B : ι → Type*}
  [Group H] [Group H'] [∀ i, Group (G i)] [∀ i, Group (B i)]
  (φ : ∀ i, H →* G i) (ψ : ∀ i, H' →* B i)
  (e : H' →* H) (f : ∀ i, B i →* G i)
  (hcomm : ∀ i, (f i).comp (ψ i) = (φ i).comp e)

/-- The actual pushout map induced by the overlap map and the maps
of the actual pieces. -/
def inducedMapAlongEdges : Monoid.PushoutI ψ →* Monoid.PushoutI φ :=
  Monoid.PushoutI.lift (fun i => (Monoid.PushoutI.of (φ := φ) i).comp (f i))
    ((Monoid.PushoutI.base φ).comp e) (by
      intro i
      ext h
      change Monoid.PushoutI.of i (f i (ψ i h)) = Monoid.PushoutI.base φ (e h)
      rw [show f i (ψ i h) = φ i (e h) from DFunLike.congr_fun (hcomm i) h]
      exact Monoid.PushoutI.of_apply_eq_base φ i (e h))

@[simp] theorem inducedMapAlongEdges_of (i : ι) (g : B i) :
    inducedMapAlongEdges φ ψ e f hcomm (Monoid.PushoutI.of i g) =
      Monoid.PushoutI.of i (f i g) := by
  simp [inducedMapAlongEdges]

@[simp] theorem inducedMapAlongEdges_base (h : H') :
    inducedMapAlongEdges φ ψ e f hcomm (Monoid.PushoutI.base ψ h) =
      Monoid.PushoutI.base φ (e h) := by
  simp [inducedMapAlongEdges]

theorem surjective_factors_of_surjective_edge_and_pushout_maps
    (hφ : ∀ i, Function.Injective (φ i)) (he : Function.Surjective e)
    (hwhole : Function.Surjective (inducedMapAlongEdges φ ψ e f hcomm)) :
    ∀ i, Function.Surjective (f i) := by
  let S : ∀ i, Subgroup (G i) := fun i => (f i).range
  have hS : ∀ i h, φ i h ∈ S i := by
    intro i h
    obtain ⟨a, rfl⟩ := he h
    exact ⟨ψ i a, DFunLike.congr_fun (hcomm i) a⟩
  have hrange : ∀ x : Monoid.PushoutI ψ,
      inducedMapAlongEdges φ ψ e f hcomm x ∈ (subgroupInclusion φ S hS).range := by
    intro x
    induction x using Monoid.PushoutI.induction_on with
    | of i g =>
        refine ⟨Monoid.PushoutI.of i ⟨f i g, ⟨g, rfl⟩⟩, ?_⟩
        rw [subgroupInclusion_of, inducedMapAlongEdges_of]
    | base h =>
        exact ⟨Monoid.PushoutI.base (subgroupDiagram φ S hS) (e h),
          (subgroupInclusion_base φ S hS (e h)).trans
            (inducedMapAlongEdges_base φ ψ e f hcomm h).symm⟩
    | mul x y hx hy =>
        rw [map_mul]
        exact (subgroupInclusion φ S hS).range.mul_mem hx hy
  intro i g
  obtain ⟨x, hx⟩ := hwhole (Monoid.PushoutI.of i g)
  exact (of_mem_subgroupInclusion_range_iff φ S hS hφ i g).mp (hx ▸ hrange x)

/-- The actual overlap map and whole map being isomorphisms force
each actual piece map to be an isomorphism. -/
theorem bijective_factors_of_bijective_edge_and_pushout_maps
    (hφ : ∀ i, Function.Injective (φ i)) (he : Function.Bijective e)
    (hwhole : Function.Bijective (inducedMapAlongEdges φ ψ e f hcomm)) :
    ∀ i, Function.Bijective (f i) := by
  have hψ : ∀ i, Function.Injective (ψ i) := by
    intro i a b hab
    apply he.1
    apply hφ i
    exact (DFunLike.congr_fun (hcomm i) a).symm.trans
      ((congrArg (f i) hab).trans (DFunLike.congr_fun (hcomm i) b))
  intro i
  refine ⟨?_, surjective_factors_of_surjective_edge_and_pushout_maps
    φ ψ e f hcomm hφ he.2 hwhole.2 i⟩
  intro a b hab
  apply Monoid.PushoutI.of_injective hψ i
  apply hwhole.1
  rw [inducedMapAlongEdges_of, inducedMapAlongEdges_of, hab]

end RauzyN4.AnnularAmalgamDescent
