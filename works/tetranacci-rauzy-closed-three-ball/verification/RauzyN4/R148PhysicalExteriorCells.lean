import RauzyN4.R148PhysicalAmbientModelCells
import RauzyN4.R148MacroTilingFrontier

/-! The exterior incidence at every frozen level follows from the literal
ancestor grouping and the ordinary globally defined stage coordinates. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148PhysicalExteriorCells

open R148LiteralMacroVertexOracle R148NormalizedMacroRecursion R148GlobalFacetParents
open R148AmbientMacroCover R148MacroTilingFrontier R148PhysicalNormalizedLimits
open R148PhysicalAmbientModelCells BingPhysicalColouredTileTransport R148ActualSphereCompactification

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable def planePower : ℕ → stablePlane ≃ₜ stablePlane
  | 0 => Homeomorph.refl _
  | n+1 => stableAction.trans (planePower n)

theorem planePower_apply (n : ℕ) (x : stablePlane) : (planePower n x).val = (H^[n]) x.val := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact ih (stableAction x)

def planeChart (n : ℕ) : stablePlane ≃ₜ E3 := (planePower n).trans planeEuclideanHomeomorph

theorem planeChart_apply (n : ℕ) (x : stablePlane) :
    planeChart n x = BingPhysicalColouredTileTransport.toEuclidean ((H^[n]) x.val) :=
  (toEuclidean_on_plane (planePower n x)).symm.trans (congrArg BingPhysicalColouredTileTransport.toEuclidean (planePower_apply n x))

theorem image_body (s : ValidAddress) (n j : ℕ) :
    planeChart (j+n) '' body n s.val = physicalNormalized s.val n j := by
  ext y
  constructor
  · rintro ⟨w,hw,rfl⟩
    have raw := ((mem_body_iff n s.val w).mp hw).2
    refine ⟨_,⟨(H^[n]) w.val,⟨w.val,raw,rfl⟩,rfl⟩,?_⟩
    rw [planeChart_apply,Function.iterate_add_apply]
  · rintro ⟨_,⟨_,⟨w,hw,rfl⟩,rfl⟩,rfl⟩
    have stable : w ∈ stablePlane := by
      obtain ⟨x,_,rfl⟩ := hw
      exact total_P x
    refine ⟨⟨w,stable⟩,(mem_body_iff n s.val _).mpr ⟨s.property,hw⟩,?_⟩
    rw [planeChart_apply,Function.iterate_add_apply]

/-- The three fine generations are the final three generations of the same
ancestor chain, exactly as used in the normalized macro-three model. -/
theorem body_group_three (s : MacroAddress) (d : ℕ) :
    body (d+3) s = group 3 {a : MacroAddress | ancestor a d = s} := by
  ext x
  constructor
  · rintro ⟨t,ht,hx⟩
    exact ⟨ancestor t 3,ht,t,rfl,hx⟩
  · rintro ⟨a,ha,t,ht,hx⟩
    refine ⟨t,?_,hx⟩
    change ancestor (ancestor t 3) d = s
    rw [ht]
    exact ha

private theorem image_trans_inverse {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (p : X ≃ₜ Z) (f : Y ≃ₜ Z) (U : Set X) :
    (p.trans f.symm) '' U = f ⁻¹' (p '' U) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,hx,(f.apply_symm_apply (p x)).symm⟩
  · rintro ⟨x,hx,eq⟩
    refine ⟨x,hx,?_⟩
    change f.symm (p x) = y
    rw [eq,f.symm_apply_apply]

/-- For a single actual ambient stage, the old root equality implies every
frontier point meets one valid exterior cell, including at multiway corners.
No separation or regularity of any physical limit tile is used. -/
theorem exterior_of_root_image (f : E3 ≃ₜ E3) (root : ValidAddress) (B : Set E3) (d : ℕ)
    (image : f '' B = physicalNormalized root.val (d+3) 0) :
    ∀ y ∈ frontier B, ∃ s : ValidAddress, y ∈ f ⁻¹' physicalNormalized s.val 3 d ∧
      (f ⁻¹' physicalNormalized s.val 3 d) ∩ B ⊆ frontier B := by
  let J := {a : MacroAddress | ancestor a d = root.val}
  let e : stablePlane ≃ₜ E3 := (planeChart (d+3)).trans f.symm
  have cells (s : ValidAddress) : e '' body 3 s.val = f ⁻¹' physicalNormalized s.val 3 d :=
    (image_trans_inverse (planeChart (d+3)) f (body 3 s.val)).trans
      (congrArg (fun t : Set E3 => f ⁻¹' t) (image_body s 3 d))
  have whole : e '' group 3 J = B := by
    have raw : planeChart (d+3) '' body (d+3) root.val = physicalNormalized root.val (d+3) 0 := by
      simpa only [Nat.zero_add] using image_body root (d+3) 0
    rw [← body_group_three root.val d]
    change ((planeChart (d+3)).trans f.symm) '' body (d+3) root.val = B
    rw [image_trans_inverse,raw,← image,f.injective.preimage_image]
  have wall : e '' frontier (group 3 J) = frontier B := (e.image_frontier _).trans (congrArg frontier whole)
  intro y hy
  obtain ⟨v,hv,ev⟩ := wall.symm.subset hy
  obtain ⟨s,hout,hvs⟩ := ((frontier_group 3 J).subset hv).2
  let t : ValidAddress := ⟨s,((mem_body_iff 3 s v).mp hvs).1⟩
  refine ⟨t,(cells t).subset ⟨v,hvs,ev⟩,?_⟩
  rintro z ⟨hz,hB⟩
  obtain ⟨q,hq,eq⟩ := (cells t).symm.subset hz
  obtain ⟨u,hu,eu⟩ := whole.symm.subset hB
  have qu : q = u := e.injective (eq.trans eu.symm)
  have inside : q ∈ group 3 J := qu.symm ▸ hu
  exact wall.subset ⟨q,(frontier_group 3 J).symm.subset ⟨inside,⟨s,hout,hq⟩⟩,eq⟩

end RauzyN4.R148PhysicalExteriorCells
