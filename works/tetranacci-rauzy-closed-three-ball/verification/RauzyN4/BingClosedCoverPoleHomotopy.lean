import RauzyN4.BingSeamLiftObstruction

noncomputable section
open Set Metric Topology Classical
open scoped ContinuousMap

namespace RauzyN4.BingClosedCoverPoleHomotopy
open BingOriginalSphereRetraction
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1200000

private instance rankThree : Fact (Module.finrank ℝ E = 2+1) := ⟨by simp [E]⟩

/-- Interpolate in the chart omitting the chosen pole. -/
private def blend (p : S2) (t : unitInterval) (u v : S2) : S2 :=
  let k := stereographic' 2 p
  k.symm (AffineMap.lineMap (k u) (k v) (t : ℝ))

private theorem blend_zero (p u v : S2) (hu : u ≠ p) : blend p 0 u v = u := by
  change (stereographic' 2 p).symm (AffineMap.lineMap ((stereographic' 2 p) u) ((stereographic' 2 p) v) (0 : ℝ)) = u
  rw [AffineMap.lineMap_apply_zero]
  exact (stereographic' 2 p).left_inv ((stereographic'_source p).symm.subset hu)

private theorem blend_one (p u v : S2) (hv : v ≠ p) : blend p 1 u v = v := by
  change (stereographic' 2 p).symm (AffineMap.lineMap ((stereographic' 2 p) u) ((stereographic' 2 p) v) (1 : ℝ)) = v
  rw [AffineMap.lineMap_apply_one]
  exact (stereographic' 2 p).left_inv ((stereographic'_source p).symm.subset hv)

private theorem blend_same (p u : S2) (t : unitInterval) (hu : u ≠ p) :
    blend p t u u = u := by
  simp only [blend, AffineMap.lineMap_same_apply]
  exact (stereographic' 2 p).left_inv ((stereographic'_source p).symm.subset hu)

private theorem continuousOn_blend {X : Type*} [TopologicalSpace X]
    (p : S2) (f g : C(X,S2)) (W : Set (unitInterval × X))
    (hf : ∀ z ∈ W, f z.2 ≠ p) (hg : ∀ z ∈ W, g z.2 ≠ p) :
    ContinuousOn (fun z : unitInterval × X => blend p z.1 (f z.2) (g z.2)) W := by
  let k := stereographic' 2 p
  have a : ContinuousOn (fun z : unitInterval × X => k (f z.2)) W :=
    k.continuousOn.comp (f.continuous.comp continuous_snd).continuousOn
      (fun z hz => (stereographic'_source p).symm.subset (hf z hz))
  have b : ContinuousOn (fun z : unitInterval × X => k (g z.2)) W :=
    k.continuousOn.comp (g.continuous.comp continuous_snd).continuousOn
      (fun z hz => (stereographic'_source p).symm.subset (hg z hz))
  have u : ContinuousOn (fun z : unitInterval × X => (z.1 : ℝ)) W :=
    (continuous_subtype_val.comp continuous_fst).continuousOn
  have v : ContinuousOn (fun z : unitInterval × X => (1 - (z.1 : ℝ)) • k (f z.2) +
      (z.1 : ℝ) • k (g z.2)) W := ((continuousOn_const.sub u).smul a).add (u.smul b)
  apply k.symm.continuousOn.comp _ (fun _ _ => (stereographic'_target p).symm.subset (mem_univ _))
  simpa only [AffineMap.lineMap_apply_module] using v

/-- Two maps into the sphere that agree on the common part of a closed cover, and on each
piece both omit one fixed point of the target, are homotopic. The homotopy is stationary at
every source point where the two maps already agree. No level structure is assumed. -/
theorem homotopy_of_closed_cover {X : Type*} [TopologicalSpace X] (f g : C(X,S2))
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (cover : A ∪ B = univ) (lo hi : S2)
    (fA : ∀ x ∈ A, f x ≠ lo) (gA : ∀ x ∈ A, g x ≠ lo)
    (fB : ∀ x ∈ B, f x ≠ hi) (gB : ∀ x ∈ B, g x ≠ hi)
    (heq : ∀ x ∈ A ∩ B, g x = f x) :
    ∃ H : f.Homotopy g, ∀ x : X, g x = f x → ∀ t : unitInterval, H (t,x) = f x := by
  let φ : unitInterval × X → S2 := fun z =>
    if z.2 ∈ A then blend lo z.1 (f z.2) (g z.2) else blend hi z.1 (f z.2) (g z.2)
  let SA : Set (unitInterval × X) := Prod.snd ⁻¹' A
  let SB : Set (unitInterval × X) := Prod.snd ⁻¹' B
  have inB (x : X) (hx : x ∉ A) : x ∈ B :=
    (cover.symm.subset (mem_univ x)).resolve_left hx
  have cA : ContinuousOn φ SA :=
    (continuousOn_blend lo f g SA (fun z hz => fA _ hz) (fun z hz => gA _ hz)).congr
      (fun z hz => if_pos hz)
  have cB : ContinuousOn φ SB := by
    refine (continuousOn_blend hi f g SB (fun z hz => fB _ hz) (fun z hz => gB _ hz)).congr ?_
    intro z hz
    by_cases hz' : z.2 ∈ A
    · have he := heq z.2 ⟨hz',hz⟩
      change (if z.2 ∈ A then blend lo z.1 (f z.2) (g z.2) else blend hi z.1 (f z.2) (g z.2)) =
        blend hi z.1 (f z.2) (g z.2)
      rw [if_pos hz',he,blend_same lo _ _ (fA _ hz'),blend_same hi _ _ (fB _ hz)]
    · exact if_neg hz'
  have hc : Continuous φ := by
    rw [← continuousOn_univ]
    have hu : SA ∪ SB = univ := by
      change Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' B = univ
      rw [← preimage_union,cover,preimage_univ]
    exact hu ▸ cA.union_of_isClosed cB (hA.preimage continuous_snd) (hB.preimage continuous_snd)
  refine ⟨⟨⟨φ,hc⟩,?_,?_⟩,?_⟩
  · intro x
    change (if x ∈ A then blend lo 0 (f x) (g x) else blend hi 0 (f x) (g x)) = f x
    by_cases hx : x ∈ A
    · rw [if_pos hx,blend_zero lo _ _ (fA x hx)]
    · rw [if_neg hx,blend_zero hi _ _ (fB x (inB x hx))]
  · intro x
    change (if x ∈ A then blend lo 1 (f x) (g x) else blend hi 1 (f x) (g x)) = g x
    by_cases hx : x ∈ A
    · rw [if_pos hx,blend_one lo _ _ (gA x hx)]
    · rw [if_neg hx,blend_one hi _ _ (gB x (inB x hx))]
  · intro x hx t
    change (if x ∈ A then blend lo t (f x) (g x) else blend hi t (f x) (g x)) = f x
    by_cases hxA : x ∈ A
    · rw [if_pos hxA,hx,blend_same lo _ _ (fA x hxA)]
    · rw [if_neg hxA,hx,blend_same hi _ _ (fB x (inB x hxA))]

/-- A modification supported in one closed set, on which the old and the new map omit a
common target point, is a homotopy that never moves a source point outside that set. -/
theorem homotopy_of_closed_support {X : Type*} [TopologicalSpace X] (f g : C(X,S2))
    (A B : Set X) (hA : IsClosed A) (hB : IsClosed B) (cover : A ∪ B = univ) (lo : S2)
    (fA : ∀ x ∈ A, f x ≠ lo) (gA : ∀ x ∈ A, g x ≠ lo) (heq : ∀ x ∈ B, g x = f x) :
    ∃ H : f.Homotopy g, ∀ x : X, g x = f x → ∀ t : unitInterval, H (t,x) = f x := by
  let φ : unitInterval × X → S2 := fun z =>
    if z.2 ∈ A then blend lo z.1 (f z.2) (g z.2) else f z.2
  let SA : Set (unitInterval × X) := Prod.snd ⁻¹' A
  let SB : Set (unitInterval × X) := Prod.snd ⁻¹' B
  have inB (x : X) (hx : x ∉ A) : x ∈ B :=
    (cover.symm.subset (mem_univ x)).resolve_left hx
  have cA : ContinuousOn φ SA :=
    (continuousOn_blend lo f g SA (fun z hz => fA _ hz) (fun z hz => gA _ hz)).congr
      (fun z hz => if_pos hz)
  have cB : ContinuousOn φ SB := by
    refine ((f.continuous.comp continuous_snd).continuousOn).congr ?_
    intro z hz
    by_cases hz' : z.2 ∈ A
    · change (if z.2 ∈ A then blend lo z.1 (f z.2) (g z.2) else f z.2) = f z.2
      rw [if_pos hz',heq z.2 hz,blend_same lo _ _ (fA _ hz')]
    · exact if_neg hz'
  have hc : Continuous φ := by
    rw [← continuousOn_univ]
    have hu : SA ∪ SB = univ := by
      change Prod.snd ⁻¹' A ∪ Prod.snd ⁻¹' B = univ
      rw [← preimage_union,cover,preimage_univ]
    exact hu ▸ cA.union_of_isClosed cB (hA.preimage continuous_snd) (hB.preimage continuous_snd)
  refine ⟨⟨⟨φ,hc⟩,?_,?_⟩,?_⟩
  · intro x
    change (if x ∈ A then blend lo 0 (f x) (g x) else f x) = f x
    by_cases hx : x ∈ A
    · rw [if_pos hx,blend_zero lo _ _ (fA x hx)]
    · rw [if_neg hx]
  · intro x
    change (if x ∈ A then blend lo 1 (f x) (g x) else f x) = g x
    by_cases hx : x ∈ A
    · rw [if_pos hx,blend_one lo _ _ (gA x hx)]
    · rw [if_neg hx,heq x (inB x hx)]
  · intro x hx t
    change (if x ∈ A then blend lo t (f x) (g x) else f x) = f x
    by_cases hxA : x ∈ A
    · rw [if_pos hxA,hx,blend_same lo _ _ (fA x hxA)]
    · rw [if_neg hxA]

end RauzyN4.BingClosedCoverPoleHomotopy
