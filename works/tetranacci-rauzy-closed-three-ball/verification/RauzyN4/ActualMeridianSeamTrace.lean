import RauzyN4.ActualAnnularMeridian

/-!
The actual meridian disk meets the literal re-gluing seam in exactly
two disjoint PL arcs.  These are the two specified subarcs of the
original complementary crossing; no new choice of seam or disk is
made in this module.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualAnnularMeridian

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

variable {N : Geometry.SimplicialComplex ℝ E} {U : Set E}
  {f : (Fin 3 → ℝ) × ℝ → E}
  {C : RelativeAnnulusCutCore.Data N (f '' Cylinder) U}
  {S : RelativeAnnulusSeam.Coordinates C}

/-- The intersection is with the actual cut seam `W ∩ R`. -/
theorem Data.disk_seam (D : Data S) :
    D.disk ∩ (C.neighborhood.space ∩ C.remainder.space) =
      (fun t : ℝ => S.complementMap (D.base, t)) '' Icc (0 : ℝ) S.lowerLevel ∪
      (fun t : ℝ => S.complementMap (D.base, t)) '' Icc S.upperLevel (1 : ℝ) := by
  let β : ℝ → E := fun t => S.complementMap (D.base, t)
  let Seam := C.neighborhood.space ∩ C.remainder.space
  have hlow : Icc (0 : ℝ) S.lowerLevel ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2, S.levels_lt, S.upper_lt_one]⟩
  have hupp : Icc S.upperLevel (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1, S.levels_lt, S.lower_pos], ht.2⟩
  have hband {a b t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
      (hab : Icc a b ⊆ Icc (0 : ℝ) 1) :
      β t ∈ S.complementMap '' (Circle ×ˢ Icc a b) ↔ t ∈ Icc a b := by
    constructor
    · rintro ⟨p, hp, hpt⟩
      have he := S.complement_product.bijOn.injOn ⟨hp.1, hab hp.2⟩
        ⟨D.base_mem, ht⟩ hpt
      have htime : p.2 = t := congrArg Prod.snd he
      exact htime ▸ hp.2
    · intro htab
      exact ⟨(D.base, t), ⟨D.base_mem, htab⟩, rfl⟩
  have hβseam (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      β t ∈ Seam ↔ t ∈ Icc (0 : ℝ) S.lowerLevel ∨ t ∈ Icc S.upperLevel (1 : ℝ) := by
    change β t ∈ C.neighborhood.space ∩ C.remainder.space ↔ _
    rw [S.seam_eq, mem_union, hband ht hlow, hband ht hupp]
  have hSeamBd : Seam ⊆ (boundaryComplex 3 C.neighborhood).space := by
    intro x hx
    change x ∈ C.neighborhood.space ∩ C.remainder.space at hx
    rw [S.seam_eq] at hx
    apply S.complement_cover.subset
    apply Or.inr
    rcases hx with ⟨p, hp, hpx⟩ | ⟨p, hp, hpx⟩
    · exact hpx ▸ S.complement_product.bijOn.mapsTo ⟨hp.1, hlow hp.2⟩
    · exact hpx ▸ S.complement_product.bijOn.mapsTo ⟨hp.1, hupp hp.2⟩
  have hcross (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : D.crossing t ∈ Seam) :
      t = 0 ∨ t = 1 := by
    change D.crossing t ∈ C.neighborhood.space ∩ C.remainder.space at hs
    rw [S.seam_eq] at hs
    rcases hs with hs | hs
    · have hm := S.seam0_trace0.subset ⟨hs, D.crossing_in_trace ht⟩
      have hm' := S.complement_lower.subset hm
      obtain ⟨p, hp, hpc⟩ := hm'
      have hpC : p ∈ Cylinder := ⟨hp.1, by
        have hp0 : p.2 = 0 := hp.2
        rw [hp0]
        exact ⟨le_rfl, zero_le_one⟩⟩
      have hi : Function.invFunOn S.trace0Map Cylinder (D.crossing t) = p := by
        rw [← hpc]
        exact S.trace0_product.bijOn.invOn_invFunOn.1 hpC
      exact Or.inl ((D.crossing_height t ht).symm.trans ((congrArg Prod.snd hi).trans hp.2))
    · have hm := S.seam1_trace0.subset ⟨hs, D.crossing_in_trace ht⟩
      have hm' := S.complement_upper.subset hm
      obtain ⟨p, hp, hpc⟩ := hm'
      have hpC : p ∈ Cylinder := ⟨hp.1, by
        have hp1 : p.2 = 1 := hp.2
        rw [hp1]
        exact ⟨zero_le_one, le_rfl⟩⟩
      have hi : Function.invFunOn S.trace0Map Cylinder (D.crossing t) = p := by
        rw [← hpc]
        exact S.trace0_product.bijOn.invOn_invFunOn.1 hpC
      exact Or.inr ((D.crossing_height t ht).symm.trans ((congrArg Prod.snd hi).trans hp.2))
  apply Subset.antisymm
  · rintro x ⟨hxD, hxS⟩
    rcases D.disk_boundary.subset ⟨hxD, hSeamBd hxS⟩ with hxα | hxβ
    · obtain ⟨t, ht, htx⟩ := hxα
      have htS : D.crossing t ∈ Seam := htx.symm ▸ hxS
      rcases hcross t ht htS with ht0 | ht1
      · subst t
        exact Or.inl ⟨0, ⟨le_rfl, S.lower_pos.le⟩, D.crossing_zero.symm.trans htx⟩
      · subst t
        exact Or.inr ⟨1, ⟨S.upper_lt_one.le, le_rfl⟩, D.crossing_one.symm.trans htx⟩
    · obtain ⟨t, ht, htx⟩ := hxβ
      have htS : β t ∈ Seam := by
        have he : β t = x := htx
        exact he.symm ▸ hxS
      rcases (hβseam t ht).mp htS with htl | htu
      · exact Or.inl ⟨t, htl, htx⟩
      · exact Or.inr ⟨t, htu, htx⟩
  · intro x hx
    rcases hx with ⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩
    · exact ⟨(D.disk_boundary.symm.subset (Or.inr ⟨t, hlow ht, rfl⟩)).1,
        (hβseam t (hlow ht)).mpr (Or.inl ht)⟩
    · exact ⟨(D.disk_boundary.symm.subset (Or.inr ⟨t, hupp ht, rfl⟩)).1,
        (hβseam t (hupp ht)).mpr (Or.inr ht)⟩

def Data.lowerSeamArc (D : Data S) (t : ℝ) : E :=
  S.complementMap (D.base, S.lowerLevel * t)

def Data.upperSeamArc (D : Data S) (t : ℝ) : E :=
  S.complementMap (D.base, (1 - S.upperLevel) * t + S.upperLevel)

private theorem restricted_crossing_homeomorph (D : Data S)
    {a b : ℝ} (hab : Icc a b ⊆ Icc (0 : ℝ) 1) :
    IsPLHomeomorphOn (fun t : ℝ => S.complementMap (D.base, t)) (Icc a b)
      ((fun t : ℝ => S.complementMap (D.base, t)) '' Icc a b) := by
  have h := (S.crossing_arc D.base_mem).1
  exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc : IsHPolytope (Icc a b)).isPolyhedron
    (h.isPiecewiseAffineOn.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron hab)
    (h.bijOn.injOn.mono hab).bijOn_image

theorem Data.lowerSeamArc_homeomorph (D : Data S) :
    IsPLHomeomorphOn D.lowerSeamArc (Icc (0 : ℝ) 1)
      ((fun t : ℝ => S.complementMap (D.base, t)) '' Icc (0 : ℝ) S.lowerLevel) := by
  have hsub : Icc (0 : ℝ) S.lowerLevel ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨ht.1, by linarith [ht.2, S.levels_lt, S.upper_lt_one]⟩
  have ht := isPLHomeomorphOn_mul_add_Icc
    (m := S.lowerLevel) (c := 0) (a := 0) (b := 1) (a' := 0) (b' := S.lowerLevel)
    S.lower_pos (by ring) (by ring)
  apply (ht.trans (restricted_crossing_homeomorph D hsub)).congr
  intro t _
  change S.complementMap (D.base, S.lowerLevel * t) =
    S.complementMap (D.base, S.lowerLevel * t + 0)
  rw [add_zero]

theorem Data.upperSeamArc_homeomorph (D : Data S) :
    IsPLHomeomorphOn D.upperSeamArc (Icc (0 : ℝ) 1)
      ((fun t : ℝ => S.complementMap (D.base, t)) '' Icc S.upperLevel (1 : ℝ)) := by
  have hsub : Icc S.upperLevel (1 : ℝ) ⊆ Icc (0 : ℝ) 1 := by
    intro t ht
    exact ⟨by linarith [ht.1, S.levels_lt, S.lower_pos], ht.2⟩
  have ht := isPLHomeomorphOn_mul_add_Icc
    (m := 1 - S.upperLevel) (c := S.upperLevel) (a := 0) (b := 1)
    (a' := S.upperLevel) (b' := 1) (sub_pos.mpr S.upper_lt_one) (by ring) (by ring)
  exact ht.trans (restricted_crossing_homeomorph D hsub)

theorem Data.seam_arcs_disjoint (D : Data S) :
    Disjoint
      ((fun t : ℝ => S.complementMap (D.base, t)) '' Icc (0 : ℝ) S.lowerLevel)
      ((fun t : ℝ => S.complementMap (D.base, t)) '' Icc S.upperLevel (1 : ℝ)) := by
  apply S.seam_disjoint.mono
  · rintro x ⟨t, ht, rfl⟩
    exact ⟨(D.base, t), ⟨D.base_mem, ht⟩, rfl⟩
  · rintro x ⟨t, ht, rfl⟩
    exact ⟨(D.base, t), ⟨D.base_mem, ht⟩, rfl⟩

end RauzyN4.ActualAnnularMeridian
