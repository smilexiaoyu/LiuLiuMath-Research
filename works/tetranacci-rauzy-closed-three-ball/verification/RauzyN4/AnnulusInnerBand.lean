import RauzyN4.EssentialAnnulusComplement
import RauzyN4.AnnulusBandUniqueness
import RauzyN4.AnnulusEssentialLevels
import RauzyN4.PlanarAnnulusSource

/-!
Two disjoint actual annuli in a connected orientable closed surface
of Euler characteristic zero.  The literal complement of the first
is coordinatized, and the second is proved to be the literal middle
band in those coordinates.  The inputs are actual annuli and the
nonexistence of disks bounded by their specified circles; neither a
complement product nor a region equality is supplied.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusInnerBand

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev Circle : Set (Fin 3 → ℝ) := stdSimplexBoundary 2
private abbrev Cylinder : Set ((Fin 3 → ℝ) × ℝ) := Circle ×ˢ Icc (0 : ℝ) 1

private theorem circle_isPLSphere : IsPLSphere 1 Circle := by
  change IsPLSphere 1 (stdSimplexBoundary 2)
  rw [← simplexBoundary_stdVertices_space 1]
  exact isPLSphere_simplexBoundary_std 1

private theorem level_subset {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    Circle ×ˢ {t} ⊆ Cylinder := by
  rintro ⟨z, u⟩ ⟨hz, rfl⟩
  exact ⟨hz, ht⟩

private theorem level_isPLSphere {Q : Set E} {ψ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsPLSphere 1 (ψ '' (Circle ×ˢ {t})) :=
  circle_isPLSphere.of_isPLHomeomorphOn
    ((circle_isPLSphere.isPolyhedron.isPLHomeomorphOn_prod_const t).trans
      (hψ.restrict (isPolyhedron_prod_singleton circle_isPLSphere.isPolyhedron t)
        (level_subset ht)))

/-- Actual complement coordinates, retaining the two ends of the
first annulus, in which the second actual finite annulus is exactly
the middle closed band.  The two possible orders of its ends are
returned explicitly. -/
theorem exists_actual_middle_band
    (K A : Geometry.SimplicialComplex ℝ E) [Finite K.faces] [Finite A.faces]
    (hK : IsCombinatorialManifold 2 K) (hKc : IsConnected K.space)
    (hor : IsOrientable 2 K) (hχ : eulerChar K = 0)
    {Q J : Set E} {ψ φ : (Fin 3 → ℝ) × ℝ → E}
    (hψ : IsPLHomeomorphOn ψ Cylinder Q)
    (hφ : IsPLHomeomorphOn φ Cylinder A.space)
    (hQK : Q ⊆ K.space) (hAK : A.space ⊆ K.space)
    (hdis : Disjoint Q A.space)
    {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (hlevel : ψ '' (Circle ×ˢ {s}) = J)
    (hJess : ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
        r '' stdSimplexBoundary 2 = J)
    (hφess : ∀ t ∈ ({0, 1} : Set ℝ),
      ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
        IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ K.space ∧
          r '' stdSimplexBoundary 2 = φ '' (Circle ×ˢ {t})) :
    ∃ (R : Geometry.SimplicialComplex ℝ E) (hRfin : R.faces.Finite)
      (g : (Fin 3 → ℝ) × ℝ → E) (a b : ℝ),
      letI := hRfin.to_subtype
      IsCombinatorialManifoldWithBoundary 2 R ∧ IsConnected R.space ∧
      R.space = closure (K.space \ Q) ∧
      IsPLHomeomorphOn g Cylinder R.space ∧
      g '' (Circle ×ˢ {(0 : ℝ)}) = ψ '' (Circle ×ˢ {(0 : ℝ)}) ∧
      g '' (Circle ×ˢ {(1 : ℝ)}) = ψ '' (Circle ×ˢ {(1 : ℝ)}) ∧
      Q ∩ R.space = g '' (Circle ×ˢ {(0 : ℝ)}) ∪ g '' (Circle ×ˢ {(1 : ℝ)}) ∧
      Q ∪ R.space = K.space ∧
      0 < a ∧ a < b ∧ b < 1 ∧
      A.space = g '' (Circle ×ˢ Icc a b) ∧
      (boundaryComplex 2 A).space = g '' (Circle ×ˢ {a}) ∪ g '' (Circle ×ˢ {b}) ∧
      ((g '' (Circle ×ˢ {a}) = φ '' (Circle ×ˢ {(0 : ℝ)}) ∧
        g '' (Circle ×ˢ {b}) = φ '' (Circle ×ˢ {(1 : ℝ)})) ∨
       (g '' (Circle ×ˢ {a}) = φ '' (Circle ×ˢ {(1 : ℝ)}) ∧
        g '' (Circle ×ˢ {b}) = φ '' (Circle ×ˢ {(0 : ℝ)}))) := by
  obtain ⟨R, hRfin, hR, hRc, _, hRsp, hRbd, hmeet, hcover, h, hh, hh0, hh1⟩ :=
    EssentialAnnulusComplement.exists_actual_annulus_complement K hK hKc hor hχ
      hψ hQK hs hlevel hJess
  letI : Finite R.faces := hRfin.to_subtype
  have hRK : R.space ⊆ K.space := by
    rw [hRsp]
    exact closure_minimal sdiff_subset (isPolyhedron_space K).isClosed
  have hAR : A.space ⊆ R.space := by
    intro x hx
    exact (hcover.symm.subset (hAK hx)).resolve_left (fun hq => disjoint_left.mp hdis hq hx)
  have hendQ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ψ '' (Circle ×ˢ {t}) ⊆ Q := by
    rintro x ⟨p, hp, rfl⟩
    exact hψ.bijOn.mapsTo (level_subset ht hp)
  have hAbdR : Disjoint A.space (boundaryComplex 2 R).space := by
    apply disjoint_left.mpr
    intro x hx hxb
    rw [hRbd] at hxb
    exact disjoint_left.mp hdis
      (hxb.elim (fun hh => hendQ 0 ⟨le_rfl, zero_le_one⟩ hh)
        (fun hh => hendQ 1 ⟨zero_le_one, le_rfl⟩ hh)) hx
  obtain ⟨hA, hAbd⟩ := PlanarAnnulusSource.finite_manifold_and_boundary_of_standard_annulus A hφ
  have hAc : IsConnected A.space := by
    rw [← hφ.bijOn.image_eq]
    exact (circle_isPLSphere.isConnected.prod (isConnected_Icc zero_le_one)).image φ hφ.isPiecewiseAffineOn.continuousOn
  let L₀ := φ '' (Circle ×ˢ {(0 : ℝ)})
  let L₁ := φ '' (Circle ×ˢ {(1 : ℝ)})
  have hL₀ : IsPLSphere 1 L₀ := level_isPLSphere hφ ⟨le_rfl, zero_le_one⟩
  have hL₁ : IsPLSphere 1 L₁ := level_isPLSphere hφ ⟨zero_le_one, le_rfl⟩
  have hL₀A : L₀ ⊆ A.space := by
    rintro x ⟨p, hp, rfl⟩
    exact hφ.bijOn.mapsTo (level_subset ⟨le_rfl, zero_le_one⟩ hp)
  have hL₁A : L₁ ⊆ A.space := by
    rintro x ⟨p, hp, rfl⟩
    exact hφ.bijOn.mapsTo (level_subset ⟨zero_le_one, le_rfl⟩ hp)
  have hLdis : Disjoint L₀ L₁ := by
    apply disjoint_left.mpr
    rintro x ⟨p, hp, rfl⟩ ⟨q, hq, hqp⟩
    have heq := congrArg Prod.snd (hφ.bijOn.injOn
      (level_subset ⟨le_rfl, zero_le_one⟩ hp)
      (level_subset ⟨zero_le_one, le_rfl⟩ hq) hqp.symm)
    exact zero_ne_one (hp.2.symm.trans (heq.trans hq.2))
  have hAbd' : (boundaryComplex 2 A).space = L₀ ∪ L₁ := by
    rw [hAbd, ← singleton_union, prod_union, image_union]
  have hends : h '' (Circle ×ˢ {(0 : ℝ)}) ∪ h '' (Circle ×ˢ {(1 : ℝ)}) =
      (boundaryComplex 2 R).space := by rw [hh0, hh1, hRbd]
  let F : Set (Set E) := {L₀, L₁}
  have hF₀ : L₀ ∈ F := by simp only [F, mem_insert_iff, mem_singleton_iff, true_or]
  have hF₁ : L₁ ∈ F := by simp only [F, mem_insert_iff, mem_singleton_iff, or_true]
  have hFs : ∀ L ∈ F, IsPLSphere 1 L := by
    intro L hL
    rcases (show L = L₀ ∨ L = L₁ from hL) with rfl | rfl
    · exact hL₀
    · exact hL₁
  have hFA : ∀ L ∈ F, L ⊆ A.space := by
    intro L hL
    rcases (show L = L₀ ∨ L = L₁ from hL) with rfl | rfl
    · exact hL₀A
    · exact hL₁A
  have hFR : ∀ L ∈ F, L ⊆ R.space \
      (h '' (Circle ×ˢ {(0 : ℝ)}) ∪ h '' (Circle ×ˢ {(1 : ℝ)})) := by
    intro L hL x hx
    exact ⟨hAR (hFA L hL hx), fun hb => disjoint_left.mp hAbdR
      (hFA L hL hx) (hends.subset hb)⟩
  have hFE : ∀ L ∈ F, ¬ ∃ (D : Set E) (r : (Fin 3 → ℝ) → E),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧ D ⊆ R.space ∧
        r '' stdSimplexBoundary 2 = L := by
    intro L hL
    rcases (show L = L₀ ∨ L = L₁ from hL) with rfl | rfl
    · rintro ⟨D, r, hr, hDR, hrb⟩
      exact hφess 0 (Or.inl rfl) ⟨D, r, hr, hDR.trans hRK, hrb⟩
    · rintro ⟨D, r, hr, hDR, hrb⟩
      exact hφess 1 (Or.inr rfl) ⟨D, r, hr, hDR.trans hRK, hrb⟩
  have hFd : F.PairwiseDisjoint id := by
    intro L hL M hM hne
    rcases (show L = L₀ ∨ L = L₁ from hL) with rfl | rfl <;>
      rcases (show M = L₀ ∨ M = L₁ from hM) with rfl | rfl
    · exact False.elim (hne rfl)
    · exact hLdis
    · exact hLdis.symm
    · exact False.elim (hne rfl)
  obtain ⟨g, τ, hg, hg0, hg1, hgF⟩ := AnnulusEssentialLevels.exists_essential_levels hh
    (by simp only [F]; exact Set.toFinite _) hFs hFR hFE hFd
  have hτ₀ := (hgF L₀ hF₀).1
  have hτ₁ := (hgF L₁ hF₁).1
  have hgL₀ := (hgF L₀ hF₀).2
  have hgL₁ := (hgF L₁ hF₁).2
  have hne : τ L₀ ≠ τ L₁ := by
    intro heq
    have hsame : L₀ = L₁ := hgL₀.symm.trans (by rw [heq]; exact hgL₁)
    obtain ⟨x, hx⟩ := hL₀.isConnected.nonempty
    exact disjoint_left.mp hLdis hx (hsame ▸ hx)
  have hg0' := hg0.trans hh0
  have hg1' := hg1.trans hh1
  have hmeet' : Q ∩ R.space =
      g '' (Circle ×ˢ {(0 : ℝ)}) ∪ g '' (Circle ×ˢ {(1 : ℝ)}) := by
    rw [hg0', hg1']
    exact hmeet
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hbd : (boundaryComplex 2 A).space =
        g '' (Circle ×ˢ {τ L₀}) ∪ g '' (Circle ×ˢ {τ L₁}) := by
      rw [hgL₀, hgL₁]
      exact hAbd'
    have hband := AnnulusBandUniqueness.space_eq_band_of_boundary_levels R A hR hA hAc
      hAR hAbdR hg hτ₀.1 hlt hτ₁.2 hbd
    exact ⟨R, hRfin, g, τ L₀, τ L₁, hR, hRc, hRsp, hg, hg0', hg1',
      hmeet', hcover, hτ₀.1, hlt, hτ₁.2, hband, hbd, Or.inl ⟨hgL₀, hgL₁⟩⟩
  · have hbd : (boundaryComplex 2 A).space =
        g '' (Circle ×ˢ {τ L₁}) ∪ g '' (Circle ×ˢ {τ L₀}) := by
      rw [hgL₀, hgL₁, union_comm]
      exact hAbd'
    have hband := AnnulusBandUniqueness.space_eq_band_of_boundary_levels R A hR hA hAc
      hAR hAbdR hg hτ₁.1 hgt hτ₀.2 hbd
    exact ⟨R, hRfin, g, τ L₁, τ L₀, hR, hRc, hRsp, hg, hg0', hg1',
      hmeet', hcover, hτ₁.1, hgt, hτ₀.2, hband, hbd, Or.inr ⟨hgL₁, hgL₀⟩⟩

end RauzyN4.AnnulusInnerBand
