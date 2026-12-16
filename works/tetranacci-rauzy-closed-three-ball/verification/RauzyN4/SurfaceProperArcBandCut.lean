import RauzyN4.SurfaceProperArcCut
import RauzyN4.SurfaceStripEndComponents

/-!
Cut the specified middle quarter band of an actual proper rectangle.
The connected finite complement and its Euler increase use exactly
this rectangle and this band.  Both retained boundary and new seam
are recorded as literal subsets in the original ambient space.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.SurfaceProperArcBandCut

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

abbrev I : Set ℝ := Icc (0 : ℝ) 1
abbrev J : Set ℝ := Icc (-1 : ℝ) 1
abbrev lower : ℝ := 1 / 4
abbrev upper : ℝ := 3 / 4
abbrev band : Set ℝ := Icc lower upper
abbrev ends : Set ℝ := {lower, upper}

def neighborhood (f : ℝ × ℝ → E) : Set E := f '' (I ×ˢ band)
def seam (f : ℝ × ℝ → E) : Set E := f '' (I ×ˢ ends)
def boundaryTrace (f : ℝ × ℝ → E) : Set E := f '' (({0, 1} : Set ℝ) ×ˢ band)

structure Data (K : Geometry.SimplicialComplex ℝ E) (f : ℝ × ℝ → E) where
  remainder : Geometry.SimplicialComplex ℝ E
  finite_original : K.faces.Finite
  finite_remainder : remainder.faces.Finite
  manifold : IsCombinatorialManifoldWithBoundary 2 remainder
  connected : IsConnected remainder.space
  euler_increment : letI : Finite K.faces := finite_original.to_subtype
    letI : Finite remainder.faces := finite_remainder.to_subtype
    eulerChar remainder = eulerChar K + 1
  remainder_space : remainder.space = closure (K.space \ neighborhood f)
  remainder_subset : remainder.space ⊆ K.space
  cover : neighborhood f ∪ remainder.space = K.space
  seam_eq : neighborhood f ∩ remainder.space = seam f
  old_boundary_trace : remainder.space ∩ (boundaryComplex 2 K).space =
    closure ((boundaryComplex 2 K).space \ boundaryTrace f)
  boundary : (boundaryComplex 2 remainder).space =
    closure ((boundaryComplex 2 K).space \ neighborhood f) ∪ seam f

theorem band_subset_interval : band ⊆ I := by
  intro t ht
  change (1 / 4 : ℝ) ≤ t ∧ t ≤ 3 / 4 at ht
  change (0 : ℝ) ≤ t ∧ t ≤ 1
  constructor <;> linarith [ht.1, ht.2]

theorem ends_subset_band : ends ⊆ band := by
  rintro t (ht | ht)
  · have ht' : t = lower := ht
    rw [ht']
    norm_num [band, lower, upper]
  · have ht' : t = upper := ht
    rw [ht']
    norm_num [band, lower, upper]

theorem boundaryTrace_eq_inter {K : Geometry.SimplicialComplex ℝ E} {f : ℝ × ℝ → E}
    (hproper : ∀ p ∈ I ×ˢ I, f p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1) :
    neighborhood f ∩ (boundaryComplex 2 K).space = boundaryTrace f := by
  apply Subset.antisymm
  · rintro y ⟨⟨p, hp, rfl⟩, hy⟩
    exact ⟨p, ⟨(hproper p ⟨hp.1, band_subset_interval hp.2⟩).mp hy, hp.2⟩, rfl⟩
  · rintro y ⟨p, hp, rfl⟩
    have hpI : p.1 ∈ I := by rcases hp.1 with h | h <;> change p.1 = _ at h <;> rw [h] <;> norm_num
    exact ⟨⟨p, ⟨hpI, hp.2⟩, rfl⟩,
      (hproper p ⟨hpI, band_subset_interval hp.2⟩).mpr hp.1⟩

theorem Data.old_boundary_trace' {K : Geometry.SimplicialComplex ℝ E} {f : ℝ × ℝ → E}
    (R : Data K f)
    (hproper : ∀ p ∈ I ×ˢ I, f p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1) :
    R.remainder.space ∩ (boundaryComplex 2 K).space =
      closure ((boundaryComplex 2 K).space \ neighborhood f) := by
  rw [R.old_boundary_trace]
  congr 1
  ext x
  have htrace := boundaryTrace_eq_inter hproper
  rw [← htrace]
  simp only [mem_sdiff, mem_inter_iff]
  tauto

theorem Data.boundary_nonempty {K : Geometry.SimplicialComplex ℝ E} {f : ℝ × ℝ → E}
    (R : Data K f) : (boundaryComplex 2 R.remainder).space.Nonempty := by
  refine ⟨f (0, lower), R.boundary.symm.subset (Or.inr ?_)⟩
  exact ⟨(0, lower), ⟨by norm_num [I], Or.inl rfl⟩, rfl⟩

/-- Actual different endpoint components determine the connected
middle-band cut.  The entire two end arcs are placed in those
components internally from their connected interval images. -/
theorem exists_actual_cut
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hKc : IsConnected K.space)
    {W : Set E} {f : ℝ × ℝ → E}
    (hf : IsPLHomeomorphOn f (I ×ˢ I) W) (hWK : W ⊆ K.space)
    (hproper : ∀ p ∈ I ×ˢ I, f p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1)
    (c₀ c₁ : ConnectedComponents (boundaryComplex 2 K).space) (hc : c₁ ≠ c₀)
    (h₀ : f (0, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space)
    (h₁ : f (1, 1 / 2) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space) :
    Nonempty (Data K f) := by
  let τ : ℝ → ℝ := fun t => (1 / 4) * t + 1 / 2
  have hτ : IsPLHomeomorphOn τ J band :=
    isPLHomeomorphOn_mul_add_Icc (m := 1 / 4) (c := 1 / 2)
      (a := -1) (b := 1) (a' := lower) (b' := upper)
      (by norm_num) (by norm_num [lower]) (by norm_num [upper])
  have hτ0 : τ 0 = (1 / 2 : ℝ) := by dsimp [τ]; ring
  have hτm : τ (-1) = lower := by dsimp [τ, lower]; ring
  have hτp : τ 1 = upper := by dsimp [τ, upper]; ring
  let ρ : ℝ × ℝ → E := fun p => f (p.1, τ p.2)
  have hρ : IsPLHomeomorphOn ρ (I ×ˢ J) (neighborhood f) :=
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap hτ).trans
      (hf.restrict (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
        (prod_mono subset_rfl band_subset_interval))
  have hN : neighborhood f ⊆ K.space := by
    rintro y ⟨p, hp, rfl⟩
    exact hWK (hf.bijOn.mapsTo ⟨hp.1, band_subset_interval hp.2⟩)
  have hρproper (p : ℝ × ℝ) (hp : p ∈ I ×ˢ J) :
      ρ p ∈ (boundaryComplex 2 K).space ↔ p.1 = 0 ∨ p.1 = 1 :=
    hproper (p.1, τ p.2) ⟨hp.1, band_subset_interval (hτ.bijOn.mapsTo hp.2)⟩
  have hρ₀ : ρ (0, 0) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₀).space := by
    change f (0, τ 0) ∈ _
    rw [hτ0]
    exact h₀
  have hρ₁ : ρ (1, 0) ∈ (connectedComponentComplex (boundaryComplex 2 K) c₁).space := by
    change f (1, τ 0) ∈ _
    rw [hτ0]
    exact h₁
  obtain ⟨hend0, hend1⟩ := SurfaceStripEndComponents.ends_in_distinct_components
    K hρ hρproper c₀ c₁ hc hρ₀ hρ₁
  let B := boundaryComplex 2 K
  let C₀ := connectedComponentComplex B c₀
  letI : Finite B.faces := (boundaryComplex_faces_finite 2 K).to_subtype
  letI : Finite C₀.faces := (connectedComponentComplex_faces_finite B c₀).to_subtype
  have hB : IsCombinatorialManifold 1 B := isCombinatorialManifold_boundaryComplex K hK
  have hC₀ : IsPLSphere 1 C₀.space :=
    isPLSphere_one_of_edgeGraph_connected C₀ (hB.connectedComponentComplex c₀)
      (edgeGraph_connected_of_isConnected_space C₀
        (isConnected_connectedComponentComplex_space B c₀))
  have hC₀B : C₀.space ⊆ B.space := space_mono_of_faces_subset (fun _ hs => hs.1)
  obtain ⟨R, hRfin, hR, hRc, hχ, hRsp, hRK, hcover, hseam, hOld, hRbd⟩ :=
    SurfaceProperArcCut.exists_actual_connected_cut_of_strip K hK hKc hC₀ hC₀B
      hρ hN hρproper hend0 hend1
  letI : Finite R.faces := hRfin.to_subtype
  have hside : AnnularStripComplement.sideArc ρ (-1) ∪ AnnularStripComplement.sideArc ρ 1 = seam f := by
    change ((fun s : ℝ => f (s, τ (-1))) '' I) ∪ ((fun s : ℝ => f (s, τ 1)) '' I) = _
    rw [hτm, hτp]
    change _ = f '' (I ×ˢ ({lower, upper} : Set ℝ))
    rw [← singleton_union, prod_union, image_union, prod_singleton, image_image, prod_singleton, image_image]
  have hend : AnnularStripComplement.endArc ρ 0 ∪ AnnularStripComplement.endArc ρ 1 = boundaryTrace f := by
    apply Subset.antisymm
    · rintro y (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨(0, τ u), ⟨Or.inl rfl, hτ.bijOn.mapsTo hu⟩, rfl⟩
      · exact ⟨(1, τ u), ⟨Or.inr rfl, hτ.bijOn.mapsTo hu⟩, rfl⟩
    · rintro y ⟨⟨s, v⟩, ⟨hs, hv⟩, rfl⟩
      obtain ⟨u, hu, huv⟩ := hτ.bijOn.surjOn hv
      rcases hs with hs | hs
      · have hs0 : s = 0 := hs
        exact Or.inl ⟨u, hu, congrArg f (Prod.ext hs0.symm huv)⟩
      · have hs1 : s = 1 := hs
        exact Or.inr ⟨u, hu, congrArg f (Prod.ext hs1.symm huv)⟩
  rw [hside] at hseam hRbd
  rw [hend] at hOld
  exact ⟨⟨R, Set.toFinite K.faces, hRfin, hR, hRc, hχ, hRsp, hRK, hcover, hseam, hOld, hRbd⟩⟩

end RauzyN4.SurfaceProperArcBandCut
