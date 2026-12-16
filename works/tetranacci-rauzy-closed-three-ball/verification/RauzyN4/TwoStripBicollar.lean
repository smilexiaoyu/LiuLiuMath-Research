import RauzyN4.TwoStripMonodromy

/-!
An actual pair of rectangle strips closing around their two common
end arcs has a genuine bicollar of its actual core circle inside
an orientable surface.  The end transition maps are constructed
from the actual edge inverses.  Only the first strip is adjusted;
the entire second strip retains its original pointwise parameter.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoStripBicollar

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

private abbrev I := TwoStripMonodromy.unitInterval
private abbrev J := TwoStripMonodromy.widthInterval
private abbrev Rect := TwoStripMonodromy.rectangle
private abbrev End (A : ℝ × ℝ → E) (t : ℝ) : Set E :=
  TwoStripMonodromy.endImage A t

def coreImage (A : ℝ × ℝ → E) : Set E := (fun t : ℝ => A (t, 0)) '' I

private theorem end_product {P : Set E} {A : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) {t : ℝ} (ht : t ∈ I) :
    IsPLHomeomorphOn (fun s => A (t, s)) J (End A t) := by
  have hpair : IsPLHomeomorphOn (fun s : ℝ => (t, s)) J (({t} : Set ℝ) ×ˢ J) := by
    have hp := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const t (P := J)
    have hs := TwoStripMonodromy.swap_rectangle (-1) 1 t t
    rw [Icc_self] at hs
    exact hp.trans hs
  have hsub : ({t} : Set ℝ) ×ˢ J ⊆ Rect := by
    intro p hp
    exact ⟨(show p.1 = t from hp.1).symm ▸ ht, hp.2⟩
  have h := hpair.trans (hA.restrict ((isHPolytope_singleton t).isPolyhedron.prod
    isHPolytope_Icc.isPolyhedron) hsub)
  have he : A '' (({t} : Set ℝ) ×ˢ J) = End A t := by
    rw [← hpair.image_eq, image_image]
    rfl
  exact he ▸ h

private theorem core_product {P : Set E} {A : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) :
    IsPLHomeomorphOn (fun t => A (t, 0)) I (coreImage A) := by
  have hp := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (0 : ℝ) (P := I)
  have hsub : I ×ˢ {(0 : ℝ)} ⊆ Rect := by
    intro p hp
    exact ⟨hp.1, (show p.2 = 0 from hp.2).symm ▸ (by norm_num)⟩
  have h := hp.trans (hA.restrict (isHPolytope_Icc.isPolyhedron.prod
    (isHPolytope_singleton (0 : ℝ)).isPolyhedron) hsub)
  have he : A '' (I ×ˢ {(0 : ℝ)}) = coreImage A := by
    rw [← hp.image_eq, image_image]
    rfl
  exact he ▸ h

/-- No transition map is supplied.  Both maps of the width interval
come from the actual PL edge inverses, and orientability determines
the compatibility needed for relative interpolation. -/
theorem exists_aligned_first_strip
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) (hB : IsPLHomeomorphOn B Rect Q)
    (hPK : P ⊆ K.space) (hQK : Q ⊆ K.space)
    (hend0 : End B 0 = End A 0) (hend1 : End B 1 = End A 1)
    (hc0 : A (0, 0) = B (0, 0)) (hc1 : A (1, 0) = B (1, 0))
    (hmeet : P ∩ Q = End A 0 ∪ End A 1) :
    ∃ A' : ℝ × ℝ → E, IsPLHomeomorphOn A' Rect P ∧
      (∀ t ∈ I, A' (t, 0) = A (t, 0)) ∧
      (∀ s ∈ J, A' (0, s) = B (0, s)) ∧
      ∀ s ∈ J, A' (1, s) = B (1, s) := by
  classical
  have hI0 : (0 : ℝ) ∈ I := by norm_num
  have hI1 : (1 : ℝ) ∈ I := by norm_num
  have hJ0 : (0 : ℝ) ∈ J := by norm_num
  have hA0 := end_product hA hI0
  have hA1 := end_product hA hI1
  have hB0 : IsPLHomeomorphOn (fun s => B (0, s)) J (End A 0) := hend0 ▸ end_product hB hI0
  have hB1 : IsPLHomeomorphOn (fun s => B (1, s)) J (End A 1) := hend1 ▸ end_product hB hI1
  let μ₀ : ℝ → ℝ := Function.invFunOn (fun s => A (0, s)) J ∘ (fun s => B (0, s))
  let μ₁ : ℝ → ℝ := Function.invFunOn (fun s => A (1, s)) J ∘ (fun s => B (1, s))
  have hμ₀ : IsPLHomeomorphOn μ₀ J J := hB0.trans hA0.symm
  have hμ₁ : IsPLHomeomorphOn μ₁ J J := hB1.trans hA1.symm
  have hAμ₀ (s : ℝ) (hs : s ∈ J) : A (0, μ₀ s) = B (0, s) :=
    hA0.bijOn.invOn_invFunOn.2 (hB0.bijOn.mapsTo hs)
  have hAμ₁ (s : ℝ) (hs : s ∈ J) : A (1, μ₁ s) = B (1, s) :=
    hA1.bijOn.invOn_invFunOn.2 (hB1.bijOn.mapsTo hs)
  have hμ₀0 : μ₀ 0 = 0 := hA0.bijOn.injOn (hμ₀.bijOn.mapsTo hJ0) hJ0
    ((hAμ₀ 0 hJ0).trans hc0.symm)
  have hμ₁0 : μ₁ 0 = 0 := hA1.bijOn.injOn (hμ₁.bijOn.mapsTo hJ0) hJ0
    ((hAμ₁ 0 hJ0).trans hc1.symm)
  let A₀ : ℝ × ℝ → E := fun p => A (p.1, μ₀ p.2)
  have hA₀ : IsPLHomeomorphOn A₀ Rect P :=
    (isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id.prodMap hμ₀).trans hA
  have hA₀core (t : ℝ) : A₀ (t, 0) = A (t, 0) := by
    change A (t, μ₀ 0) = A (t, 0)
    rw [hμ₀0]
  have hA₀end (t : ℝ) : End A₀ t = End A t := by
    change ((fun s => A (t, s)) ∘ μ₀) '' J = _
    rw [image_comp, hμ₀.image_eq]
    rfl
  let τ : ℝ → ℝ := Function.invFunOn μ₀ J ∘ μ₁
  have hτ : IsPLHomeomorphOn τ J J := hμ₁.trans hμ₀.symm
  have hτ0 : τ 0 = 0 := by
    change Function.invFunOn μ₀ J (μ₁ 0) = 0
    rw [hμ₁0]
    have h := hμ₀.bijOn.invOn_invFunOn.1 hJ0
    rwa [hμ₀0] at h
  have he0 (s : ℝ) (hs : s ∈ J) : B (0, s) = A₀ (0, s) := (hAμ₀ s hs).symm
  have he1 (s : ℝ) (hs : s ∈ J) : B (1, s) = A₀ (1, τ s) := by
    change B (1, s) = A (1, μ₀ (Function.invFunOn μ₀ J (μ₁ s)))
    rw [hμ₀.bijOn.invOn_invFunOn.2 (hμ₁.bijOn.mapsTo hs)]
    exact (hAμ₁ s hs).symm
  have hmeet₀ : P ∩ Q = End A₀ 0 ∪ End A₀ 1 := by
    simp only [hA₀end]
    exact hmeet
  obtain ⟨A', hA', hcore, hleft, hright, _, _⟩ :=
    TwoStripMonodromy.align_first_strip K hK hor hA₀ hB hPK hQK hτ hτ0 he0 he1 hmeet₀
  exact ⟨A', hA', fun t ht => (hcore t ht).trans (hA₀core t), hleft, hright⟩

/-- Once the two end parameters agree, the actual strip maps glue to
a PL homeomorphism on the actual core circle times its width interval. -/
theorem bicollar_of_aligned_strips
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) (hB : IsPLHomeomorphOn B Rect Q)
    (h0 : ∀ s ∈ J, A (0, s) = B (0, s))
    (h1 : ∀ s ∈ J, A (1, s) = B (1, s))
    (hmeet : P ∩ Q = End A 0 ∪ End A 1) :
    ∃ ρ : E × ℝ → E,
      IsPLSphere 1 (coreImage A ∪ coreImage B) ∧
      IsPLHomeomorphOn ρ ((coreImage A ∪ coreImage B) ×ˢ J) (P ∪ Q) ∧
      (∀ x ∈ coreImage A ∪ coreImage B, ρ (x, 0) = x) ∧
      (∀ t ∈ I, ∀ s ∈ J, ρ (A (t, 0), s) = A (t, s)) ∧
      ∀ t ∈ I, ∀ s ∈ J, ρ (B (t, 0), s) = B (t, s) := by
  classical
  have hI0 : (0 : ℝ) ∈ I := by norm_num
  have hI1 : (1 : ℝ) ∈ I := by norm_num
  have hJ0 : (0 : ℝ) ∈ J := by norm_num
  have hAc := core_product hA
  have hBc := core_product hB
  have hAcball : IsPLBall 1 (coreImage A) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hAc
  have hBcball : IsPLBall 1 (coreImage B) := (isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn hBc
  have hcoremeet : coreImage A ∩ coreImage B = {A (0, 0), A (1, 0)} := by
    apply Subset.antisymm
    · rintro x ⟨⟨t, ht, htx⟩, ⟨u, hu, hux⟩⟩
      have hxPQ : x ∈ P ∩ Q :=
        ⟨htx ▸ hA.bijOn.mapsTo ⟨ht, hJ0⟩, hux ▸ hB.bijOn.mapsTo ⟨hu, hJ0⟩⟩
      rcases hmeet.subset hxPQ with ⟨s, hs, hsx⟩ | ⟨s, hs, hsx⟩
      · have he := hA.bijOn.injOn ⟨ht, hJ0⟩ ⟨hI0, hs⟩ (htx.trans hsx.symm)
        have ht0 : t = 0 := congrArg Prod.fst he
        exact Or.inl (htx.symm.trans (congrArg (fun t => A (t, 0)) ht0))
      · have he := hA.bijOn.injOn ⟨ht, hJ0⟩ ⟨hI1, hs⟩ (htx.trans hsx.symm)
        have ht1 : t = 1 := congrArg Prod.fst he
        exact Or.inr (htx.symm.trans (congrArg (fun t => A (t, 0)) ht1))
    · rintro x (hx | hx)
      · have he : x = A (0, 0) := hx
        rw [he]
        exact ⟨⟨0, hI0, rfl⟩, ⟨0, hI0, (h0 0 hJ0).symm⟩⟩
      · have he : x = A (1, 0) := hx
        rw [he]
        exact ⟨⟨1, hI1, rfl⟩, ⟨1, hI1, (h1 0 hJ0).symm⟩⟩
  have hcore : IsPLSphere 1 (coreImage A ∪ coreImage B) :=
    isPLSphere_one_union_of_isPLHomeomorphOn_Icc hAc hBc
      (h0 0 hJ0).symm (h1 0 hJ0).symm hcoremeet
  let FA : E × ℝ → E := A ∘ Prod.map (Function.invFunOn (fun t => A (t, 0)) I) id
  let FB : E × ℝ → E := B ∘ Prod.map (Function.invFunOn (fun t => B (t, 0)) I) id
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J := isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  have hFA : IsPLHomeomorphOn FA (coreImage A ×ˢ J) P := (hAc.symm.prodMap hid).trans hA
  have hFB : IsPLHomeomorphOn FB (coreImage B ×ˢ J) Q := (hBc.symm.prodMap hid).trans hB
  have hFAparam (t : ℝ) (ht : t ∈ I) (s : ℝ) : FA (A (t, 0), s) = A (t, s) := by
    change A (Function.invFunOn (fun t => A (t, 0)) I (A (t, 0)), s) = _
    rw [hAc.bijOn.invOn_invFunOn.1 ht]
  have hFBparam (t : ℝ) (ht : t ∈ I) (s : ℝ) : FB (B (t, 0), s) = B (t, s) := by
    change B (Function.invFunOn (fun t => B (t, 0)) I (B (t, 0)), s) = _
    rw [hBc.bijOn.invOn_invFunOn.1 ht]
  have hcompat : EqOn FA FB ((coreImage A ×ˢ J) ∩ (coreImage B ×ˢ J)) := by
    rintro ⟨x, s⟩ ⟨⟨hxA, hs⟩, hxB, _⟩
    rcases hcoremeet.subset ⟨hxA, hxB⟩ with hx | hx
    · have he : x = A (0, 0) := hx
      rw [he, hFAparam 0 hI0 s, h0 s hs, h0 0 hJ0, hFBparam 0 hI0 s]
    · have he : x = A (1, 0) := hx
      rw [he, hFAparam 1 hI1 s, h1 s hs, h1 0 hJ0, hFBparam 1 hI1 s]
  have hsurj : SurjOn FA ((coreImage A ×ˢ J) ∩ (coreImage B ×ˢ J)) (P ∩ Q) := by
    intro y hy
    rcases hmeet.subset hy with ⟨s, hs, hsy⟩ | ⟨s, hs, hsy⟩
    · refine ⟨(A (0, 0), s), ⟨⟨?_, hs⟩, ?_, hs⟩, (hFAparam 0 hI0 s).trans hsy⟩
      · exact ⟨0, hI0, rfl⟩
      · exact ⟨0, hI0, (h0 0 hJ0).symm⟩
    · refine ⟨(A (1, 0), s), ⟨⟨?_, hs⟩, ?_, hs⟩, (hFAparam 1 hI1 s).trans hsy⟩
      · exact ⟨1, hI1, rfl⟩
      · exact ⟨1, hI1, (h1 0 hJ0).symm⟩
  obtain ⟨ρ, hρ, hρA, hρB⟩ := exists_isPLHomeomorphOn_union
    (hAcball.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (hBcball.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hFA hFB hcompat hsurj
  rw [← union_prod] at hρ
  have hρAp (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      ρ (A (t, 0), s) = A (t, s) :=
    (hρA ⟨⟨t, ht, rfl⟩, hs⟩).trans (hFAparam t ht s)
  have hρBp (t : ℝ) (ht : t ∈ I) (s : ℝ) (hs : s ∈ J) :
      ρ (B (t, 0), s) = B (t, s) :=
    (hρB ⟨⟨t, ht, rfl⟩, hs⟩).trans (hFBparam t ht s)
  refine ⟨ρ, hcore, hρ, ?_, hρAp, hρBp⟩
  rintro x (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩)
  · exact hρAp t ht 0 hJ0
  · exact hρBp t ht 0 hJ0

/-- A true core-circle bicollar is internally constructed from the
actual two strips.  The original second strip, including every
specified subdivision of its longitudinal coordinate, stays fixed. -/
theorem exists_bicollar_preserving_second_strip
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A Rect P) (hB : IsPLHomeomorphOn B Rect Q)
    (hPK : P ⊆ K.space) (hQK : Q ⊆ K.space)
    (hend0 : End B 0 = End A 0) (hend1 : End B 1 = End A 1)
    (hc0 : A (0, 0) = B (0, 0)) (hc1 : A (1, 0) = B (1, 0))
    (hmeet : P ∩ Q = End A 0 ∪ End A 1) :
    ∃ (A' : ℝ × ℝ → E) (ρ : E × ℝ → E),
      IsPLHomeomorphOn A' Rect P ∧ (∀ t ∈ I, A' (t, 0) = A (t, 0)) ∧
      IsPLSphere 1 (coreImage A ∪ coreImage B) ∧
      IsPLHomeomorphOn ρ ((coreImage A ∪ coreImage B) ×ˢ J) (P ∪ Q) ∧
      (∀ x ∈ coreImage A ∪ coreImage B, ρ (x, 0) = x) ∧
      (∀ t ∈ I, ∀ s ∈ J, ρ (A (t, 0), s) = A' (t, s)) ∧
      ∀ t ∈ I, ∀ s ∈ J, ρ (B (t, 0), s) = B (t, s) := by
  obtain ⟨A', hA', hcore, h0, h1⟩ := exists_aligned_first_strip
    K hK hor hA hB hPK hQK hend0 hend1 hc0 hc1 hmeet
  have hend0' : End A' 0 = End A 0 :=
    (show EqOn (fun s => A' (0, s)) (fun s => B (0, s)) J from h0).image_eq.trans hend0
  have hend1' : End A' 1 = End A 1 :=
    (show EqOn (fun s => A' (1, s)) (fun s => B (1, s)) J from h1).image_eq.trans hend1
  have hmeet' : P ∩ Q = End A' 0 ∪ End A' 1 := by rw [hend0', hend1']; exact hmeet
  obtain ⟨ρ, hcircle, hρ, hρ0, hρA, hρB⟩ := bicollar_of_aligned_strips hA' hB h0 h1 hmeet'
  have hcimage : coreImage A' = coreImage A :=
    (show EqOn (fun t => A' (t, 0)) (fun t => A (t, 0)) I from hcore).image_eq
  rw [hcimage] at hcircle hρ hρ0
  refine ⟨A', ρ, hA', hcore, hcircle, hρ, hρ0, ?_, hρB⟩
  intro t ht s hs
  have h := hρA t ht s hs
  rwa [hcore t ht] at h

end RauzyN4.TwoStripBicollar
