import RauzyN4.IntervalCylinderFixedSection

/-!
Two actual rectangle strips in an orientable surface cannot close
with a reversal of their width interval.  The actual cylindrical
diagram is constructed from the two strips.  The resulting relative
interpolation changes only the first strip and fixes its whole core.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.TwoStripMonodromy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

abbrev unitInterval : Set ℝ := Icc (0 : ℝ) 1
abbrev widthInterval : Set ℝ := Icc (-1 : ℝ) 1
abbrev rectangle : Set (ℝ × ℝ) := unitInterval ×ˢ widthInterval

def endImage (A : ℝ × ℝ → E) (t : ℝ) : Set E :=
  (fun s : ℝ => A (t, s)) '' widthInterval

theorem swap_rectangle (a b c d : ℝ) :
    IsPLHomeomorphOn (Prod.swap : ℝ × ℝ → ℝ × ℝ)
      (Icc a b ×ˢ Icc c d) (Icc c d ×ˢ Icc a b) := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap.toAffineMap
      (isHPolytope_Icc.prod isHPolytope_Icc))
  refine ⟨fun _ hp => ⟨hp.2, hp.1⟩, ?_, ?_⟩
  · intro p _ q _ he
    exact Prod.ext (congrArg Prod.snd he) (congrArg Prod.fst he)
  · intro p hp
    exact ⟨p.swap, ⟨hp.2, hp.1⟩, rfl⟩

private theorem reverse_unit_interval :
    IsPLHomeomorphOn (fun t : ℝ => 1 - t) unitInterval unitInterval := by
  apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      (AffineMap.const ℝ ℝ (1 : ℝ) - AffineMap.id ℝ ℝ) isHPolytope_Icc)
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    change 1 - t ∈ Icc (0 : ℝ) 1
    constructor <;> linarith [ht.1, ht.2]
  · intro t _ s _ he
    change 1 - t = 1 - s at he
    linarith
  · intro t ht
    refine ⟨1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    change 1 - (1 - t) = t
    ring

/-- The end transition is not assumed to preserve orientation.
Its endpoint values follow from the actual two-strip image inside
the actual finite orientable surface. -/
theorem transition_fixes_endpoints
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A rectangle P) (hB : IsPLHomeomorphOn B rectangle Q)
    (hPK : P ⊆ K.space) (hQK : Q ⊆ K.space)
    {τ : ℝ → ℝ} (hτ : IsPLHomeomorphOn τ widthInterval widthInterval)
    (h0 : ∀ s ∈ widthInterval, B (0, s) = A (0, s))
    (h1 : ∀ s ∈ widthInterval, B (1, s) = A (1, τ s))
    (hmeet : P ∩ Q = endImage A 0 ∪ endImage A 1) :
    τ (-1) = -1 ∧ τ 1 = 1 := by
  classical
  let η : ℝ → ℝ := fun x => 2 * x - 1
  have hη : IsPLHomeomorphOn η unitInterval widthInterval := by
    simpa only [η, unitInterval, widthInterval, sub_eq_add_neg] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 0) (b := 1) (a' := -1) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have hη0 : η 0 = -1 := by dsimp only [η]; norm_num
  have hη1 : η 1 = 1 := by dsimp only [η]; norm_num
  let τi := Function.invFunOn τ widthInterval
  let v : ℝ → ℝ := τi ∘ η
  have hv : IsPLHomeomorphOn v unitInterval widthInterval := hη.trans hτ.symm
  have ht0 : IsPLHomeomorphOn (fun t : ℝ => 2 * t)
      (Icc (0 : ℝ) (1 / 2)) unitInterval := by
    simpa only [add_zero] using isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := 0) (a := 0) (b := 1 / 2) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have ht1 : IsPLHomeomorphOn (fun t : ℝ => 2 - 2 * t)
      (Icc (1 / 2 : ℝ) 1) unitInterval := by
    have h := isPLHomeomorphOn_mul_add_Icc
      (m := 2) (c := -1) (a := 1 / 2) (b := 1) (a' := 0) (b' := 1)
      (by norm_num) (by norm_num) (by norm_num)
    exact (h.trans reverse_unit_interval).congr (fun t _ => by
      change 2 - 2 * t = 1 - (2 * t + -1)
      ring)
  let F : ℝ × ℝ → E := fun p => A (2 * p.2, η p.1)
  let G : ℝ × ℝ → E := fun p => B (2 - 2 * p.2, v p.1)
  have hF : IsPLHomeomorphOn F (unitInterval ×ˢ Icc (0 : ℝ) (1 / 2)) P :=
    ((hη.prodMap ht0).trans (swap_rectangle (-1) 1 0 1)).trans hA
  have hG : IsPLHomeomorphOn G (unitInterval ×ˢ Icc (1 / 2 : ℝ) 1) Q :=
    ((hv.prodMap ht1).trans (swap_rectangle (-1) 1 0 1)).trans hB
  have hFslice (t : ℝ) : F '' (unitInterval ×ˢ {t}) = endImage A (2 * t) := by
    rw [prod_singleton, image_image]
    change ((fun s => A (2 * t, s)) ∘ η) '' unitInterval = _
    rw [image_comp, hη.image_eq]
    rfl
  have hGslice (t : ℝ) : G '' (unitInterval ×ˢ {t}) = endImage B (2 - 2 * t) := by
    rw [prod_singleton, image_image]
    change ((fun s => B (2 - 2 * t, s)) ∘ v) '' unitInterval = _
    rw [image_comp, hv.image_eq]
    rfl
  have hF0 : F '' (unitInterval ×ˢ {(0 : ℝ)}) = endImage A 0 := by
    rw [hFslice, mul_zero]
  have hFm : F '' (unitInterval ×ˢ {(1 / 2 : ℝ)}) = endImage A 1 := by
    rw [hFslice, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
  have hG1 : G '' (unitInterval ×ˢ {(1 : ℝ)}) = endImage A 0 := by
    rw [hGslice, show (2 : ℝ) - 2 * 1 = 0 by norm_num]
    exact (show EqOn (fun s => B (0, s)) (fun s => A (0, s)) widthInterval from h0).image_eq
  have hmid : EqOn F G (unitInterval ×ˢ {(1 / 2 : ℝ)}) := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    have ht' : t = 1 / 2 := ht
    subst t
    change A (2 * (1 / 2), η x) = B (2 - 2 * (1 / 2), v x)
    rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num, h1 (v x) (hv.bijOn.mapsTo hx)]
    change A (1, η x) = A (1, τ (τi (η x)))
    rw [hτ.bijOn.invOn_invFunOn.2 (hη.bijOn.mapsTo hx)]
  let L := unitInterval ×ˢ Icc (0 : ℝ) (1 / 2)
  let Φ := L.piecewise F G
  have hΦ : IsCylindricalDiagram Φ unitInterval (P ∪ Q) := by
    convert (isCylindricalDiagram_piecewise isHPolytope_Icc.isPolyhedron
      hF hG hF0 hG1 hFm hmid hmeet) using 1
    funext p
    dsimp only [Φ, L, unitInterval, Set.piecewise]
    split_ifs <;> rfl
  have hΦ0 (x : ℝ) (hx : x ∈ unitInterval) : Φ (x, 0) = A (0, η x) := by
    rw [show Φ (x, 0) = F (x, 0) from L.piecewise_eq_of_mem F G ⟨hx, by norm_num⟩]
    change A (2 * 0, η x) = _
    rw [mul_zero]
  have hΦ1 (x : ℝ) (hx : x ∈ unitInterval) : Φ (x, 1) = B (0, v x) := by
    have hn : (x, (1 : ℝ)) ∉ L := by
      intro h
      have hh : (1 : ℝ) ≤ 1 / 2 := h.2.2
      norm_num at hh
    rw [show Φ (x, 1) = G (x, 1) from L.piecewise_eq_of_notMem F G hn]
    change B (2 - 2 * 1, v x) = _
    norm_num
  let u : ℝ → ℝ := Function.invFunOn η unitInterval ∘ τ ∘ η
  have hu : IsPLHomeomorphOn u unitInterval unitInterval := (hη.trans hτ).trans hη.symm
  have hηu (x : ℝ) (hx : x ∈ unitInterval) : η (u x) = τ (η x) :=
    hη.bijOn.invOn_invFunOn.2 (hτ.bijOn.mapsTo (hη.bijOn.mapsTo hx))
  have hvu (x : ℝ) (hx : x ∈ unitInterval) : v (u x) = η x := by
    change τi (η (u x)) = η x
    rw [hηu x hx]
    exact hτ.bijOn.invOn_invFunOn.1 (hη.bijOn.mapsTo hx)
  have hfu : ∀ x ∈ unitInterval, Φ (x, 0) = Φ (u x, 1) := by
    intro x hx
    rw [hΦ0 x hx, hΦ1 (u x) (hu.bijOn.mapsTo hx),
      h0 (v (u x)) (hv.bijOn.mapsTo (hu.bijOn.mapsTo hx)), hvu x hx]
  obtain ⟨hu0, hu1⟩ := hΦ.endMap_endpoints_of_isOrientable K hK hor
    (union_subset hPK hQK) hu hfu
  constructor
  · have h := hηu 0 (by norm_num)
    rw [hu0, hη0] at h
    exact h.symm
  · have h := hηu 1 (by norm_num)
    rw [hu1, hη1] at h
    exact h.symm

/-- Correct only the first strip.  The second strip keeps every
point of its original parameter, and the whole first core is fixed. -/
theorem align_first_strip
    (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 2 K) (hor : IsOrientable 2 K)
    {P Q : Set E} {A B : ℝ × ℝ → E}
    (hA : IsPLHomeomorphOn A rectangle P) (hB : IsPLHomeomorphOn B rectangle Q)
    (hPK : P ⊆ K.space) (hQK : Q ⊆ K.space)
    {τ : ℝ → ℝ} (hτ : IsPLHomeomorphOn τ widthInterval widthInterval) (hτ0 : τ 0 = 0)
    (h0 : ∀ s ∈ widthInterval, B (0, s) = A (0, s))
    (h1 : ∀ s ∈ widthInterval, B (1, s) = A (1, τ s))
    (hmeet : P ∩ Q = endImage A 0 ∪ endImage A 1) :
    ∃ A' : ℝ × ℝ → E, IsPLHomeomorphOn A' rectangle P ∧
      (∀ t ∈ unitInterval, A' (t, 0) = A (t, 0)) ∧
      (∀ s ∈ widthInterval, A' (0, s) = B (0, s)) ∧
      (∀ s ∈ widthInterval, A' (1, s) = B (1, s)) ∧
      (∀ t ∈ unitInterval, A' (t, -1) = A (t, -1)) ∧
      ∀ t ∈ unitInterval, A' (t, 1) = A (t, 1) := by
  obtain ⟨hτm, hτp⟩ := transition_fixes_endpoints K hK hor hA hB hPK hQK hτ h0 h1 hmeet
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, hΨm, hΨc, hΨp⟩ :=
    IntervalCylinderFixedSection.exists_fixing_section (a := -1) (c := 0) (b := 1)
      (by norm_num) (by norm_num) hτ hτm hτ0 hτp
  let A' : ℝ × ℝ → E := A ∘ Prod.swap ∘ Ψ ∘ Prod.swap
  have hA' : IsPLHomeomorphOn A' rectangle P :=
    (((swap_rectangle 0 1 (-1) 1).trans hΨ).trans (swap_rectangle (-1) 1 0 1)).trans hA
  refine ⟨A', hA', ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    change A (Prod.swap (Ψ (0, t))) = A (t, 0)
    rw [hΨc t ht]
    rfl
  · intro s hs
    change A (Prod.swap (Ψ (s, 0))) = B (0, s)
    rw [hΨ0 s hs]
    exact (h0 s hs).symm
  · intro s hs
    change A (Prod.swap (Ψ (s, 1))) = B (1, s)
    rw [hΨ1 s hs]
    exact (h1 s hs).symm
  · intro t ht
    change A (Prod.swap (Ψ (-1, t))) = A (t, -1)
    rw [hΨm t ht]
    rfl
  · intro t ht
    change A (Prod.swap (Ψ (1, t))) = A (t, 1)
    rw [hΨp t ht]
    rfl

end RauzyN4.TwoStripMonodromy
