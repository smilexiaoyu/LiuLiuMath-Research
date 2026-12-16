import RauzyN4.PinnedLoopCompatible

/-!
The actual two-piece middle-band surgery is piecewise affine on the
same standard PL annulus.  This supplies the PL map, not merely its
continuous representative.  Paired source circles and their level
coordinates are handled by AnnulusEssentialLevels.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnulusBandSplicePL

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {S E : Type*} [NormedAddCommGroup S] [NormedSpace ℝ S]
  [FiniteDimensional ℝ S] [NormedAddCommGroup E] [NormedSpace ℝ E]

def lowerInput (a : ℝ) (ψ : S → S) (q : S × ℝ) : S × ℝ :=
  (ψ q.1, (2 * a) * q.2)

def upperInput (b : ℝ) (q : S × ℝ) : S × ℝ :=
  (q.1, (2 * (1 - b)) * q.2 + (2 * b - 1))

def splice (B : Set S) (f : S × ℝ → E) (a b : ℝ) (ψ : S → S) : S × ℝ → E :=
  (B ×ˢ Icc (0 : ℝ) (1 / 2)).piecewise
    (f ∘ lowerInput a ψ) (f ∘ upperInput b)

private theorem lowerInput_piecewiseAffine {B : Set S} {ψ : S → S}
    (hψ : IsPiecewiseAffineOn ψ B) (a : ℝ) :
    IsPiecewiseAffineOn (lowerInput a ψ) (B ×ˢ Icc (0 : ℝ) (1 / 2)) := by
  exact hψ.prodMap (isPiecewiseAffineOn_of_affine_of_isHPolytope
    ((2 * a) • AffineMap.id ℝ ℝ) isHPolytope_Icc)

private theorem upperInput_piecewiseAffine {B : Set S} (hB : IsPolyhedron B) (b : ℝ) :
    IsPiecewiseAffineOn (upperInput b) (B ×ˢ Icc (1 / 2 : ℝ) 1) := by
  exact hB.isPLHomeomorphOn_id.isPiecewiseAffineOn.prodMap
    (isPiecewiseAffineOn_of_affine_of_isHPolytope
      ((2 * (1 - b)) • AffineMap.id ℝ ℝ + AffineMap.const ℝ ℝ (2 * b - 1))
      isHPolytope_Icc)

theorem splice_isPiecewiseAffineOn {B : Set S} (hB : IsPolyhedron B)
    {f : S × ℝ → E} (hf : IsPiecewiseAffineOn f (B ×ˢ Icc (0 : ℝ) 1))
    {ψ : S → S} (hψ : IsPLHomeomorphOn ψ B B)
    {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hpair : ∀ z ∈ B, f (ψ z, a) = f (z, b)) :
    IsPiecewiseAffineOn (splice B f a b ψ) (B ×ˢ Icc (0 : ℝ) 1) := by
  have hLpoly : IsPolyhedron (B ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    hB.prod isHPolytope_Icc.isPolyhedron
  have hRpoly : IsPolyhedron (B ×ˢ Icc (1 / 2 : ℝ) 1) :=
    hB.prod isHPolytope_Icc.isPolyhedron
  have hLmap : MapsTo (lowerInput a ψ) (B ×ˢ Icc (0 : ℝ) (1 / 2))
      (B ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨hψ.bijOn.mapsTo hz, ?_⟩
    change 0 ≤ (2 * a) * t ∧ (2 * a) * t ≤ 1
    constructor
    · exact mul_nonneg (mul_nonneg (by norm_num) ha.1) ht.1
    · nlinarith [ha.1, ha.2, ht.1, ht.2]
  have hRmap : MapsTo (upperInput b) (B ×ˢ Icc (1 / 2 : ℝ) 1)
      (B ×ˢ Icc (0 : ℝ) 1) := by
    rintro ⟨z, t⟩ ⟨hz, ht⟩
    refine ⟨hz, ?_⟩
    change 0 ≤ (2 * (1 - b)) * t + (2 * b - 1) ∧
      (2 * (1 - b)) * t + (2 * b - 1) ≤ 1
    constructor <;> nlinarith [hb.1, hb.2, ht.1, ht.2]
  have hL : IsPiecewiseAffineOn (f ∘ lowerInput a ψ) (B ×ˢ Icc (0 : ℝ) (1 / 2)) :=
    (hf.comp (lowerInput_piecewiseAffine hψ.isPiecewiseAffineOn a)).mono_of_isPolyhedron
      hLpoly (fun q hq => ⟨hq, hLmap hq⟩)
  have hR : IsPiecewiseAffineOn (f ∘ upperInput b) (B ×ˢ Icc (1 / 2 : ℝ) 1) :=
    (hf.comp (upperInput_piecewiseAffine hB b)).mono_of_isPolyhedron
      hRpoly (fun q hq => ⟨hq, hRmap hq⟩)
  have hcommon : EqOn (f ∘ lowerInput a ψ) (f ∘ upperInput b)
      ((B ×ˢ Icc (0 : ℝ) (1 / 2)) ∩ (B ×ˢ Icc (1 / 2 : ℝ) 1)) := by
    rintro ⟨z, t⟩ ⟨⟨hz, htL⟩, ⟨_, htR⟩⟩
    have ht : t = 1 / 2 := le_antisymm htL.2 htR.1
    subst t
    have hla : (2 * a) * (1 / 2) = a := by ring
    have hrb : (2 * (1 - b)) * (1 / 2) + (2 * b - 1) = b := by ring
    simpa only [Function.comp_apply, lowerInput, upperInput, hla, hrb] using hpair z hz
  have hcover : (B ×ˢ Icc (0 : ℝ) (1 / 2)) ∪ (B ×ˢ Icc (1 / 2 : ℝ) 1) =
      B ×ˢ Icc (0 : ℝ) 1 := by
    ext ⟨z, t⟩
    constructor
    · rintro (⟨hz, ht⟩ | ⟨hz, ht⟩) <;> exact ⟨hz, by constructor <;> linarith [ht.1, ht.2]⟩
    · rintro ⟨hz, ht⟩
      by_cases hm : t ≤ 1 / 2
      · exact Or.inl ⟨hz, ht.1, hm⟩
      · exact Or.inr ⟨hz, (not_le.mp hm).le, ht.2⟩
  have h := hL.piecewise_of_isClosed hR hLpoly.isClosed hRpoly.isClosed hcommon
  rw [hcover] at h
  apply h.congr
  intro q _
  simp only [splice, Set.piecewise]
  split_ifs <;> rfl

theorem splice_zero {B : Set S} (f : S × ℝ → E) (a b : ℝ) (ψ : S → S)
    {z : S} (hz : z ∈ B) : splice B f a b ψ (z, 0) = f (ψ z, 0) := by
  have hmem : (z, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) (1 / 2) := ⟨hz, by norm_num⟩
  unfold splice
  rw [piecewise_eq_of_mem _ _ _ hmem]
  simp [lowerInput]

theorem splice_one {B : Set S} (f : S × ℝ → E) (a b : ℝ) (ψ : S → S)
    (z : S) : splice B f a b ψ (z, 1) = f (z, 1) := by
  have hnot : (z, (1 : ℝ)) ∉ B ×ˢ Icc (0 : ℝ) (1 / 2) := by
    rintro ⟨_, h⟩
    norm_num at h
  have htime : 2 * (1 - b) + (2 * b - 1) = 1 := by ring
  unfold splice
  rw [piecewise_eq_of_notMem _ _ _ hnot]
  simp [upperInput, htime]

end RauzyN4.AnnulusBandSplicePL
