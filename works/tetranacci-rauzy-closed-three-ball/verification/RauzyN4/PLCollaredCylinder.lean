import RauzyN4.RelativeOpenPLApproximation
import RauzyN4.PositivePushHomotopy

/-!
A PL boundary collar and a positive-time inward push convert an actual
continuous annular homotopy into a PL map between the inner collar
levels.  The homotopy and every approximating value stay in the same
carrier; the two inner end maps are fixed pointwise.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PLCollaredCylinder

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem piecewiseAffine_comp_mapsTo
    {S : Set E} {T : Set F} {f : E → F} {g : F → G}
    (hf : IsPiecewiseAffineOn f S) (hg : IsPiecewiseAffineOn g T)
    (hmap : MapsTo f S T) : IsPiecewiseAffineOn (g ∘ f) S := by
  have h := hg.comp hf
  have hset : S ∩ f ⁻¹' T = S := by
    ext x
    constructor
    · exact fun hx => hx.1
    · exact fun hx => ⟨hx, hmap hx⟩
  simpa only [hset] using h

/-- The central PL cylinder is produced from actual collars and an
actual homotopy.  Its end maps are exactly the prescribed level-one
collar maps, and its whole image is in the original carrier interior. -/
theorem exists_middle_pl_map
    [FiniteDimensional ℝ F]
    {S : Set E} (hS : IsPolyhedron S) {K B : Set F}
    (r : C(I × K, K)) (hr0 : ∀ x, r (0, x) = x)
    (hrpos : ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∈ interior K)
    (ρ : F × ℝ → F)
    (hρ : IsPiecewiseAffineOn ρ (B ×ˢ Icc (0 : ℝ) 1))
    (hρK : MapsTo ρ (B ×ˢ Icc (0 : ℝ) 1) K)
    (hρ0 : ∀ x ∈ B, ρ (x, 0) = x)
    (hρpos : MapsTo ρ (B ×ˢ Ioc (0 : ℝ) 1) (interior K))
    (a b : E → F) (ha : IsPiecewiseAffineOn a S) (hb : IsPiecewiseAffineOn b S)
    (haB : MapsTo a S B) (hbB : MapsTo b S B)
    (H : C(I × S, K))
    (h0 : ∀ x : S, (H (0, x)).val = a x)
    (h1 : ∀ x : S, (H (1, x)).val = b x) :
    ∃ M : E × ℝ → F,
      IsPiecewiseAffineOn M (S ×ˢ Icc (0 : ℝ) 1) ∧
      MapsTo M (S ×ˢ Icc (0 : ℝ) 1) (interior K) ∧
      (∀ x ∈ S, M (x, 0) = ρ (a x, 1)) ∧
      (∀ x ∈ S, M (x, 1) = ρ (b x, 1)) := by
  have hBK : B ⊆ K := by
    intro x hx
    have h := hρK (show (x, (0 : ℝ)) ∈ B ×ˢ Icc (0 : ℝ) 1 from
      ⟨hx, by norm_num⟩)
    rwa [hρ0 x hx] at h
  let ι : C(interior K, K) := ContinuousMap.inclusion interior_subset
  let A0 : C(S, K) := ⟨fun x => ⟨a x, hBK (haB x.property)⟩,
    ha.continuousOn.domRestrict.subtype_mk _⟩
  let B0 : C(S, K) := ⟨fun x => ⟨b x, hBK (hbB x.property)⟩,
    hb.continuousOn.domRestrict.subtype_mk _⟩
  have hconst : IsPiecewiseAffineOn (fun _ : E => (1 : ℝ)) S :=
    (isPiecewiseAffineOn_of_affine (AffineMap.const ℝ E (1 : ℝ))
      isOpen_univ).mono_of_isPolyhedron hS (subset_univ _)
  have ha1 : IsPiecewiseAffineOn (fun x => ρ (a x, 1)) S :=
    piecewiseAffine_comp_mapsTo (ha.prod_mk hconst) hρ
      (fun x hx => ⟨haB hx, by norm_num⟩)
  have hb1 : IsPiecewiseAffineOn (fun x => ρ (b x, 1)) S :=
    piecewiseAffine_comp_mapsTo (hb.prod_mk hconst) hρ
      (fun x hx => ⟨hbB hx, by norm_num⟩)
  let A1 : C(S, interior K) :=
    ⟨fun x => ⟨ρ (a x, 1), hρpos ⟨haB x.property, by norm_num⟩⟩,
      ha1.continuousOn.domRestrict.subtype_mk _⟩
  let B1 : C(S, interior K) :=
    ⟨fun x => ⟨ρ (b x, 1), hρpos ⟨hbB x.property, by norm_num⟩⟩,
      hb1.continuousOn.domRestrict.subtype_mk _⟩
  have hcollar (v : E → F) (hv : IsPiecewiseAffineOn v S) (hvB : MapsTo v S B)
      (V0 : C(S, K)) (V1 : C(S, interior K))
      (hV0 : ∀ x : S, (V0 x).val = v x)
      (hV1 : ∀ x : S, (V1 x).val = ρ (v x, 1)) :
      V0.Homotopic (ι.comp V1) := by
    have hc : Continuous (fun q : I × S => ρ (v q.2, q.1.val)) :=
      hρ.continuousOn.comp_continuous
        ((hv.continuousOn.domRestrict.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
        (fun q => ⟨hvB q.2.property, q.1.property⟩)
    refine ⟨{
      toFun := fun q => ⟨ρ (v q.2, q.1.val), hρK ⟨hvB q.2.property, q.1.property⟩⟩
      continuous_toFun := hc.subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      exact (hρ0 (v x) (hvB x.property)).trans (hV0 x).symm
    · intro x
      apply Subtype.ext
      exact (hV1 x).symm
  have hA : A0.Homotopic (ι.comp A1) :=
    hcollar a ha haB A0 A1 (fun _ => rfl) (fun _ => rfl)
  have hB : B0.Homotopic (ι.comp B1) :=
    hcollar b hb hbB B0 B1 (fun _ => rfl) (fun _ => rfl)
  have hH : A0.Homotopic B0 := by
    refine ⟨{
      toFun := H
      continuous_toFun := H.continuous
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro x
      apply Subtype.ext
      exact h0 x
    · intro x
      apply Subtype.ext
      exact h1 x
  obtain ⟨Hinside⟩ :=
    PositivePushHomotopy.homotopic_interior_of_positive_push r hr0 hrpos A1 B1
      ((hA.symm.trans hH).trans hB)
  exact RelativeOpenPLApproximation.exists_piecewiseAffine_cylinder_of_homotopy
    hS isOpen_interior (fun x => ρ (a x, 1)) (fun x => ρ (b x, 1)) ha1 hb1
    Hinside.toContinuousMap
    (fun x => congrArg (fun y : interior K => y.val) (Hinside.apply_zero x))
    (fun x => congrArg (fun y : interior K => y.val) (Hinside.apply_one x))

end RauzyN4.PLCollaredCylinder
