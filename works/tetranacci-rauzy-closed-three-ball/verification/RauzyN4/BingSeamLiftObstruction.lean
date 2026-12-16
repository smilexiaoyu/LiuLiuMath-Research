import RauzyN4.BingOriginalSphereRetraction
import DifferentialGeometry.Topology.PiecewiseLinear.CircleParametrization
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.LocallyFinite
import Mathlib.Analysis.Convex.Contractible

noncomputable section
open Set Metric Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSeamLiftObstruction
open BingOriginalSphereRetraction
set_option maxHeartbeats 1200000
set_option Elab.async false

private abbrev Plane := EuclideanSpace ℝ (Fin 2)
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

/-- A map agreeing with the given one on its entire separating level can be
reached by a homotopy if its whole image is in that level. The two interpolations
use the two actual omitted poles and coincide along the whole interface. -/
theorem homotopic_of_same_level {X : Type*} [TopologicalSpace X] (f g : C(X,S2))
    (h : C(S2,ℝ)) (r : ℝ) (lo hi : S2) (hlo : h lo < r) (hhi : r < h hi)
    (hg : ∀ x, h (g x) = r) (heq : ∀ x, h (f x) = r → g x = f x) :
    f.Homotopic g := by
  have left (x : X) (hx : h (f x) ≤ r) : f x ≠ hi := by
    intro e; exact (not_lt_of_ge (e ▸ hx)) hhi
  have right (x : X) (hx : r ≤ h (f x)) : f x ≠ lo := by
    intro e; exact (not_lt_of_ge (e ▸ hx)) hlo
  have gleft (x : X) : g x ≠ hi := fun z => hhi.ne ((congrArg h z).symm.trans (hg x)).symm
  have gright (x : X) : g x ≠ lo := fun z => hlo.ne ((congrArg h z).symm.trans (hg x))
  refine ⟨⟨⟨fun z => if h (f z.2) ≤ r then blend hi z.1 (f z.2) (g z.2)
      else blend lo z.1 (f z.2) (g z.2), ?_⟩, ?_, ?_⟩⟩
  · apply continuous_if_le (h.continuous.comp (f.continuous.comp continuous_snd)) continuous_const
    · exact continuousOn_blend hi f g _ (fun z hz => left _ hz) (fun z _ => gleft _)
    · exact continuousOn_blend lo f g _ (fun z hz => right _ hz) (fun z _ => gright _)
    · intro z hz
      change h (f z.2) = r at hz
      rw [heq _ hz, blend_same hi _ _ (left _ hz.le), blend_same lo _ _ (right _ hz.ge)]
  · intro x
    by_cases hx : h (f x) ≤ r
    · exact (if_pos hx).trans (blend_zero hi _ _ (left _ hx))
    · exact (if_neg hx).trans (blend_zero lo _ _ (right _ (le_of_not_ge hx)))
  · intro x
    by_cases hx : h (f x) ≤ r
    · exact (if_pos hx).trans (blend_one hi _ _ (gleft _))
    · exact (if_neg hx).trans (blend_one lo _ _ (gright _))

/-- A global circle lift on the full level would contract the sphere map.
One Tietze extension is taken on precisely that closed level. -/
theorem no_real_lift_on_level {X : Type*} [TopologicalSpace X] [NormalSpace X]
    (f : C(X,S2)) (h : C(S2,ℝ)) (r : ℝ) (lo hi : S2)
    (hlo : h lo < r) (hhi : r < h hi) (hf : ¬ f.Nullhomotopic)
    (j : loopCircle ≃ₜ ↥{y : S2 | h y = r}) :
    ¬ ∃ G : C(↥{x : X | h (f x) = r},ℝ),
      ∀ x : ↥{x : X | h (f x) = r}, (j (G x : loopCircle)).val = f x.val := by
  rintro ⟨G,hG⟩
  let Z := {x : X | h (f x) = r}
  have hc : IsClosed Z := isClosed_eq (h.continuous.comp f.continuous) continuous_const
  obtain ⟨F,hF⟩ := G.exists_restrict_eq hc
  let angle : C(ℝ,S2) :=
    ⟨fun t => (j (t : loopCircle)).val,
      continuous_subtype_val.comp (j.continuous.comp (AddCircle.continuous_mk' (1 : ℝ)))⟩
  let g := angle.comp F
  have hh : f.Homotopic g := homotopic_of_same_level f g h r lo hi hlo hhi
    (fun x => (j (F x : loopCircle)).property) (fun x hx => by
      let z : Z := ⟨x,hx⟩
      have eq : F x = G z := DFunLike.congr_fun hF z
      change (j (F x : loopCircle)).val = f x
      rw [eq]
      exact hG z)
  have hcontract : F.Nullhomotopic := (id_nullhomotopic ℝ).comp_left F
  obtain ⟨b,hb⟩ := hcontract.comp_right angle
  exact hf ⟨b, hh.trans hb⟩

/-- Real lifts of the restrictions on a finite disjoint closed cover glue to a
single real lift on the complete level. -/
theorem exists_piece_without_lift {Z : Type*} [TopologicalSpace Z]
    (v : C(Z,loopCircle))
    (hno : ¬ ∃ F : C(Z,ℝ), ∀ x, (F x : loopCircle) = v x)
    {ι : Type*} [Finite ι] (C : ι → Set Z) (closed : ∀ i, IsClosed (C i))
    (disj : Pairwise (fun i j => Disjoint (C i) (C j))) (cover : ⋃ i, C i = univ) :
    ∃ i, ¬ ∃ F : C(C i,ℝ), ∀ x : C i, (F x : loopCircle) = v x.val := by
  classical
  by_contra! all
  choose lift hlift using all
  have exists_index (x : Z) : ∃ i, x ∈ C i := mem_iUnion.mp (cover.symm.subset (mem_univ x))
  choose idx hidx using exists_index
  let F (x : Z) : ℝ := lift (idx x) ⟨x,hidx x⟩
  have spec (i : ι) (x : C i) : F x.val = lift i x := by
    rcases x with ⟨x,hx⟩
    have eq : idx x = i := by
      by_contra ne
      exact disjoint_left.mp (disj ne) (hidx x) hx
    subst i
    rfl
  have cont : Continuous F :=
    (locallyFinite_of_finite C).continuous cover closed (fun i =>
      continuousOn_iff_continuous_domRestrict.mpr (by
        have eq : (C i).domRestrict F = lift i := funext (spec i)
        rw [eq]
        exact (lift i).continuous))
  exact hno ⟨⟨F,cont⟩,fun x => hlift (idx x) ⟨x,hidx x⟩⟩

end RauzyN4.BingSeamLiftObstruction
