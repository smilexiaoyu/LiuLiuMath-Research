import RauzyN4.AnnularPrismBandHomotopy
import RauzyN4.AnnularPrismMapGeometry

/-!
Fundamental-group consequences of actual product coordinates.

A product-preserving map induces isomorphisms on its actual bands as
soon as its actual fiber map does.  An actual band includes injectively
on fundamental groups into the whole space as soon as one actual
product level does.  The first assertion uses literal commuting
projections.  The second uses an explicit homotopy inside the original
product, including the actual moving basepoint track.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology

namespace RauzyN4.AnnularPrismBandMaps

open AnnularPrismClosedCut AnnularPrismBandHomotopy

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

private theorem map_comp_eq {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S) :
    (FundamentalGroup.map g (f x)).comp (FundamentalGroup.map f x) =
      FundamentalGroup.map (g.comp f) x := by
  apply MonoidHom.ext
  intro q
  change Path.Homotopic.Quotient.map
      (Path.Homotopic.Quotient.map q f) g = Path.Homotopic.Quotient.map q (g.comp f)
  rw [← Path.Homotopic.Quotient.map_comp]

private theorem map_comp_bijective {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S)
    (hf : Function.Bijective (FundamentalGroup.map f x))
    (hg : Function.Bijective (FundamentalGroup.map g (f x))) :
    Function.Bijective (FundamentalGroup.map (g.comp f) x) := by
  rw [← map_comp_eq]
  exact hg.comp hf

private theorem map_bijective_of_comp {S T U : Type*}
    [TopologicalSpace S] [TopologicalSpace T] [TopologicalSpace U]
    (f : C(S, T)) (g : C(T, U)) (x : S)
    (hg : Function.Injective (FundamentalGroup.map g (f x)))
    (hcomp : Function.Bijective (FundamentalGroup.map (g.comp f) x)) :
    Function.Bijective (FundamentalGroup.map f x) := by
  have h := hcomp
  rw [← map_comp_eq] at h
  constructor
  · exact fun a b hab => h.1 (congrArg (FundamentalGroup.map g (f x)) hab)
  · intro q
    obtain ⟨p, hp⟩ := h.2 (FundamentalGroup.map g (f x) q)
    exact ⟨p, hg hp⟩

/-- The actual endpoint track pays basepoint transport in the
injectivity statement; the homotopy need not fix the basepoint. -/
theorem map_injective_of_homotopy {S T : Type*}
    [TopologicalSpace S] [TopologicalSpace T]
    {f g : C(S, T)} (H : f.Homotopy g) (x : S)
    (hg : Function.Injective (FundamentalGroup.map g x)) :
    Function.Injective (FundamentalGroup.map f x) := by
  let r : FundamentalGroupoid.mk (f x) ⟶ FundamentalGroupoid.mk (g x) :=
    Path.Homotopic.Quotient.mk (H.evalAt x)
  have hnatural (q : FundamentalGroup S x) :
      (FundamentalGroupoid.map f).map q ≫ r =
        r ≫ (FundamentalGroupoid.map g).map q := by
    induction q using Path.Homotopic.Quotient.ind with
    | mk p => exact Quotient.sound (Path.Homotopic.map_trans_evalAt H p)
  intro p q hpq
  apply hg
  have heq : r ≫ (FundamentalGroupoid.map g).map p =
      r ≫ (FundamentalGroupoid.map g).map q := by
    rw [← hnatural p, ← hnatural q]
    exact congrArg (fun z => z ≫ r) hpq
  have hcancel := congrArg (fun z => Groupoid.inv r ≫ z) heq
  simpa [Category.assoc] using hcancel

section Detection

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]
  {W : Set X} (e : (A × unitInterval) ≃ₜ W)

def levelMap (s : unitInterval) : C(A, X) :=
  ⟨fun a => (e (a, s) : X),
    (continuous_subtype_val.comp e.continuous).comp
      (continuous_id.prodMk continuous_const)⟩

def ambientMap (a b : ℝ) : C(↥(band e a b), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def levelTime (a b : ℝ) (s u : unitInterval) (x : band e a b) :
    unitInterval := by
  let r : ℝ := (1 - (u : ℝ)) * (s : ℝ) +
    (u : ℝ) * ((coordinates e a b x).2 : ℝ)
  have hr : r ∈ Icc (0 : ℝ) 1 := by
    simpa only [r, smul_eq_mul, mem_Icc] using
      (convex_Icc (0 : ℝ) 1 : Convex ℝ (Icc (0 : ℝ) 1)) s.property
        (coordinates e a b x).2.property (sub_nonneg.mpr u.property.2)
        u.property.1 (by ring)
  exact ⟨r, hr⟩

private theorem continuous_levelTime (a b : ℝ) (s : unitInterval) :
    Continuous (fun q : unitInterval × ↥(band e a b) =>
      levelTime e a b s q.1 q.2) := by
  apply Continuous.subtype_mk
  change Continuous (fun q : unitInterval × ↥(band e a b) =>
    (1 - (q.1 : ℝ)) * (s : ℝ) +
      (q.1 : ℝ) * ((coordinates e a b q.2).2 : ℝ))
  fun_prop

/-- The original product itself carries the actual homotopy from any
specified level to the inclusion of the actual band. -/
def levelHomotopy (a b : ℝ) (s : unitInterval) :
    ((levelMap e s).comp (projection e a b)).Homotopy (ambientMap e a b) where
  toFun q := (e ((coordinates e a b q.2).1, levelTime e a b s q.1 q.2) : X)
  continuous_toFun :=
    (continuous_subtype_val.comp e.continuous).comp
      ((continuous_fst.comp ((coordinates e a b).continuous.comp continuous_snd)).prodMk
        (continuous_levelTime e a b s))
  map_zero_left x := by
    change (e ((coordinates e a b x).1, levelTime e a b s 0 x) : X) =
      (e ((coordinates e a b x).1, s) : X)
    apply congrArg (fun p : A × unitInterval => (e p : X))
    refine Prod.ext rfl ?_
    apply Subtype.ext
    simp [levelTime]
  map_one_left x := by
    change (e ((coordinates e a b x).1, levelTime e a b s 1 x) : X) = (x : X)
    calc
      (e ((coordinates e a b x).1, levelTime e a b s 1 x) : X) =
          (e (coordinates e a b x) : X) := by
        apply congrArg (fun p : A × unitInterval => (e p : X))
        refine Prod.ext rfl ?_
        apply Subtype.ext
        simp [levelTime]
      _ = (x : X) := rebuild e a b x

/-- A detector on a genuine product level proves that the entire actual
band embeds on fundamental groups into the ambient space. -/
theorem ambient_injective_of_level_injective {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (s : unitInterval) (x : band e a b)
    (hs : Function.Injective (FundamentalGroup.map (levelMap e s) (projection e a b x))) :
    Function.Injective (FundamentalGroup.map (ambientMap e a b) x) := by
  apply map_injective_of_homotopy (levelHomotopy e a b s).symm x
  rw [← map_comp_eq]
  exact hs.comp (fundamentalGroup_projection_bijective e ha hb hab x).1

end Detection

section Maps

variable {A B X Y : Type*} [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace X] [TopologicalSpace Y]
  {WS : Set X} {WT : Set Y}
  (es : (A × unitInterval) ≃ₜ WS) (et : (B × unitInterval) ≃ₜ WT)
  (f : C(X, Y)) (j : C(A, B))
  (htrace : f ⁻¹' WT = WS)
  (hcomm : ∀ p : A × unitInterval, f (es p) = (et (j p.1, p.2) : Y))

/-- The literal restriction of the original map to its actual band. -/
def bandMap (a b : ℝ) : C(↥(band es a b), ↥(band et a b)) :=
  ⟨fun x => ⟨f x,
      AnnularPrismMapGeometry.mapsTo_band es et f j htrace hcomm a b x.property⟩,
    (f.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem projection_commutes (a b : ℝ) :
    (projection et a b).comp (bandMap es et f j htrace hcomm a b) =
      j.comp (projection es a b) := by
  apply ContinuousMap.ext
  intro x
  have heq : coordinates et a b (bandMap es et f j htrace hcomm a b x) =
      (j (coordinates es a b x).1, (coordinates es a b x).2) := by
    apply et.injective
    apply Subtype.ext
    calc
      (et (coordinates et a b (bandMap es et f j htrace hcomm a b x)) : Y) =
          f (x : X) := rebuild et a b _
      _ = f (es (coordinates es a b x)) := congrArg f (rebuild es a b x).symm
      _ = (et (j (coordinates es a b x).1, (coordinates es a b x).2) : Y) :=
        hcomm (coordinates es a b x)
  exact congrArg Prod.fst heq

/-- A genuine product formula transfers the actual fiber isomorphism
to the literal restricted map on every nonempty interior band. -/
theorem bandMap_bijective_of_fiber_bijective {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (x : band es a b)
    (hj : Function.Bijective (FundamentalGroup.map j (projection es a b x))) :
    Function.Bijective
      (FundamentalGroup.map (bandMap es et f j htrace hcomm a b) x) := by
  apply map_bijective_of_comp _ (projection et a b) x
    (fundamentalGroup_projection_bijective et ha hb hab
      (bandMap es et f j htrace hcomm a b x)).1
  rw [projection_commutes]
  exact map_comp_bijective (projection es a b) j x
    (fundamentalGroup_projection_bijective es ha hb hab x) hj

/-- This form is convenient when the actual fiber isomorphism has
already been proved at every basepoint by a concrete annulus model. -/
theorem all_band_maps_bijective_of_fiber_bijective
    (hj : ∀ a : A, Function.Bijective (FundamentalGroup.map j a))
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) (x : band es a b) :
    Function.Bijective
      (FundamentalGroup.map (bandMap es et f j htrace hcomm a b) x) :=
  bandMap_bijective_of_fiber_bijective es et f j htrace hcomm ha hb hab x
    (hj (projection es a b x))

end Maps
end RauzyN4.AnnularPrismBandMaps
