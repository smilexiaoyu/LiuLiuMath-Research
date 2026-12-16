import RauzyN4.BingSmallSquareFilling
import RauzyN4.BingFinitePatchGluing
import Mathlib.Topology.Subpath
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Tactic

/-!
Independent continuation research. NOT NATIVE VERIFIED.
This module is not part of either frozen or currently compiling scope.

The finite rectangles are pasted on their original horizontal parameter
intervals. This preserves pointwise closeness to the first original loop;
an abstract concatenation homotopy would retain only whole-range control.
The chosen vertical path is indexed by the circle point, so the first and
last vertical edges coincide before descending the entire periodic square.
No rectangle family, annulus or parameter matching is a public input.
-/

noncomputable section
open Set Topology Metric Classical
open DifferentialGeometry.Topology
open scoped ContinuousMap

namespace RauzyN4.BingPointwiseLoopAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 7000000

private def intervalCircle : C(unitInterval, loopCircle) :=
  ⟨fun t => (t.val : loopCircle),
    (AddCircle.continuous_mk' (1 : ℝ)).comp continuous_subtype_val⟩

private theorem intervalCircle_zero : intervalCircle 0 = 0 := rfl

private theorem intervalCircle_one : intervalCircle 1 = 0 := AddCircle.coe_period (1 : ℝ)

/-- The actual inverse affine coordinate, clipped outside the strip.
The clipping gives a globally continuous map, even for a zero-width strip. -/
private def stripCoordinate (a b s : unitInterval) : unitInterval :=
  Set.projIcc 0 1 zero_le_one (((s : ℝ) - a) / ((b : ℝ) - a))

private theorem continuous_stripCoordinate (a b : unitInterval) :
    Continuous (stripCoordinate a b) := by
  exact continuous_projIcc.comp
    ((continuous_subtype_val.sub continuous_const).div_const _)

private theorem stripCoordinate_left (a b : unitInterval) :
    stripCoordinate a b a = 0 := by
  apply Subtype.ext
  simp [stripCoordinate]

private theorem stripCoordinate_right {a b : unitInterval} (hne : a ≠ b) :
    stripCoordinate a b b = 1 := by
  have hn : (b : ℝ) - a ≠ 0 := by
    intro h
    exact hne (Subtype.ext (sub_eq_zero.mp h).symm)
  apply Subtype.ext
  simp [stripCoordinate, hn]

private theorem convexComb_stripCoordinate {a b s : unitInterval}
    (hs : s ∈ Icc a b) : Icc.convexComb a b (stripCoordinate a b s) = s := by
  by_cases hab : a = b
  · have has : s = a := le_antisymm (hs.2.trans hab.symm.le) hs.1
    subst s
    subst b
    exact Icc.convexComb_eq _ _
  have hab' : (a : ℝ) < b :=
    lt_of_le_of_ne (le_trans hs.1 hs.2) (fun h => hab (Subtype.ext h))
  have hden : 0 < (b : ℝ) - a := sub_pos.mpr hab'
  have hratio : ((s : ℝ) - a) / ((b : ℝ) - a) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (sub_nonneg.mpr hs.1) hden.le
    · exact (div_le_one hden).mpr
        (sub_le_sub_right (show (s : ℝ) ≤ (b : ℝ) from hs.2) (a : ℝ))
  apply Subtype.ext
  rw [Icc.coe_convexComb]
  have hc : (stripCoordinate a b s : ℝ) =
      ((s : ℝ) - a) / ((b : ℝ) - a) := by
    exact congrArg Subtype.val (Set.projIcc_of_mem zero_le_one hratio)
  rw [hc]
  field_simp [ne_of_gt hden]
  <;> ring

private theorem partition_cover (t : ℕ → unitInterval) (ht : Monotone t) :
    ∀ N : ℕ, ∀ s : unitInterval, t 0 ≤ s → s ≤ t (N + 1) →
      ∃ i : Fin (N + 1), s ∈ Icc (t i.val) (t (i.val + 1)) := by
  intro N
  induction N with
  | zero =>
      intro s hs0 hs1
      exact ⟨0, hs0, hs1⟩
  | succ N ih =>
      intro s hs0 hsN
      by_cases hs : s ≤ t (N + 1)
      · obtain ⟨i, hi⟩ := ih s hs0 hs
        exact ⟨i.castSucc, hi⟩
      · exact ⟨Fin.last (N + 1), (lt_of_not_ge hs).le, hsN⟩

section Topological

variable {X : Type*} [TopologicalSpace X]

private def restrictPath {x y : X} (S : Set X) (p : Path x y)
    (hp : ∀ t, p t ∈ S) :
    Path (⟨x, by simpa only [p.source] using hp 0⟩ : S)
      (⟨y, by simpa only [p.target] using hp 1⟩ : S) where
  toFun t := ⟨p t, hp t⟩
  continuous_toFun := p.continuous.subtype_mk _
  source' := Subtype.ext p.source
  target' := Subtype.ext p.target

private def periodicHomotopy
    (gamma0 gamma1 : C(loopCircle, X))
    (F : C(unitInterval × unitInterval, X))
    (h0 : ∀ s, F (0, s) = gamma0 (intervalCircle s))
    (h1 : ∀ s, F (1, s) = gamma1 (intervalCircle s))
    (hperiod : ∀ t, F (t, 0) = F (t, 1)) : gamma0.Homotopy gamma1 := by
  let p (t : unitInterval) : Path (F (t, 0)) (F (t, 0)) :=
    { toFun := fun s => F (t, s)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hperiod t).symm }
  refine
    { toFun := fun z => pathToCircle (p z.1) z.2
      continuous_toFun := ?_
      map_zero_left := ?_
      map_one_left := ?_ }
  · apply (unitInterval_to_loopCircle_prod_quotient unitInterval).continuous_iff.mpr
    exact F.continuous.congr fun z => (pathToCircle_coe (p z.1) z.2).symm
  · intro z
    obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective z
    exact (pathToCircle_coe (p 0) s).trans (h0 s)
  · intro z
    obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective z
    exact (pathToCircle_coe (p 1) s).trans (h1 s)

private theorem periodicHomotopy_apply
    (gamma0 gamma1 : C(loopCircle, X))
    (F : C(unitInterval × unitInterval, X))
    (h0 : ∀ s, F (0, s) = gamma0 (intervalCircle s))
    (h1 : ∀ s, F (1, s) = gamma1 (intervalCircle s))
    (hperiod : ∀ t, F (t, 0) = F (t, 1)) (t s : unitInterval) :
    periodicHomotopy gamma0 gamma1 F h0 h1 hperiod (t, intervalCircle s) = F (t, s) := by
  let p : Path (F (t, 0)) (F (t, 0)) :=
    { toFun := fun r => F (t, r)
      continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
      source' := rfl
      target' := (hperiod t).symm }
  change pathToCircle p (intervalCircle s) = F (t, s)
  exact pathToCircle_coe p s

end Topological

variable {Y : Type*} [MetricSpace Y]

/-- Actual pointwise-controlled free-loop homotopy. The radius is chosen
before the loops, and every intermediate point stays close to the same
original circle parameter. All strip maps are constructed and pasted. -/
theorem exists_uniform_pointwise_close_loop_homotopy
    {U K : Set Y}
    (hpaths : ∀ eta : ℝ, 0 < eta →
      ∃ rho : ℝ, 0 < rho ∧ rho ≤ eta ∧
        ∀ p ∈ K, ∀ x y : Y,
          x ∈ U ∩ ball p rho → y ∈ U ∩ ball p rho →
            JoinedIn (U ∩ ball p eta) x y)
    (hfill : BingCircleControl.SmallCircleFilling U)
    {epsilon : ℝ} (hepsilon : 0 < epsilon) :
    ∃ delta : ℝ, 0 < delta ∧ delta ≤ epsilon ∧
      ∀ gamma0 gamma1 : C(loopCircle, Y),
        range gamma0 ⊆ U ∩ K → range gamma1 ⊆ U →
        (∀ z, dist (gamma0 z) (gamma1 z) < delta) →
        ∃ H : gamma0.Homotopy gamma1,
          ∀ z : unitInterval × loopCircle,
            H z ∈ U ∧ dist (H z) (gamma0 z.2) < epsilon := by
  obtain ⟨sigma, hsigma, hsigmaE, hsquare⟩ :=
    BingSmallSquareFilling.exists_uniform_small_square_filling hfill (half_pos hepsilon)
  obtain ⟨rho, hrho, hrhoS, hjoin⟩ := hpaths (sigma / 4) (by positivity)
  have hrhoE : rho ≤ epsilon := by linarith
  refine ⟨rho, hrho, hrhoE, ?_⟩
  intro gamma0 gamma1 hgamma0 hgamma1 hclose
  have hvertical (z : loopCircle) :
      JoinedIn (U ∩ ball (gamma0 z) (sigma / 4)) (gamma0 z) (gamma1 z) :=
    hjoin (gamma0 z) (hgamma0 ⟨z, rfl⟩).2 _ _
      ⟨(hgamma0 ⟨z, rfl⟩).1, mem_ball_self hrho⟩
      ⟨hgamma1 ⟨z, rfl⟩, by simpa only [mem_ball, dist_comm] using hclose z⟩
  let vertical (z : loopCircle) : Path (gamma0 z) (gamma1 z) :=
    (hvertical z).somePath
  have hvnear (z : loopCircle) (s : unitInterval) :
      vertical z s ∈ U ∩ ball (gamma0 z) (sigma / 4) :=
    (hvertical z).somePath_mem s
  let p0 : C(unitInterval, Y) := gamma0.comp intervalCircle
  let O : unitInterval → Set unitInterval :=
    fun s => p0 ⁻¹' ball (p0 s) (sigma / 8)
  have hO : ∀ s, IsOpen (O s) := fun s => isOpen_ball.preimage p0.continuous
  have hcover : univ ⊆ ⋃ s, O s := by
    intro s _
    exact mem_iUnion.mpr ⟨s, mem_ball_self (by positivity)⟩
  obtain ⟨t, ht0, htmono, ⟨N, hN⟩, hinterval⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval hO hcover
  have htN : t (N + 1) = 1 := hN (N + 1) (Nat.le_succ N)
  have hosc (n : ℕ) (s : unitInterval)
      (hs : s ∈ Icc (t n) (t (n + 1))) :
      dist (p0 s) (p0 (t n)) < sigma / 4 := by
    obtain ⟨u, hu⟩ := hinterval n
    have hsu := hu hs
    have hnu := hu ⟨le_rfl, htmono (Nat.le_succ n)⟩
    change dist (p0 s) (p0 u) < sigma / 8 at hsu
    change dist (p0 (t n)) (p0 u) < sigma / 8 at hnu
    have htri := dist_triangle (p0 s) (p0 u) (p0 (t n))
    rw [dist_comm (p0 u) (p0 (t n))] at htri
    linarith
  let P : Path (gamma0 0) (gamma0 0) := circleToPath ⟨gamma0, rfl⟩
  let Q : Path (gamma1 0) (gamma1 0) := circleToPath ⟨gamma1, rfl⟩
  have hcell (i : Fin (N + 1)) :
      ∃ F : C(unitInterval × unitInterval, Y),
        range F ⊆ U ∩ ball (p0 (t i.val)) (epsilon / 2) ∧
        (∀ s, F (0, s) = P.subpath (t i.val) (t (i.val + 1)) s) ∧
        (∀ s, F (1, s) = Q.subpath (t i.val) (t (i.val + 1)) s) ∧
        (∀ r, F (r, 0) = vertical (intervalCircle (t i.val)) r) ∧
        (∀ r, F (r, 1) = vertical (intervalCircle (t (i.val + 1))) r) := by
    let l := t i.val
    let r := t (i.val + 1)
    let c : Y := p0 l
    let T : Set Y := U ∩ ball c sigma
    have hlr : l ≤ r := htmono (Nat.le_succ i.val)
    have hparam (s : unitInterval) : Icc.convexComb l r s ∈ Icc l r := by
      have hu : Icc.convexComb l r s ∈ uIcc l r :=
        (Path.range_subpathAux l r).subset (mem_range_self s)
      simpa only [uIcc_of_le hlr] using hu
    have hbottom (s : unitInterval) : P.subpath l r s ∈ T := by
      let u := Icc.convexComb l r s
      have ho := hosc i.val u (hparam s)
      change gamma0 (intervalCircle u) ∈ U ∩ ball c sigma
      refine ⟨(hgamma0 ⟨intervalCircle u, rfl⟩).1, ?_⟩
      change dist (p0 u) (p0 l) < sigma
      linarith
    have htop (s : unitInterval) : Q.subpath l r s ∈ T := by
      let u := Icc.convexComb l r s
      have ho := hosc i.val u (hparam s)
      have hn : dist (gamma1 (intervalCircle u)) (p0 u) < rho := by
        simpa only [p0, ContinuousMap.comp_apply, dist_comm] using hclose (intervalCircle u)
      change gamma1 (intervalCircle u) ∈ U ∩ ball c sigma
      refine ⟨hgamma1 ⟨intervalCircle u, rfl⟩, ?_⟩
      have htri := dist_triangle (gamma1 (intervalCircle u)) (p0 u) (p0 l)
      change dist (gamma1 (intervalCircle u)) (p0 l) < sigma
      linarith
    have hleft (s : unitInterval) : vertical (intervalCircle l) s ∈ T := by
      have hs := hvnear (intervalCircle l) s
      refine ⟨hs.1, ?_⟩
      have hn := mem_ball.mp hs.2
      change dist (vertical (intervalCircle l) s) (p0 l) < sigma / 4 at hn
      change dist (vertical (intervalCircle l) s) (p0 l) < sigma
      linarith
    have hright (s : unitInterval) : vertical (intervalCircle r) s ∈ T := by
      have hs := hvnear (intervalCircle r) s
      have ho := hosc i.val r ⟨hlr, le_rfl⟩
      refine ⟨hs.1, ?_⟩
      have hn := mem_ball.mp hs.2
      change dist (vertical (intervalCircle r) s) (p0 r) < sigma / 4 at hn
      have htri := dist_triangle (vertical (intervalCircle r) s) (p0 r) (p0 l)
      change dist (vertical (intervalCircle r) s) (p0 l) < sigma
      linarith
    let bottom := restrictPath T (P.subpath l r) hbottom
    let top := restrictPath T (Q.subpath l r) htop
    let left := restrictPath T (vertical (intervalCircle l)) hleft
    let right := restrictPath T (vertical (intervalCircle r)) hright
    obtain ⟨F, hF, hFb, hFt, hFl, hFr⟩ :=
      hsquare c _ _ _ _ bottom top left right
    exact ⟨F, hF, hFb, hFt, hFl, hFr⟩
  choose cells hcells hbottom htop hleft hright using hcell
  let A : Fin (N + 1) → Set (unitInterval × unitInterval) :=
    fun i => Prod.snd ⁻¹' Icc (t i.val) (t (i.val + 1))
  have hAc : ∀ i, IsClosed (A i) := fun i => isClosed_Icc.preimage continuous_snd
  have hAcover : ∀ z : unitInterval × unitInterval, ∃ i, z ∈ A i := by
    intro z
    exact partition_cover t htmono N z.2
      (by rw [ht0]; exact z.2.property.1)
      (by rw [htN]; exact z.2.property.2)
  let pieces : Fin (N + 1) → (unitInterval × unitInterval) → Y :=
    fun i z => cells i (z.1, stripCoordinate (t i.val) (t (i.val + 1)) z.2)
  have hpc : ∀ i, Continuous (pieces i) := fun i =>
    (cells i).continuous.comp (continuous_fst.prodMk
      ((continuous_stripCoordinate _ _).comp continuous_snd))
  have hpLeft (i : Fin (N + 1)) (r : unitInterval) :
      pieces i (r, t i.val) = vertical (intervalCircle (t i.val)) r := by
    change cells i (r, stripCoordinate _ _ _) = _
    rw [stripCoordinate_left]
    exact hleft i r
  have hpRight (i : Fin (N + 1)) (r : unitInterval) :
      pieces i (r, t (i.val + 1)) =
        vertical (intervalCircle (t (i.val + 1))) r := by
    by_cases hi : t i.val = t (i.val + 1)
    · rw [← hi]
      exact hpLeft i r
    · change cells i (r, stripCoordinate _ _ _) = _
      rw [stripCoordinate_right hi]
      exact hright i r
  have hpAgree : ∀ i j, EqOn (pieces i) (pieces j) (A i ∩ A j) := by
    intro i j z hz
    by_cases hij : i = j
    · subst j
      rfl
    have horder : ∀ i j : Fin (N + 1), i < j →
        ∀ z : unitInterval × unitInterval, z ∈ A i → z ∈ A j →
          pieces i z = pieces j z := by
      intro i j hij z hi hj
      have htij : t (i.val + 1) ≤ t j.val := htmono (by omega)
      have hs₀ : z.2 = t (i.val + 1) := le_antisymm hi.2 (htij.trans hj.1)
      have hs₁ : z.2 = t j.val := le_antisymm (hi.2.trans htij) hj.1
      calc
        pieces i z = vertical (intervalCircle z.2) z.1 := by
          obtain ⟨r, s⟩ := z
          dsimp at hs₀ ⊢
          rw [hs₀]
          exact hpRight i r
        _ = pieces j z := by
          obtain ⟨r, s⟩ := z
          dsimp at hs₁ ⊢
          rw [hs₁]
          exact (hpLeft j r).symm
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact horder i j hij z hz.1 hz.2
    · exact (horder j i hij z hz.2 hz.1).symm
  let F := BingFinitePatchGluing.glue A hAcover pieces hAc
    (fun i => (hpc i).continuousOn) hpAgree
  have hFpiece (i : Fin (N + 1)) (z : unitInterval × unitInterval) (hz : z ∈ A i) :
      F z = pieces i z :=
    BingFinitePatchGluing.glue_eq A hAcover pieces hAc
      (fun i => (hpc i).continuousOn) hpAgree i hz
  have hF0 (s : unitInterval) : F (0, s) = gamma0 (intervalCircle s) := by
    obtain ⟨i, hi⟩ := hAcover (0, s)
    rw [hFpiece i (0, s) hi]
    change cells i (0, stripCoordinate _ _ s) = _
    rw [hbottom]
    change gamma0 (intervalCircle (Icc.convexComb _ _ (stripCoordinate _ _ s))) = _
    rw [convexComb_stripCoordinate hi]
  have hF1 (s : unitInterval) : F (1, s) = gamma1 (intervalCircle s) := by
    obtain ⟨i, hi⟩ := hAcover (1, s)
    rw [hFpiece i (1, s) hi]
    change cells i (1, stripCoordinate _ _ s) = _
    rw [htop]
    change gamma1 (intervalCircle (Icc.convexComb _ _ (stripCoordinate _ _ s))) = _
    rw [convexComb_stripCoordinate hi]
  have hFp (r : unitInterval) : F (r, 0) = F (r, 1) := by
    have hz0 : (r, 0) ∈ A 0 := by
      change (0 : unitInterval) ∈ Icc (t 0) (t 1)
      rw [ht0]
      exact ⟨le_rfl, (t 1).property.1⟩
    have hz1 : (r, 1) ∈ A (Fin.last N) := by
      change (1 : unitInterval) ∈ Icc (t N) (t (N + 1))
      rw [htN]
      exact ⟨(t N).property.2, le_rfl⟩
    rw [hFpiece 0 (r, 0) hz0, hFpiece (Fin.last N) (r, 1) hz1]
    calc
      pieces 0 (r, 0) = vertical (intervalCircle 0) r := by
        rw [← ht0]
        exact hpLeft 0 r
      _ = vertical (intervalCircle 1) r := by
        rw [intervalCircle_zero, intervalCircle_one]
      _ = pieces (Fin.last N) (r, 1) := by
        rw [← htN]
        exact (hpRight (Fin.last N) r).symm
  have hFnear (z : unitInterval × unitInterval) :
      F z ∈ U ∧ dist (F z) (gamma0 (intervalCircle z.2)) < epsilon := by
    obtain ⟨i, hi⟩ := hAcover z
    rw [hFpiece i z hi]
    have hFi := hcells i
      ⟨(z.1, stripCoordinate (t i.val) (t (i.val + 1)) z.2), rfl⟩
    refine ⟨hFi.1, ?_⟩
    have hd := mem_ball.mp hFi.2
    have ho := hosc i.val z.2 hi
    have ht := dist_triangle (pieces i z) (p0 (t i.val)) (p0 z.2)
    rw [dist_comm (p0 (t i.val)) (p0 z.2)] at ht
    change dist (pieces i z) (p0 z.2) < epsilon
    change dist (pieces i z) (p0 (t i.val)) < epsilon / 2 at hd
    linarith
  refine ⟨periodicHomotopy gamma0 gamma1 F hF0 hF1 hFp, ?_⟩
  rintro ⟨r, z⟩
  obtain ⟨s, rfl⟩ := unitInterval_to_loopCircle_surjective z
  change periodicHomotopy gamma0 gamma1 F hF0 hF1 hFp (r, intervalCircle s) ∈ U ∧
    dist (periodicHomotopy gamma0 gamma1 F hF0 hF1 hFp (r, intervalCircle s))
      (gamma0 (intervalCircle s)) < epsilon
  rw [periodicHomotopy_apply]
  exact hFnear (r, s)

end RauzyN4.BingPointwiseLoopAnnulus
