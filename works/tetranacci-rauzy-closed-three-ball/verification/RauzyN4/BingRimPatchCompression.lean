import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import DifferentialGeometry.Topology.PiecewiseLinear.PLImage
import DifferentialGeometry.Topology.PiecewiseLinear.GeneralPosition
import DifferentialGeometry.Topology.PiecewiseLinear.Product

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingRimPatchCompression

abbrev Plane := ℝ × ℝ
abbrev Triangle := Fin 3 → ℝ

set_option maxHeartbeats 2500000

private def clip (r t : ℝ) : ℝ := max (-r) (min r t)

private def squeeze (slope r t : ℝ) : ℝ := slope * t + (1-slope) * clip r t

private def shifted (slope r c t : ℝ) : ℝ := c + squeeze slope r (t-c)

private theorem squeeze_fixed (slope : ℝ) {r t : ℝ} (ht : |t| ≤ r) : squeeze slope r t = t := by
  have h := abs_le.mp ht
  unfold squeeze clip
  rw [min_eq_right h.2,max_eq_right h.1]
  ring

private theorem squeeze_strict {slope r : ℝ} (hslope : 0 < slope) (h₁ : slope ≤ 1) :
    StrictMono (squeeze slope r) := by
  intro s t hst
  have hc : clip r s ≤ clip r t := max_le_max_left _ (min_le_min_left _ hst.le)
  exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hst hslope)
    (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr h₁))

private theorem squeeze_small {slope r M t : ℝ} (hslope : 0 ≤ slope) (h₁ : slope ≤ 1) (hr : 0 < r)
    (hslopeM : slope*M ≤ r/2) (ht : |t| ≤ M) : |squeeze slope r t| < 2*r := by
  have hc : |clip r t| ≤ r := by
    apply abs_le.mpr
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  have hs : 0 ≤ 1-slope := sub_nonneg.mpr h₁
  calc
    |squeeze slope r t| ≤ |slope*t| + |(1-slope)*clip r t| := abs_add_le _ _
    _ = slope*|t| + (1-slope)*|clip r t| := by rw [abs_mul,abs_mul,abs_of_nonneg hslope,abs_of_nonneg hs]
    _ ≤ slope*M + (1-slope)*r := add_le_add (mul_le_mul_of_nonneg_left ht hslope)
      (mul_le_mul_of_nonneg_left hc hs)
    _ < 2*r := by nlinarith [mul_nonneg hslope hr.le]

private theorem shifted_pl (slope r c : ℝ) : IsPiecewiseAffineOn (shifted slope r c) univ := by
  have cn (a : ℝ) : IsPiecewiseAffineOn (fun _ : ℝ => a) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.const ℝ ℝ a) isOpen_univ
  have hi : IsPiecewiseAffineOn (id : ℝ → ℝ) univ := isPiecewiseAffineOn_id isOpen_univ
  have hclip : IsPiecewiseAffineOn (clip r) univ := (cn (-r)).max ((cn r).min hi)
  have mul (a : ℝ) {g : ℝ → ℝ} (hg : IsPiecewiseAffineOn g univ) :
      IsPiecewiseAffineOn (fun t => a*g t) univ := hg.affine_comp (LinearMap.lsmul ℝ ℝ a).toAffineMap
  have hs : IsPiecewiseAffineOn (squeeze slope r) univ := (mul slope hi).add (mul (1-slope) hclip)
  have sub : IsPiecewiseAffineOn (fun t : ℝ => t-c) univ :=
    isPiecewiseAffineOn_of_affine (AffineMap.id ℝ ℝ - AffineMap.const ℝ ℝ c) isOpen_univ
  have h := hs.comp sub
  rw [preimage_univ,inter_univ] at h
  exact (cn c).add h

/-- A positive outer slope preserves injectivity. The plateau term fixes
the inner box exactly and compresses the entire compact disk into the
larger box. -/
theorem exists_box_compression {D : Set Plane} (hD : IsPLBall 2 D) (z : Plane)
    {r : ℝ} (hr : 0 < r) (hz : z ∈ D) :
    ∃ (e : Plane → Plane) (P : Set Plane), IsPLHomeomorphOn e D P ∧
      P ⊆ ball z (2*r) ∧ EqOn e id (D ∩ ball z r) := by
  let M := diam D + 1
  have hM : 0 < M := by dsimp [M]; linarith [diam_nonneg (s := D)]
  let slope := min (1/2 : ℝ) (r/(2*M))
  have hslope : 0 < slope := lt_min (by norm_num) (div_pos hr (by positivity))
  have h₁ : slope ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hslopeM : slope*M ≤ r/2 := by
    calc
      slope*M ≤ (r/(2*M))*M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM.le
      _ = r/2 := by field_simp [hM.ne']
  let e : Plane → Plane := Prod.map (shifted slope r z.1) (shifted slope r z.2)
  have coord (c : ℝ) : StrictMono (shifted slope r c) := by
    intro s t ht
    have h := squeeze_strict (r := r) hslope h₁ (sub_lt_sub_right ht c)
    change c + squeeze slope r (s-c) < c + squeeze slope r (t-c)
    linarith
  have inj : Function.Injective e := by
    intro x y h
    exact Prod.ext ((coord z.1).injective (congrArg Prod.fst h))
      ((coord z.2).injective (congrArg Prod.snd h))
  have he : IsPiecewiseAffineOn e univ := by
    simpa only [e,univ_prod_univ] using ((shifted_pl slope r z.1).prodMap (shifted_pl slope r z.2))
  have hp : IsPLHomeomorphOn e D (e '' D) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hD.isPolyhedron
      (he.mono_of_isPolyhedron hD.isPolyhedron (subset_univ _)) inj.injOn.bijOn_image
  have change_coord (c t : ℝ) : shifted slope r c t - c = squeeze slope r (t-c) := by
    unfold shifted
    ring
  refine ⟨e,e '' D,hp,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    have hdist : dist x z ≤ diam D := dist_le_diam_of_mem hD.isPolyhedron.isCompact.isBounded hx hz
    rw [Prod.dist_eq] at hdist
    have left : |x.1-z.1| ≤ M := by
      have h := (le_max_left (dist x.1 z.1) (dist x.2 z.2)).trans hdist
      rw [Real.dist_eq] at h
      dsimp [M]
      linarith
    have right : |x.2-z.2| ≤ M := by
      have h := (le_max_right (dist x.1 z.1) (dist x.2 z.2)).trans hdist
      rw [Real.dist_eq] at h
      dsimp [M]
      linarith
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    constructor
    · change dist (shifted slope r z.1 x.1) z.1 < 2*r
      rw [Real.dist_eq,change_coord]
      exact squeeze_small hslope.le h₁ hr hslopeM left
    · change dist (shifted slope r z.2 x.2) z.2 < 2*r
      rw [Real.dist_eq,change_coord]
      exact squeeze_small hslope.le h₁ hr hslopeM right
  · intro x hx
    have hb := hx.2
    simp only [mem_ball,Prod.dist_eq,Real.dist_eq,max_lt_iff] at hb
    apply Prod.ext
    · change shifted slope r z.1 x.1 = x.1
      rw [shifted,squeeze_fixed slope hb.1.le]
      ring
    · change shifted slope r z.2 x.2 = x.2
      rw [shifted,squeeze_fixed slope hb.2.le]
      ring

/-- Conjugating by a compression that fixes the entire source arc and
its entire true image preserves every prescribed point and the perimeter. -/
theorem conjugate_on_patch {D P X U : Set Plane} {φ e : Plane → Plane} {q : Triangle → Plane}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D)
    (hφ : IsPLHomeomorphOn φ D D) (he : IsPLHomeomorphOn e D P)
    (hP : P ⊆ U) (hX : X ⊆ D)
    (hfix : EqOn φ id (q '' stdSimplexBoundary 2))
    (old : EqOn e id X) (dest : EqOn e id (φ '' X)) :
    ∃ f : Plane → Plane, IsPLBall 2 P ∧ IsCompact P ∧ P ⊆ U ∧ X ⊆ P ∧
      φ '' X ⊆ P ∧ IsPLHomeomorphOn f P P ∧ EqOn f φ X ∧
      EqOn f id ((e ∘ q) '' stdSimplexBoundary 2) := by
  let f := (e ∘ φ) ∘ Function.invFunOn e D
  have fp : IsPLHomeomorphOn f P P := he.symm.trans (hφ.trans he)
  have value {x : Plane} (hx : x ∈ D) : f (e x) = e (φ x) :=
    congrArg (e ∘ φ) (he.bijOn.invOn_invFunOn.1 hx)
  have hball : IsPLBall 2 P := ⟨e ∘ q,hq.trans he⟩
  have htarget : φ '' X ⊆ D := (image_mono hX).trans hφ.image_eq.subset
  refine ⟨f,hball,hball.isPolyhedron.isCompact,hP,?_,?_,fp,?_,?_⟩
  · intro x hx
    have hx' : e x = x := old hx
    exact hx' ▸ he.bijOn.mapsTo (hX hx)
  · intro x hx
    have hx' : e x = x := dest hx
    exact hx' ▸ he.bijOn.mapsTo (htarget hx)
  · intro x hx
    calc
      f x = f (e x) := congrArg f (old hx).symm
      _ = e (φ x) := value (hX hx)
      _ = φ x := dest (mem_image_of_mem φ hx)
  · rintro _ ⟨y,hy,rfl⟩
    exact (value (hq.bijOn.mapsTo hy.1)).trans
      (congrArg e (hfix (mem_image_of_mem q hy)))

/-- Compress and conjugate on the actual whole arc, with the compact
support disk lying in the prescribed interior box. -/
theorem localize_rim_arc {D X : Set Plane} {φ : Plane → Plane} {q : Triangle → Plane}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D)
    (hφ : IsPLHomeomorphOn φ D D) (hfix : EqOn φ id (q '' stdSimplexBoundary 2))
    (z : Plane) {r : ℝ} (hr : 0 < r) (hbox : ball z (2*r) ⊆ interior D)
    (hX : X ⊆ D) (hsmall : X ⊆ ball z r) (hsmall' : φ '' X ⊆ ball z r) :
    ∃ (P : Set Plane) (f : Plane → Plane) (a : Triangle → Plane),
      IsPLHomeomorphOn a (stdSimplex ℝ (Fin 3)) P ∧ IsCompact P ∧
      P ⊆ ball z (2*r) ∧ P ⊆ interior D ∧ X ⊆ P ∧ φ '' X ⊆ P ∧
      IsPLHomeomorphOn f P P ∧ EqOn f φ X ∧ EqOn f id (a '' stdSimplexBoundary 2) := by
  have hz : z ∈ D := interior_subset (hbox (mem_ball_self (by positivity)))
  obtain ⟨e,P,he,hP,hef⟩ := exists_box_compression (show IsPLBall 2 D from ⟨q,hq⟩) z hr hz
  have htarget : φ '' X ⊆ D := (image_mono hX).trans hφ.image_eq.subset
  obtain ⟨f,_,hc,_,hx,hy,hpl,heq,hbound⟩ := conjugate_on_patch hq hφ he hP hX hfix
    (hef.mono (subset_inter hX hsmall)) (hef.mono (subset_inter htarget hsmall'))
  exact ⟨P,f,e ∘ q,hq.trans he,hc,hP,hP.trans hbox,hx,hy,hpl,heq,hbound⟩

end RauzyN4.BingRimPatchCompression
