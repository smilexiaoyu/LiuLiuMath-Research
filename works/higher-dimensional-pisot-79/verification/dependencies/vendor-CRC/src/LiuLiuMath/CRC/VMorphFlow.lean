import LiuLiuMath.CRC.PhysicalAPI

/-! # Extending a map on tile origins to a physical flow morphism -/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VMorph
open Suspension

variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]
  {S : RealSubstitution A} {u : Flow ℝ S.hull}

lemma flow_letter (hu : S.Physical u) (x : Subshift S.σ) :
    u (S.ℓ (x.val 0)) (S.origin x) = S.origin ((symbolic S.σ).shift x) := by
  have h := hu x 1
  rw [show (1 : unitInterval).val = 1 from rfl, one_mul, seam] at h
  exact h

/-- Travel along a whole word read from the current symbolic origin. -/
lemma flow_word (hu : S.Physical u) {x : Subshift S.σ} {w : List A}
    (hw : (symbolic S.σ).Reads x w) :
    u (total S.ℓ w) (S.origin x) = S.origin ((symbolic S.σ).shift^[w.length] x) := by
  induction w generalizing x with
  | nil => exact u.map_zero_apply _
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := hw
    change x.val 0 = a at ha
    rw [List.length_cons, Function.iterate_succ_apply, total, add_comm, u.map_add,
      ← ha, flow_letter hu, ih hw]

lemma reads_at (hu : S.Physical u) {p : S.hull} {t : ℝ}
    {x : Subshift S.σ} {w : List A} (hp : u t p = S.origin x)
    (hw : (symbolic S.σ).Reads x w) : S.Reads (S.At u) p t w := by
  intro l r a he
  rw [he] at hw
  obtain ⟨hl,ha,_⟩ := ((symbolic S.σ).reads_append x l (a :: r)).mp hw
  refine ⟨(symbolic S.σ).shift^[l.length] x, ?_, ha⟩
  rw [add_comm t, u.map_add, hp, flow_word hu hl]

lemma continuous_origin (S : RealSubstitution A) : Continuous S.origin :=
  (continuous_arc (symbolic S.σ).shift S.physicalRoof).comp
    (continuous_id.prodMk continuous_const)

variable {B Y : Type} [TopologicalSpace B] [DiscreteTopology B] [TopologicalSpace Y]
  {R : RealSubstitution B} {v : Flow ℝ R.hull} {U : Flow ℝ Y}
  {k : ℝ} {g : Subshift R.σ → Y}

/-- Compatibility at the right endpoint is exactly the suspension gluing condition. -/
lemma descend_tile (hv : R.Physical v) (hg : Continuous g)
    (step : ∀ x, U (k * R.ℓ (x.val 0)) (g x) = g ((symbolic R.σ).shift x)) :
    ∃ p : C(R.hull, Y), ∀ (x : Subshift R.σ) (t : ℝ), 0 ≤ t → t ≤ R.ℓ (x.val 0) →
      p (v t (R.origin x)) = U (k*t) (g x) := by
  let F (z : Subshift R.σ × unitInterval) := U (k * (z.2.val * R.ℓ (z.1.val 0))) (g z.1)
  have hc : Continuous F :=
    U.continuous (continuous_const.mul ((continuous_subtype_val.comp continuous_snd).mul
      (R.physicalRoof.cont.comp continuous_fst))) (hg.comp continuous_fst)
  have hs (x : Subshift R.σ) : F (x, 1) = F ((symbolic R.σ).shift x, 0) := by
    change U (k * (1 * R.ℓ (x.val 0))) (g x) =
      U (k * (0 * R.ℓ (((symbolic R.σ).shift x).val 0))) (g ((symbolic R.σ).shift x))
    rw [one_mul, zero_mul, mul_zero, U.map_zero_apply, step]
  refine ⟨descend (symbolic R.σ).shift R.physicalRoof F hc hs, ?_⟩
  intro x t ht ht'
  have hpos := R.pos (x.val 0)
  let s : unitInterval := ⟨t / R.ℓ (x.val 0), div_nonneg ht hpos.le, (div_le_one hpos).mpr ht'⟩
  have he : s.val * R.ℓ (x.val 0) = t := div_mul_cancel₀ t hpos.ne'
  have h := hv x s
  rw [he] at h
  rw [h, descend_arc]
  dsimp only [F]
  rw [he]

variable [Finite B] [Nonempty B]

/-- A uniform positive lower bound on tile lengths lets us cross any
finite positive time by a finite number of applications of the seam. -/
lemma extend_nonneg (hv : R.Physical v)
    (step : ∀ x, U (k * R.ℓ (x.val 0)) (g x) = g ((symbolic R.σ).shift x))
    {p : R.hull → Y}
    (tile : ∀ (x : Subshift R.σ) (t : ℝ), 0 ≤ t → t ≤ R.ℓ (x.val 0) →
      p (v t (R.origin x)) = U (k*t) (g x)) :
    ∀ (x : Subshift R.σ) (t : ℝ), 0 ≤ t → p (v t (R.origin x)) = U (k*t) (g x) := by
  obtain ⟨b,hb⟩ := Finite.exists_min R.ℓ
  have aux (n : ℕ) (x : Subshift R.σ) (t : ℝ) (ht : 0 ≤ t) (hbnd : t ≤ n * R.ℓ b) :
      p (v t (R.origin x)) = U (k*t) (g x) := by
    induction n generalizing x t with
    | zero =>
      rw [Nat.cast_zero, zero_mul] at hbnd
      exact tile x t ht (hbnd.trans (R.pos _).le)
    | succ n ih =>
      by_cases h : t ≤ R.ℓ (x.val 0)
      · exact tile x t ht h
      have h₀ := sub_nonneg.mpr (le_of_not_ge h)
      have h₁ : t - R.ℓ (x.val 0) ≤ n * R.ℓ b := by
        rw [Nat.cast_succ, add_mul, one_mul] at hbnd
        linarith [hb (x.val 0)]
      calc
        _ = p (v (t - R.ℓ (x.val 0)) (v (R.ℓ (x.val 0)) (R.origin x))) := by
          rw [← v.map_add, sub_add_cancel]
        _ = U (k * (t - R.ℓ (x.val 0))) (g ((symbolic R.σ).shift x)) := by
          rw [flow_letter hv, ih _ _ h₀ h₁]
        _ = _ := by rw [← step, ← U.map_add, ← mul_add, sub_add_cancel]
  intro x t ht
  obtain ⟨n,hn⟩ := exists_nat_gt (t / R.ℓ b)
  exact aux n x t ht ((div_lt_iff₀ (R.pos b)).mp hn).le

/-- Extend a continuous assignment of tile origins to the entire suspension,
with the prescribed scaling of the flow parameter. -/
theorem lift_physical (hv : R.Physical v) (hg : Continuous g)
    (step : ∀ x, U (k * R.ℓ (x.val 0)) (g x) = g ((symbolic R.σ).shift x)) :
    ∃ p : R.hull → Y, Continuous p ∧
      (∀ t x, p (v t x) = U (k*t) (p x)) ∧ ∀ x, p (R.origin x) = g x := by
  obtain ⟨p,tile⟩ := descend_tile hv hg step
  have forward := extend_nonneg hv step (p := p) tile
  have pos (t : ℝ) (ht : 0 ≤ t) (x : R.hull) : p (v t x) = U (k*t) (p x) := by
    obtain ⟨z,s,rfl⟩ := arc_surjective (symbolic R.σ).shift R.physicalRoof x
    have hs := mul_nonneg s.property.1 (R.pos (z.val 0)).le
    rw [← hv z s, ← v.map_add, forward _ _ (add_nonneg ht hs), forward _ _ hs, mul_add,
      U.map_add]
  refine ⟨p, p.continuous, ?_, ?_⟩
  · intro t x
    rcases le_total 0 t with ht | ht
    · exact pos t ht x
    · have h := pos (-t) (neg_nonneg.mpr ht) (v t x)
      rw [← v.map_add, neg_add_cancel, v.map_zero_apply] at h
      rw [h, ← U.map_add, ← mul_add, add_neg_cancel, mul_zero, U.map_zero_apply]
  · intro x
    simpa only [v.map_zero_apply, mul_zero, U.map_zero_apply] using forward x 0 le_rfl

end LiuLiuMath.CRC.RealSubstitution.VMorph
