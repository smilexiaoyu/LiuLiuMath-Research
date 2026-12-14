import LiuLiuMath.CRC.VTileCumulative

/-! # A tiling is determined by its vertices and their symbols -/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution.VTile
open Set Filter Topology Suspension
variable {A : Type} [TopologicalSpace A] [DiscreteTopology A]
  {S : RealSubstitution A} {v : Flow ℝ S.hull}

/-- Matching every vertex in one itinerary fixes both sides of the origin.
For the negative induction step the two preceding tiles have a common right end. -/
lemma itinerary_eq (hv : S.Physical v) (x y : Subshift S.σ)
    (h : ∀ n, S.At v (S.origin y) (cumulative S x n) (x.val n)) : x = y := by
  have same (n : ℤ) (e : cumulative S x n = cumulative S y n) : x.val n = y.val n := by
    have ha := h n
    rw [e] at ha
    exact (unique_of_le hv ha (at_cumulative hv y n) le_rfl
      (lt_add_of_pos_right _ (S.pos _))).2
  have lengths (n : ℤ) : cumulative S x n = cumulative S y n := by
    induction n using Int.induction_on with
    | zero => rw [cumulative_zero,cumulative_zero]
    | succ n ih => rw [cumulative_succ,cumulative_succ,same _ ih,ih]
    | pred n ih =>
      let i := -(n:ℤ)-1
      have ends : cumulative S x i + S.ℓ (x.val i) = cumulative S y i + S.ℓ (y.val i) := by
        rw [← cumulative_succ,← cumulative_succ,show i+1 = -(n:ℤ) by unfold i; omega,ih]
      have lt : max (cumulative S x i) (cumulative S y i) < cumulative S x i + S.ℓ (x.val i) :=
        max_lt (lt_add_of_pos_right _ (S.pos _))
          (ends.symm ▸ lt_add_of_pos_right (cumulative S y i) (S.pos (y.val i)))
      exact (unique hv (h i) (at_cumulative hv y i) ⟨le_max_left _ _,lt⟩
        ⟨le_max_right _ _,lt.trans_eq ends⟩).1
  exact Subtype.ext (funext fun n => same n (lengths n))

theorem ext (hv : S.Physical v) (p q : S.hull)
    (h : ∀ t a, S.At v p t a → S.At v q t a) : p = q := by
  obtain ⟨u,a,ha,_⟩ := center hv p
  obtain ⟨y,hy,_⟩ := h u a ha
  obtain ⟨x,hx,_⟩ := ha
  have e : x = y := by
    apply itinerary_eq hv
    intro n
    have hx' : S.At v p (cumulative S x n + u) (x.val n) :=
      ⟨translate x n,by rw [v.map_add,hx,move_cumulative hv],translate_symbol x n⟩
    have hq := moved (h _ _ hx') u
    rwa [hy,add_sub_cancel_right] at hq
  apply (v.toHomeomorph u).injective
  change v u p = v u q
  rw [hx,hy,e]

end LiuLiuMath.CRC.RealSubstitution.VTile
