import LiuLiuMath.CRC.PhysicalCharts
import LiuLiuMath.CRC.EndpointGap

/-! # Discreteness of differences of return displacements -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology List
variable {A Y : Type*} [TopologicalSpace Y] {S : RealSubstitution A} (T : S.Charts Y)

/-- Every pair of vertices occurs inside some substituted letter. -/
def LegalPairs : Prop :=
  ∀ x u a v b, T.occ x u a → T.occ x v b →
    ∃ i n l r, l <+: blockWord S.σ n i ∧ r <+: blockWord S.σ n i ∧
      u - v = total S.ℓ l - total S.ℓ r

def distanceSet : Set ℝ :=
  {d | ∃ x u a v b, T.occ x u a ∧ T.occ x v b ∧ d = u-v}

def differences : Set ℝ := {r | ∃ d ∈ T.distanceSet, ∃ e ∈ T.distanceSet, r = d-e}

variable [Finite A] [Nonempty A]
theorem uniform_difference (prim : Primitive S.σ) (pis : S.Conjugates)
    (lang : T.LegalPairs) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ T.differences, ∀ y ∈ T.differences, |x-y| < ε → x = y := by
  let M := S.lengthAction (Classical.arbitrary A)
  let J := M.pisotInternal prim pis
  let := Fintype.ofFinite A
  let e := Fintype.equivFin A
  let K : Fin (Fintype.card A) → S.lattice × A := fun i => (0,e.symm i)
  let P : Patch S.lattice A (Fintype.card A) := fun i => (0,[e.symm i])
  have eq (n : ℕ) (i : Fin (Fintype.card A)) :
      M.level n P i = S.geometry.descendants (K i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : M.level (n+1) P = M.expand (M.level n P) := Function.iterate_succ_apply' _ _ _
      rw [h,Tiles.expand,ih,Geometry.descendants]
      rfl
  obtain ⟨R,hR⟩ := J.uniform P
  have bound (a : A) (n : ℕ) (l : List A) (hl : l <+: blockWord S.σ n a) :
      J.size (total S.liftLength l) ≤ R := by
    have h := hR n (e a) l
    have z : (S.geometry.descendants (K (e a)) n).1 = 0 := by
      apply Subtype.ext
      rw [descendant_pos]
      change S.ρ ^ n * (0:ℝ) = 0
      rw [mul_zero]
    rw [eq,z,zero_add,descendant_word] at h
    apply h
    change l <+: blockWord S.σ n (e.symm (e a))
    rwa [e.symm_apply_apply]
  have dis (d : ℝ) (hd : d ∈ T.distanceSet) :
      ∃ v : S.lattice, v.val = d ∧ J.size v ≤ R+R := by
    obtain ⟨x,u,a,v,b,hu,hv,rfl⟩ := hd
    obtain ⟨i,n,l,r,hl,hr,h⟩ := lang _ _ _ _ _ hu hv
    refine ⟨total S.liftLength l - total S.liftLength r,?_,
      (J.sub _ _).trans (add_le_add (bound i n _ hl) (bound i n _ hr))⟩
    rw [h,← S.lift_total,← S.lift_total]
    rfl
  let B := (R+R)+(R+R)
  have diff (x : ℝ) (hx : x ∈ T.differences) :
      ∃ v : S.lattice, v.val = x ∧ J.size v ≤ B := by
    obtain ⟨d,hd,f,hf,rfl⟩ := hx
    obtain ⟨p,rfl,hp⟩ := dis d hd
    obtain ⟨q,rfl,hq⟩ := dis f hf
    exact ⟨p-q,rfl,(J.sub _ _).trans (add_le_add hp hq)⟩
  let F := {v : S.lattice | |M.D.len v| < 1 ∧ J.size v ≤ B+B}
  have hf : (M.D.len '' F \ {0}).Finite := ((J.finite (B+B)).image M.D.len).sdiff
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (hf.isClosed.isOpen_compl.mem_nhds (show (0:ℝ) ∈ (M.D.len '' F \ {0})ᶜ by simp))
  refine ⟨min 1 δ,lt_min one_pos hd,?_⟩
  intro x hx y hy he
  obtain ⟨p,rfl,hp⟩ := diff x hx
  obtain ⟨q,rfl,hq⟩ := diff y hy
  have ho := hδ (show p.val-q.val ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    exact (lt_min_iff.mp he).2)
  by_contra hne
  exact ho ⟨⟨p-q,⟨(lt_min_iff.mp he).1,(J.sub _ _).trans (add_le_add hp hq)⟩,rfl⟩,sub_ne_zero.mpr hne⟩

theorem attained (prim : Primitive S.σ) (pis : S.Conjugates)
    (lang : T.LegalPairs) (r : ℝ) (V : Set ℝ) (sub : V ⊆ T.differences)
    (approx : ∀ δ : ℝ, 0 < δ → ∃ y ∈ V, |y-r| < δ) : r ∈ V := by
  obtain ⟨ε,he,h⟩ := T.uniform_difference prim pis lang
  obtain ⟨x,hx,hl⟩ := approx (ε/2) (half_pos he)
  by_cases e : x = r
  · exact e ▸ hx
  have hp := abs_pos.mpr (sub_ne_zero.mpr e)
  obtain ⟨y,hy,hs⟩ := approx (min (ε/2) |x-r|) (lt_min (half_pos he) hp)
  have eq : x = y := h x (sub hx) y (sub hy) (by
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hl
    obtain ⟨h₃,h₄⟩ := abs_lt.mp (lt_min_iff.mp hs).1
    rw [abs_lt]
    constructor <;> linarith)
  exact ((lt_min_iff.mp hs).2.ne (by rw [eq])).elim

end LiuLiuMath.CRC.RealSubstitution.Charts
