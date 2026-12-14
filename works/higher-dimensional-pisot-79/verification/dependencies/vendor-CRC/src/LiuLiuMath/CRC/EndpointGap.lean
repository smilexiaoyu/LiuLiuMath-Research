import LiuLiuMath.CRC.PisotWindowNative
import LiuLiuMath.CRC.IntervalRank

/-! # A uniform physical gap between descendants of a fixed finite set of placements -/
noncomputable section
set_option autoImplicit false

namespace LiuLiuMath.CRC.RealSubstitution
open Filter Set Topology Polynomial List
variable {A : Type*} (S : RealSubstitution A)

/-- For the prefix estimate only the length action of the tile system is used.
The zero chain observation makes this independent of any fibre count. -/
def lengthAction (a : A) : Tiles S.lattice ℝ A where
  D := ⟨S.lattice.subtype,S.lattice.subtype_injective,id,fun _ _ => rfl,S.liftLength a,S.pos a,0⟩
  B := S.dilation
  ρ := S.ρ
  positive := S.positive
  scale _ := rfl
  down t := t / S.ρ
  cov v t := by
    change (S.ρ * v.val + t) / S.ρ = v.val + t / S.ρ
    rw [add_div,mul_div_cancel_left₀ _ S.positive.ne']
  reduce t := mul_div_cancel₀ t S.positive.ne'
  ℓ := S.liftLength
  gen := S.generated
  pos := S.pos
  σ := S.σ
  lengths := S.geometry.lengths
  label _ _ := 0
  support _ _ _ := rfl
  refineTile i := by
    suffices ∀ w : List A, (word S.liftLength
        (tile S.liftLength (fun _ (_ : ℝ) => 0)) w).2 = 0 from (this (S.σ i)).symm
    intro w
    induction w with
    | nil => rfl
    | cons b w ih =>
      rw [word]
      change (0 : ℝ → ℤ) + X (S.liftLength b) • (word S.liftLength
        (tile S.liftLength (fun _ (_ : ℝ) => 0)) w).2 = 0
      rw [ih,smul_zero,add_zero]

def Conjugates : Prop :=
  ∀ z : ℂ, aeval z (minpoly ℤ S.ρ) = 0 → z ≠ (S.ρ : ℂ) → ‖z‖ < 1

variable {m : ℕ} [Finite A]

theorem endpointGap (prim : Primitive S.σ) (pis : S.Conjugates)
    (K : Fin m → S.lattice × A) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (i j : Fin m) (n : ℕ) (t : ℝ) (k l : S.lattice × A),
      S.geometry.Crossing (K i) n t k → S.geometry.Crossing (K j) n t l →
      |k.1.val - l.1.val| < ε → k.1 = l.1 := by
  by_cases hm : m = 0
  · subst m
    exact ⟨1,one_pos,fun i => Fin.elim0 i⟩
  let T := S.lengthAction (K ⟨0,by omega⟩).2
  let J := T.pisotInternal prim pis
  let P : Patch S.lattice A m := fun i => ((K i).1,[(K i).2])
  have eq (n : ℕ) (i : Fin m) : T.level n P i = S.geometry.descendants (K i) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have e : T.level (n+1) P = T.expand (T.level n P) := Function.iterate_succ_apply' _ _ _
      rw [e,Tiles.expand,ih,Geometry.descendants]
      rfl
  obtain ⟨R,hR⟩ := J.uniform P
  have hb (i : Fin m) (n : ℕ) (t : ℝ) (k : S.lattice × A)
      (hc : S.geometry.Crossing (K i) n t k) : J.size k.1 ≤ R := by
    obtain ⟨u,v,hu,hx,_⟩ := hc
    have h := hR n i u
    rw [eq] at h
    rw [← hx]
    exact h ⟨k.2 :: v,hu.symm⟩
  let F := {v : S.lattice | |T.D.len v| < 1 ∧ J.size v ≤ R + R}
  have hf : (T.D.len '' F \ {0}).Finite := ((J.finite (R+R)).image T.D.len).sdiff
  obtain ⟨δ,hd,hδ⟩ := Metric.mem_nhds_iff.mp
    (hf.isClosed.isOpen_compl.mem_nhds (show (0:ℝ) ∈ (T.D.len '' F \ {0})ᶜ by simp))
  refine ⟨min 1 δ,lt_min one_pos hd,?_⟩
  intro i j n t k l hk hl hdif
  have e : T.D.len (k.1 - l.1) = k.1.val - l.1.val := map_sub _ _ _
  have hF : k.1 - l.1 ∈ F := ⟨by rw [e];exact (lt_min_iff.mp hdif).1,
    (J.sub _ _).trans (add_le_add (hb _ _ _ _ hk) (hb _ _ _ _ hl))⟩
  have ho := hδ (show T.D.len (k.1 - l.1) ∈ Metric.ball (0:ℝ) δ by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,e]
    exact (lt_min_iff.mp hdif).2)
  by_contra hne
  apply ho
  refine ⟨⟨_,hF,rfl⟩,?_⟩
  change T.D.len (k.1-l.1) ≠ 0
  rw [map_sub,sub_ne_zero]
  exact T.D.faithful.ne hne

end LiuLiuMath.CRC.RealSubstitution
