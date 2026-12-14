import LiuLiuMath.CRC.TwoTiles

/-! # A uniform bound on all phase fibres -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.RealSubstitution.Charts
open Set Filter Topology
variable {A Y G : Type} [Finite A] [Nonempty A] [MetricSpace Y]
  {S : RealSubstitution A} (T : S.Charts Y)

lemma start_bins (prim : Primitive S.σ) (pis : S.Conjugates) (lang : T.LegalPairs) :
    ∃ (s : Finset ℝ) (f : Y → ℝ → ↥s), ∀ x y u v a b,
      T.JointVertex x y → T.occ x u a → T.occ y v b →
      u ≤ 0 → 0 < u+S.ℓ a → v ≤ 0 → 0 < v+S.ℓ b →
      f x u = f y v → u = v := by
  classical
  obtain ⟨δ,hd,H⟩ := T.uniform_difference prim pis lang
  obtain ⟨L,hL⟩ := Finite.bddAbove_range S.ℓ
  have lp := (S.pos (Classical.arbitrary A)).trans_le (hL (mem_range_self _))
  let B (x : ℝ) := Metric.ball x (δ/2)
  have hv : Icc (-L) 0 ⊆ ⋃ x, B x := fun x _ =>
    mem_iUnion.mpr ⟨x,Metric.mem_ball_self (half_pos hd)⟩
  obtain ⟨s,hs⟩ := isCompact_Icc.elim_finite_subcover B (fun _ => Metric.isOpen_ball) hv
  have sb (x : ℝ) : ∃ i : ↥s, x ∈ Icc (-L) 0 → x ∈ B i.val := by
    by_cases hx : x ∈ Icc (-L) 0
    · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp (hs hx)
      exact ⟨⟨i,hi⟩,fun _ => h⟩
    obtain ⟨i,hi,_⟩ := mem_iUnion₂.mp (hs (show (0:ℝ) ∈ Icc (-L) 0 from
      ⟨by linarith,le_rfl⟩))
    exact ⟨⟨i,hi⟩,fun he => (hx he).elim⟩
  choose f hf using sb
  refine ⟨s,fun _ => f,?_⟩
  intro x y u v a b j hx hy hu hu' hw hw' ef
  have eu := hf u ⟨by linarith [show S.ℓ a ≤ L from hL (mem_range_self _)],hu⟩
  have ev := hf v ⟨by linarith [show S.ℓ b ≤ L from hL (mem_range_self _)],hw⟩
  change f u = f v at ef
  rw [ef] at eu
  have small : |(u-v)-0| < δ := by
    rw [sub_zero,← Real.dist_eq]
    exact (dist_triangle_right u v (f v).val).trans_lt (by
      change dist u (f v).val < δ/2 at eu
      change dist v (f v).val < δ/2 at ev
      linarith)
  obtain ⟨x',y',w,i,k,h₁,h₂,h₃,h₄⟩ := j _ _ _ _ hx hy
  have z : (0:ℝ) ∈ T.distanceSet := ⟨x,u,a,u,a,hx,hx,by ring⟩
  have h : u-v ∈ T.differences := ⟨_,⟨x',u,a,w,i,h₁,h₃,rfl⟩,
    _,⟨y',v,b,w,k,h₂,h₄,rfl⟩,by ring⟩
  exact sub_eq_zero.mp (H _ h 0 ⟨0,z,0,z,by ring⟩ small)

theorem fibre_bound (hρ : 1 < S.ρ) (prim : Primitive S.σ)
    (pis : S.Conjugates) (lang : T.LegalPairs) (M : T.PatchMetric) {g : Y → G}
    (vert : ∀ x y, g x = g y → T.JointVertex x y)
    (onto : ∀ n t, Function.Surjective (fun x => T.move t (T.inflate n x)))
    (back : ∀ n t x y, g (T.move t (T.inflate n x)) = g (T.move t (T.inflate n y)) →
      g x = g y) :
    ∃ N : ℕ, ∀ z, ENat.card {x // g x = z} ≤ (N:ℕ∞) := by
  obtain ⟨s,f,hf⟩ := T.start_bins prim pis lang
  let I := ↥s × A × A
  let K := Nat.card I
  refine ⟨K,fun z => ?_⟩
  by_contra! h
  obtain ⟨e⟩ := emb_of_encard (U := {x // g x = z}) (c := K+1) (by
    rw [Nat.cast_add,Nat.cast_one]
    exact Order.add_one_le_of_lt h)
  let p i := (e i).val
  have inj : Function.Injective p := Subtype.val_injective.comp e.injective
  have sep : ∀ᶠ n : ℕ in atTop, ∀ i j, i ≠ j → 1/((n:ℝ)+1) ≤ dist (p i) (p j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i = j
    · exact Eventually.of_forall (fun _ h' => (h' he).elim)
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (eventually_lt_nhds (dist_pos.mpr (inj.ne he)))] with n hn _
    exact hn.le
  obtain ⟨k,hk⟩ := sep.exists
  obtain ⟨n,t,hnt⟩ := T.two_tiles hρ M (1/((k:ℝ)+1)) (by positivity)
  choose x hx using fun i => onto n t (p i)
  change ∀ i, T.move t (T.inflate n (x i)) = p i at hx
  choose u a ha hl hr using fun i => T.center (x i)
  choose b hb using fun i => T.next (ha i)
  let code (i : Fin (K+1)) : I := (f (x i) (u i),a i,b i)
  have ci : Function.Injective code := by
    intro i j eq
    have hg : g (x i) = g (x j) := back n t _ _ (by
      rw [hx i,hx j]
      exact (e i).property.trans (e j).property.symm)
    have ep := hf _ _ _ _ _ _ (vert _ _ hg) (ha i) (ha j) (hl i) (hr i) (hl j) (hr j)
      (congrArg Prod.fst eq)
    have ea : a i = a j := congrArg (fun k : I => k.2.1) eq
    have eb : b i = b j := congrArg (fun k : I => k.2.2) eq
    have close := hnt (x i) (x j) (u i) (a i) (b i) (hl i) (hr i) (ha i) (by rw [ep,ea];exact ha j) (hb i)
      (by rw [ep,ea,eb];exact hb j)
    rw [hx i,hx j] at close
    exact of_not_not fun ne => (hk i j ne).not_gt close
  have le := Nat.card_le_card_of_injective code ci
  rw [Nat.card_fin] at le
  exact Nat.not_succ_le_self K le

end LiuLiuMath.CRC.RealSubstitution.Charts
