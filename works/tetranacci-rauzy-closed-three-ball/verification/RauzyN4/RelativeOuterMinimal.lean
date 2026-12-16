import RauzyN4.RelativeTwoSidedTermination

/-! Minimum-cost rooted enlargements in the same closed end. The
minimization is over actual finite PL manifolds; failure of the outer
boundary condition produces a strictly cheaper admissible manifold by
the existing supported exterior-disk construction. -/
noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.RelativeOuterMinimal
open MixedCoreGoal RelativeInnerCoreGoal RelativeClosedSideGoal
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {V U S : Set E}

structure RootedExpansion (S : Set E) (seed A : MultiCoreIn U) : Prop where
  subset : seed.carrier ⊆ A.carrier
  connected : IsConnected A.carrier
  root_protected : Protected S A
  germ : ∃ W : Set E, IsOpen W ∧ S ⊆ W ∧ A.carrier ∩ W = seed.carrier ∩ W

theorem RootedExpansion.refl (A : MultiCoreIn U)
    (hc : IsConnected A.carrier) (hp : Protected S A) : RootedExpansion S A A :=
  ⟨Subset.rfl, hc, hp, univ, isOpen_univ, subset_univ _, rfl⟩

theorem RootedExpansion.trans {A B C : MultiCoreIn U}
    (hAB : RootedExpansion S A B) (hBC : RootedExpansion S B C) :
    RootedExpansion S A C := by
  obtain ⟨W, hW, hSW, hw⟩ := hAB.germ
  obtain ⟨Z, hZ, hSZ, hz⟩ := hBC.germ
  refine ⟨hAB.subset.trans hBC.subset, hBC.connected, hBC.root_protected,
    W ∩ Z, hW.inter hZ, subset_inter hSW hSZ, ?_⟩
  ext x
  constructor
  · rintro ⟨hx, hwx, hzx⟩
    exact ⟨(hw.subset ⟨(hz.subset ⟨hx, hzx⟩).1, hwx⟩).1, hwx, hzx⟩
  · rintro ⟨hx, hwx, hzx⟩
    exact ⟨(hz.symm.subset ⟨(hw.symm.subset ⟨hx, hwx⟩).1, hzx⟩).1, hwx, hzx⟩

/-- The complete actual next carrier stays connected for every monotone
mixed step. An inner branch can be monotone only if its carrier is unchanged;
an outer branch thickens the unique old component by a connected handle. -/
theorem connected_of_monotone_step {A B : MultiCoreIn U}
    (hs : ActualComponentMixedStep B A) (hAB : A.carrier ⊆ B.carrier)
    (hc : IsConnected A.carrier) : IsConnected B.carrier := by
  obtain ⟨a, R, hRf, hRm, hRsp, c, D, r, hr, hb, hn, hcases⟩ := hs
  let K := connectedComponentComplex A.complex a
  letI : Finite (connectedComponentComplex A.complex a).faces :=
    (connectedComponentComplex_faces_finite A.complex a).to_subtype
  have hK : K.space = A.carrier := by
    obtain ⟨x, hx⟩ := ConnectedComponents.surjective_coe a
    change (connectedComponentComplex A.complex a).space = A.complex.space
    rw [← hx, connectedComponentComplex_mk, restrict_connectedComponentIn_space]
    exact hc.isPreconnected.connectedComponentIn x.property
  have hRe : R.space = ∅ := by
    rw [hRsp, hK, sdiff_self]
  rcases hcases with hi | ho
  · obtain ⟨_, _, d, _, _, hB⟩ := hi
    have hBA : B.carrier ⊆ A.carrier := by
      rw [hB, hRe, union_empty]
      exact d.cut_in_core.trans hK.subset
    exact (Subset.antisymm hBA hAB).symm ▸ hc
  · obtain ⟨_, _, d, hB⟩ := ho
    have he : d.complex.space ∪ R.space = d.complex.space :=
      (congrArg (fun T : Set E => d.complex.space ∪ T) hRe).trans (union_empty _)
    rw [hB, he, d.union_eq]
    exact d.connected

def Minimal (S : Set E) (seed A : MultiCoreIn U) : Prop :=
  RootedExpansion S seed A ∧
    ∀ B : MultiCoreIn U, RootedExpansion S seed B → cost A ≤ cost B

/-- A nonempty family of actual rooted enlargements has a least intrinsic
boundary cost. No terminal or incompressibility data is an input. -/
theorem exists_minimal (seed : MultiCoreIn U)
    (hc : IsConnected seed.carrier) (hp : Protected S seed) :
    ∃ A : MultiCoreIn U, Minimal S seed A := by
  have hex : ∃ k : ℕ, ∃ A : MultiCoreIn U,
      RootedExpansion S seed A ∧ cost A = k :=
    ⟨cost seed, seed, RootedExpansion.refl seed hc hp, rfl⟩
  obtain ⟨A, hA, hk⟩ := Nat.find_spec hex
  refine ⟨A, hA, ?_⟩
  intro B hB
  rw [hk]
  exact Nat.find_min' hex ⟨B, hB, rfl⟩

theorem Minimal.replacement {seed A B : MultiCoreIn U}
    (h : Minimal S seed A) (hB : RootedExpansion S seed B)
    (hc : cost B ≤ cost A) : Minimal S seed B :=
  ⟨hB, fun C hC => hc.trans (h.2 C hC)⟩

/-- The actual supported exterior compression proves outer
incompressibility of any least-cost rooted enlargement. -/
theorem Minimal.outer {seed A : MultiCoreIn U}
    (h : ClosedSide V U S) (hdim : Module.finrank ℝ E = 3)
    (hA : Minimal S seed A) : OuterIncompressible hdim A := by
  by_contra hbad
  unfold OuterIncompressible at hbad
  push_neg at hbad
  obtain ⟨c, x, hx⟩ := hbad
  obtain ⟨D, r, hr, hDA, hDU, hb, hn⟩ :=
    RelativeClosedSideDisk.disk_from_closed_side_noninjectivity h hdim A hA.1.root_protected c x hx
  obtain ⟨B, hs, hAB, W, hW, hSW, hg⟩ :=
    RelativeOuterStep.exists_outer_step_in_closed_side h hdim A c D r hr hDA hDU hb hn
  have hB : RootedExpansion S A B := {
    subset := hAB
    connected := connected_of_monotone_step hs hAB hA.1.connected
    root_protected := RelativeClosedSideBarrier.protected_of_germ h A B hdim
      hA.1.root_protected W hW hSW hg
    germ := ⟨W, hW, hSW, hg⟩
  }
  exact (Nat.not_lt_of_ge (hA.2 B (hA.1.trans hB)))
    (MixedCoreSaturationCertified.actual_component_step_strict hdim hs)

/-- Original target generation is preserved by the literal factorization
through an admissible enlargement. No assertion about the enlargement
inclusion itself being surjective is used. -/
theorem surjective_at_old_basepoint {seed A : MultiCoreIn U}
    (hsub : seed.carrier ⊆ A.carrier) (b : seed.carrier)
    (hgen : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion seed.inside) b)) :
    Function.Surjective (FundamentalGroup.map (ContinuousMap.inclusion A.inside)
      (Set.inclusion hsub b)) := by
  let j := ContinuousMap.inclusion hsub
  let f := ContinuousMap.inclusion A.inside
  intro g
  obtain ⟨u, hu⟩ := hgen g
  refine ⟨FundamentalGroup.map j b u, ?_⟩
  have ht : FundamentalGroup.map f (j b) (FundamentalGroup.map j b u) =
      FundamentalGroup.map (ContinuousMap.inclusion seed.inside) b u := by
    induction u using Path.Homotopic.Quotient.ind with
    | mk q => rfl
  exact ht.trans hu

end RauzyN4.RelativeOuterMinimal
