import RauzyN4.ActualCutFreeFactorDetector
import RauzyN4.WeakKurosh

/-! The actual same-cut detector confines the same root-normally-generated
subgroup to the actual cut group.  The weak Kurosh support theorem and
the geometric detector are both proved independently. -/

noncomputable section
open Set Topology Function
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.RootNormalCutSupport
open HandleReconstructionGoal ActualCutFreeFactorDetector
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

universe u

section Algebra
variable {H Γ G L R : Type u} [Group H] [Group Γ] [Group G] [Group L] [Group R]

theorem support_of_left_detector
    (ψ : G →* Monoid.Coprod L R) (hψ : Injective ψ)
    (j : L →* G) (hleft : ψ.comp j = Monoid.Coprod.inl)
    (e : Γ →* G) (he : Injective e)
    (h : H →* Γ) (hnormal : Subgroup.normalClosure (Set.range h) = ⊤)
    (a : H →* L) (hroot : e.comp h = j.comp a) :
    Set.range e ⊆ Set.range j ∧ Injective j := by
  have hrange : Set.range ((ψ.comp e).comp h) ⊆ Set.range Monoid.Coprod.inl := by
    rintro _ ⟨x, rfl⟩
    refine ⟨a x, ?_⟩
    have ht := DFunLike.congr_fun hroot x
    change e (h x) = j (a x) at ht
    change Monoid.Coprod.inl (a x) = ψ (e (h x))
    rw [ht]
    exact (DFunLike.congr_fun hleft (a x)).symm
  have hs := WeakKurosh.range_subset_left_of_normalGeneration
    (ψ.comp e) (hψ.comp he) h hnormal hrange
  constructor
  · rintro _ ⟨x, rfl⟩
    obtain ⟨l, hl⟩ := hs ⟨x, rfl⟩
    refine ⟨l, hψ ?_⟩
    exact (DFunLike.congr_fun hleft l).trans hl
  · intro x y hxy
    apply (show Injective (Monoid.Coprod.inl : L →* Monoid.Coprod L R) from
      Monoid.Coprod.inl_injective)
    calc
      Monoid.Coprod.inl x = ψ (j x) := (DFunLike.congr_fun hleft x).symm
      _ = ψ (j y) := congrArg ψ hxy
      _ = Monoid.Coprod.inl y := DFunLike.congr_fun hleft y

end Algebra

section ActualCut
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
    {D U : Set E} {r : (Fin 3 → ℝ) → E}
    {Γ : Type} [Group Γ]

/-- The same actual cut preserves the whole original normally-generated
subgroup.  In the nonseparating branch the whole cut is the retained core;
no extra loop or arbitrary connector remains to be eliminated. -/
theorem actual_cut_support
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (S : Set E) (hSN : S ⊆ N.space) (hSB : Disjoint S d.ball) (b : S)
    (e : Γ →* FundamentalGroup N.space (Set.inclusion hSN b)) (he : Injective e)
    (h : FundamentalGroup S b →* Γ)
    (hnormal : Subgroup.normalClosure (Set.range h) = ⊤)
    (hroot : e.comp h = FundamentalGroup.map (ContinuousMap.inclusion hSN) b) :
    ∃ hSC : S ⊆ d.cut.space,
      Set.range e ⊆ Set.range
        (FundamentalGroup.map (cutInclusion d) (Set.inclusion hSC b)) ∧
      Injective (FundamentalGroup.map (cutInclusion d) (Set.inclusion hSC b)) := by
  have hSC : S ⊆ d.cut.space := by
    intro x hx
    exact (d.restoration.symm.subset (hSN hx)).resolve_right
      (Set.disjoint_left.mp hSB hx)
  obtain ⟨ψ, hψ, hleft⟩ := exists_actual_cut_detector d (Set.inclusion hSC b)
  let j := FundamentalGroup.map (cutInclusion d) (Set.inclusion hSC b)
  let a := FundamentalGroup.map (ContinuousMap.inclusion hSC) b
  have htriangle : j.comp a = FundamentalGroup.map (ContinuousMap.inclusion hSN) b := by
    ext g
    induction g using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  exact ⟨hSC, support_of_left_detector ψ hψ j hleft e he h hnormal a
    (hroot.trans htriangle.symm)⟩

end ActualCut
end RauzyN4.RootNormalCutSupport
