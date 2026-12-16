import RauzyN4.TwoOverlapGenerators
import RauzyN4.ActualTwoEndedPrismCover

/-! Restore the original connected cut carrier with its actual prism.  Every
generator of the restored space comes from the actual carrier, transported
along a path inside its outer collar, or from the specified prism-axis loop.
-/

noncomputable section

open Set CategoryTheory
open scoped ContinuousMap
open DifferentialGeometry.Topology
open DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.ActualNonseparatingHandle

open ExteriorHandlePi1 TwoEndedPrismCover

set_option autoImplicit false
set_option Elab.async false

variable {Y : Type*} [TopologicalSpace Y] {C B N : Set Y}
    {e : HandlePrism ≃ₜ B}

noncomputable def coreFactorEquiv
    (d : ActualTwoEndedCover C N e) (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b)) :
    FundamentalGroup C b ≃*
      FundamentalGroup d.outer (leftBasepoint d.outer d.x₀ d.hx₀.1) :=
  (fundamentalGroupMulEquivOfHomotopyEquiv d.outerEquiv b (d.outerEquiv b) rfl).trans
    (fundamentalGroupChangeBasepoint γ)

/-- The carrier map uses the actual inclusion into the outer collar, the
specified path in that collar, and its actual inclusion into original N. -/
noncomputable def coreFactorHom
    (d : ActualTwoEndedCover C N e) (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b)) :
    FundamentalGroup C b →* FundamentalGroup N d.x₀ :=
  (FundamentalGroup.map (subsetToAmbient d.outer)
    (leftBasepoint d.outer d.x₀ d.hx₀.1)).comp (coreFactorEquiv d b γ).toMonoidHom

theorem coreFactorHom_apply
    (d : ActualTwoEndedCover C N e) (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b))
    (g : FundamentalGroup C b) :
    coreFactorHom d b γ g =
      FundamentalGroup.map (subsetToAmbient d.outer)
        (leftBasepoint d.outer d.x₀ d.hx₀.1)
          (fundamentalGroupChangeBasepoint γ
            (FundamentalGroup.mapOfEq d.outerEquiv.toFun rfl g)) := by
  change FundamentalGroup.map (subsetToAmbient d.outer)
      (leftBasepoint d.outer d.x₀ d.hx₀.1)
        (fundamentalGroupChangeBasepoint γ
          ((↑(fundamentalGroupMulEquivOfHomotopyEquiv
            d.outerEquiv b (d.outerEquiv b) rfl) :
              FundamentalGroup C b →* FundamentalGroup d.outer (d.outerEquiv b)) g)) = _
  rw [fundamentalGroupMulEquivOfHomotopyEquiv_toMonoidHom]

/-- The continuous map used above fixes every original carrier point. -/
theorem coreFactor_pointwise_source
    (d : ActualTwoEndedCover C N e) (b : C) :
    (((subsetToAmbient d.outer).comp d.outerEquiv.toFun b : N) : Y) = (b : Y) :=
  d.outerPoint b

/-- No generators are lost when the outer-collar factor is replaced by the
actual original carrier factor. -/
theorem range_coreFactorHom
    (d : ActualTwoEndedCover C N e) (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b)) :
    Set.range (coreFactorHom d b γ) =
      Set.range (FundamentalGroup.map (subsetToAmbient d.outer)
        (leftBasepoint d.outer d.x₀ d.hx₀.1)) := by
  ext g
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨coreFactorEquiv d b γ a, rfl⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := (coreFactorEquiv d b γ).surjective a
    exact ⟨c, rfl⟩

/-- Actual carrier loops and the actual prism-axis crossing loop generate
the whole original ambient carrier N. The connecting paths remain in the
actual outer collar, and the inner path is the recorded prism axis. -/
theorem actual_core_and_axis_generate
    (d : ActualTwoEndedCover C N e) [PathConnectedSpace C] (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b))
    (α : Path (leftBasepoint d.outer d.x₀ d.hx₀.1)
      (leftBasepoint d.outer d.x₁ d.hx₁.1)) :
    Subgroup.closure (Set.range (coreFactorHom d b γ) ∪
      {TwoOverlapGenerators.crossingLoop d.outer d.inner d.x₀ d.x₁ d.hx₀ d.hx₁
        α d.axis}) = ⊤ := by
  letI : PathConnectedSpace d.outer := pathConnectedSpace_of_homotopyEquiv d.outerEquiv
  letI : ContractibleSpace d.inner := d.innerContractible
  rw [range_coreFactorHom]
  exact TwoOverlapGenerators.closure_image_union_crossing_eq_top
    d.outer d.inner d.outerOpen d.innerOpen d.cover d.x₀ d.x₁ d.hx₀ d.hx₁
      α d.axis d.overlapRepresentative

/-- Each original carrier basepoint admits controlled connector choices;
the extra generator is still the same actual prism-axis crossing. -/
theorem exists_actual_core_and_axis_generation
    (d : ActualTwoEndedCover C N e) [PathConnectedSpace C] (b : C) :
    ∃ (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b))
      (α : Path (leftBasepoint d.outer d.x₀ d.hx₀.1)
        (leftBasepoint d.outer d.x₁ d.hx₁.1)),
      Subgroup.closure (Set.range (coreFactorHom d b γ) ∪
        {TwoOverlapGenerators.crossingLoop d.outer d.inner d.x₀ d.x₁ d.hx₀ d.hx₁
          α d.axis}) = ⊤ := by
  letI : PathConnectedSpace d.outer := pathConnectedSpace_of_homotopyEquiv d.outerEquiv
  exact ⟨PathConnectedSpace.somePath _ _, PathConnectedSpace.somePath _ _,
    actual_core_and_axis_generate d b _ _⟩

private theorem closure_range_union_singleton_equiv
    {A G K : Type*} [Group A] [Group G] [Group K]
    (f : A →* G) (E : G ≃* K) (x : G)
    (h : Subgroup.closure (Set.range f ∪ {x}) = ⊤) :
    Subgroup.closure (Set.range (E.toMonoidHom.comp f) ∪ {E x}) = ⊤ := by
  let S : Subgroup K :=
    Subgroup.closure (Set.range (E.toMonoidHom.comp f) ∪ {E x})
  have hpre : Subgroup.closure (Set.range f ∪ {x}) ≤ S.comap E.toMonoidHom := by
    apply (Subgroup.closure_le _).mpr
    rintro z (⟨a, rfl⟩ | hz)
    · exact Subgroup.subset_closure (Or.inl ⟨a, rfl⟩)
    · rcases hz with rfl
      exact Subgroup.subset_closure (Or.inr rfl)
  rw [h] at hpre
  apply top_unique
  intro y _
  obtain ⟨z, rfl⟩ := E.surjective y
  exact hpre (show z ∈ (⊤ : Subgroup G) from trivial)

/-- Move the whole generation statement back to the chosen original carrier
point. Naturality cancels the outer connector in the carrier factor; the extra
loop is the actual prism-axis crossing transported by that same connector. -/
theorem actual_core_and_axis_generate_at_source
    (d : ActualTwoEndedCover C N e) [PathConnectedSpace C] (b : C)
    (γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b))
    (α : Path (leftBasepoint d.outer d.x₀ d.hx₀.1)
      (leftBasepoint d.outer d.x₁ d.hx₁.1)) :
    Subgroup.closure
      (Set.range (FundamentalGroup.map
        ((subsetToAmbient d.outer).comp d.outerEquiv.toFun) b) ∪
        {(fundamentalGroupChangeBasepoint
          (γ.map (subsetToAmbient d.outer).continuous)).symm
            (TwoOverlapGenerators.crossingLoop d.outer d.inner d.x₀ d.x₁ d.hx₀ d.hx₁
              α d.axis)}) = ⊤ := by
  let j : C(d.outer, N) := subsetToAmbient d.outer
  let i : C(C, N) := j.comp d.outerEquiv.toFun
  let q : Path d.x₀ (i b) := γ.map j.continuous
  let E : FundamentalGroup N d.x₀ ≃* FundamentalGroup N (i b) :=
    (fundamentalGroupChangeBasepoint q).symm
  have hfactor (g : FundamentalGroup C b) :
      coreFactorHom d b γ g =
        fundamentalGroupChangeBasepoint q (FundamentalGroup.map i b g) := by
    rw [coreFactorHom_apply]
    rw [eq_of_heq (fundamentalGroup_mapOfEq_heq_map
      d.outerEquiv.toFun b (d.outerEquiv b) rfl g)]
    change FundamentalGroup.map j (leftBasepoint d.outer d.x₀ d.hx₀.1)
      (fundamentalGroupChangeBasepoint γ
        (FundamentalGroup.map d.outerEquiv.toFun b g)) = _
    rw [← fundamentalGroupChangeBasepoint_map j γ]
    apply congrArg (fundamentalGroupChangeBasepoint q)
    exact Path.Homotopic.Quotient.map_comp.symm
  have hemap : E.toMonoidHom.comp (coreFactorHom d b γ) =
      FundamentalGroup.map i b := by
    ext g
    change E (coreFactorHom d b γ g) = _
    rw [hfactor]
    exact (fundamentalGroupChangeBasepoint q).symm_apply_apply _
  change Subgroup.closure (Set.range (FundamentalGroup.map i b) ∪
    {E (TwoOverlapGenerators.crossingLoop d.outer d.inner d.x₀ d.x₁ d.hx₀ d.hx₁
      α d.axis)}) = ⊤
  rw [← hemap]
  exact closure_range_union_singleton_equiv (coreFactorHom d b γ) E _
    (actual_core_and_axis_generate d b γ α)

/-- At every original carrier basepoint, its literal inclusion image and one
loop generate the restored group. The witness is constructed above from the
original prism axis and paths inside the actual outer collar. -/
theorem exists_original_inclusion_and_one_loop_generation
    (d : ActualTwoEndedCover C N e) (hCN : C ⊆ N)
    [PathConnectedSpace C] (b : C) :
    ∃ ξ : FundamentalGroup N ((ContinuousMap.inclusion hCN) b),
      Subgroup.closure
        (Set.range (FundamentalGroup.map (ContinuousMap.inclusion hCN) b) ∪ {ξ}) = ⊤ := by
  have hi : (subsetToAmbient d.outer).comp d.outerEquiv.toFun =
      ContinuousMap.inclusion hCN := by
    ext x
    exact d.outerPoint x
  rw [← hi]
  letI : PathConnectedSpace d.outer := pathConnectedSpace_of_homotopyEquiv d.outerEquiv
  let γ : Path (leftBasepoint d.outer d.x₀ d.hx₀.1) (d.outerEquiv b) :=
    PathConnectedSpace.somePath _ _
  let α : Path (leftBasepoint d.outer d.x₀ d.hx₀.1)
      (leftBasepoint d.outer d.x₁ d.hx₁.1) := PathConnectedSpace.somePath _ _
  refine ⟨(fundamentalGroupChangeBasepoint
    (γ.map (subsetToAmbient d.outer).continuous)).symm
      (TwoOverlapGenerators.crossingLoop d.outer d.inner d.x₀ d.x₁ d.hx₀ d.hx₁
        α d.axis), ?_⟩
  exact actual_core_and_axis_generate_at_source d b γ α

end RauzyN4.ActualNonseparatingHandle
