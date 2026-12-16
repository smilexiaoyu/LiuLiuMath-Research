import RauzyN4.ActualHandleEpiObstruction
import RauzyN4.ActualRootSeparatingFreeProduct

/-! A root that surjects onto the original carrier forces every actual
cut avoiding that root to separate.  The component away from the root
then has trivial fundamental group, by the ACTUAL restoring-handle
free-product isomorphism. -/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCutRootEpi

open HandleReconstructionGoal ActualRootSeparatingFreeProduct
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem subsingleton_right_of_inl_surjective
    {L R : Type*} [Group L] [Group R]
    (h : Function.Surjective (Monoid.Coprod.inl : L →* Monoid.Coprod L R)) :
    Subsingleton R := by
  let q : Monoid.Coprod L R →* R :=
    Monoid.Coprod.lift (1 : L →* R) (MonoidHom.id R)
  have hone (g : R) : g = 1 := by
    obtain ⟨a, ha⟩ := h (Monoid.Coprod.inr g)
    have hq := congrArg q ha
    simpa only [q, Monoid.Coprod.lift_apply_inl, Monoid.Coprod.lift_apply_inr,
      MonoidHom.one_apply, MonoidHom.id_apply] using hq.symm
  exact ⟨fun x y => (hone x).trans (hone y).symm⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {N : Geometry.SimplicialComplex ℝ E} [Finite N.faces]
  {D U : Set E} {r : (Fin 3 → ℝ) → E}

theorem cut_disconnected_of_root_surjective
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (S : Set E) (hSN : S ⊆ N.space) (hSB : Disjoint S d.ball) (b : S)
    (hs : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion hSN) b)) :
    ¬ IsConnected d.cut.space := by
  have hSC : S ⊆ d.cut.space := by
    intro x hx
    exact (d.restoration.symm.subset (hSN hx)).resolve_right
      (Set.disjoint_left.mp hSB hx)
  let h : FundamentalGroup S b →* FundamentalGroup d.cut.space (Set.inclusion hSC b) :=
    FundamentalGroup.map (ContinuousMap.inclusion hSC) b
  let q := FundamentalGroup.map (cutInclusion d) (Set.inclusion hSC b)
  have htri : q.comp h = FundamentalGroup.map (ContinuousMap.inclusion hSN) b := by
    ext a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨a, ha⟩ := hs z
    exact ⟨h a, (DFunLike.congr_fun htri a).trans ha⟩
  intro hc
  exact ActualHandleEpiObstruction.cut_not_surjective_of_connected d hc
    (Set.inclusion hSC b) hq

/-- No component, group, or restoring prism is replaced.  The returned
basepoint belongs to the actual non-root component of the supplied cut. -/
theorem exists_trivial_other_component_of_root_surjective
    (hNc : IsConnected N.space)
    (d : InteriorCompressionGoal.ActualInteriorCompressionData N D U r)
    (S : Set E) (hS : IsConnected S) (hSN : S ⊆ N.space)
    (hSB : Disjoint S d.ball) (b : S)
    (hs : Function.Surjective
      (FundamentalGroup.map (ContinuousMap.inclusion hSN) b)) :
    (¬ IsConnected d.cut.space) ∧
      ∃ c₀ c₁ : ConnectedComponents d.cut.space, c₀ ≠ c₁ ∧
        ∃ hSc₀ : S ⊆ (connectedComponentComplex d.cut c₀).space,
        ∃ b₁ : (connectedComponentComplex d.cut c₁).space,
          Subsingleton (FundamentalGroup (connectedComponentComplex d.cut c₁).space b₁) := by
  have hsep := cut_disconnected_of_root_surjective d S hSN hSB b hs
  obtain ⟨c₀, c₁, hne, hSc₀, b₁, Φ, hΦ⟩ :=
    exists_rooted_separating_freeProduct hNc d S hS hSN hSB hsep b
  let h : FundamentalGroup S b →*
      FundamentalGroup (connectedComponentComplex d.cut c₀).space (Set.inclusion hSc₀ b) :=
    FundamentalGroup.map (ContinuousMap.inclusion hSc₀) b
  let q := FundamentalGroup.map (componentInclusion d c₀) (Set.inclusion hSc₀ b)
  have htri : q.comp h = FundamentalGroup.map (ContinuousMap.inclusion hSN) b := by
    ext a
    induction a using Path.Homotopic.Quotient.ind with
    | mk p => rfl
  have hq : Function.Surjective q := by
    intro z
    obtain ⟨a, ha⟩ := hs z
    exact ⟨h a, (DFunLike.congr_fun htri a).trans ha⟩
  have hl : Function.Surjective (Monoid.Coprod.inl :
      FundamentalGroup (connectedComponentComplex d.cut c₀).space (Set.inclusion hSc₀ b) →*
      Monoid.Coprod
        (FundamentalGroup (connectedComponentComplex d.cut c₀).space (Set.inclusion hSc₀ b))
        (FundamentalGroup (connectedComponentComplex d.cut c₁).space b₁)) := by
    intro z
    obtain ⟨a, ha⟩ := hq (Φ z)
    refine ⟨a, Φ.injective ?_⟩
    exact (DFunLike.congr_fun hΦ a).trans ha
  exact ⟨hsep, c₀, c₁, hne, hSc₀, b₁, subsingleton_right_of_inl_surjective hl⟩

end RauzyN4.ActualCutRootEpi
