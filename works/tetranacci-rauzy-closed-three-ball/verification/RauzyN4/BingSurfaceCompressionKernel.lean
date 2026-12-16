import RauzyN4.BingDiskAttachmentKernel
import RauzyN4.BingSideNeighborhoodKernel
import RauzyN4.BingSidePLSeparatingSurface
import Mathlib.Tactic

/-!
Research continuation, 2026-11-17. NOT NATIVE VERIFIED.

The zero ambient pi_1 image is preserved by a genuine surface compression.
Both caps are attached to the entire old surface. The new capped component
is an actual subset of that union, so the two actual cell-attachment
surjections pay the invariant without a connectedness assumption on the
cut-open surface. Strong induction on the first Betti number then constructs
a PL sphere in the same prescribed open set.

The final original-sphere theorem obtains the initial zero inclusion from
the side-neighborhood kernel and obtains the first PL separator geometrically.
It has no input PL surface, ambient step, clean disk, compression certificate,
or terminality premise.
-/

noncomputable section
open Set Topology Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSurfaceCompressionKernel

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A genuine compression lowers Betti number and preserves zero image in
the fundamental group of the fixed original ambient open set. -/
theorem exists_compression_preserving_zero_inclusion
    (S : Geometry.SimplicialComplex ℝ E) [Finite S.faces]
    (hS : IsCombinatorialManifold 2 S) (hdim : Module.finrank ℝ E = 3)
    (hSc : IsConnected S.space) (hnot : ¬ IsPLSphere 2 S.space)
    {U H T : Set E} (hU : IsOpen U) (hSU : S.space ⊆ U)
    (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ) (hsep : Separates S.space H T)
    (hzero : ∀ x : S.space, ∀ g : FundamentalGroup S.space x,
      FundamentalGroup.map
        (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x g = 1) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      ∃ hPU : P.space ⊆ U,
        IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
        IsOrientable 2 P ∧ IsTwoSided P.space ∧ Separates P.space H T ∧
        DifferentialGeometry.Homology.bettiOne P.space < DifferentialGeometry.Homology.bettiOne S.space ∧
        (∀ x : P.space, ∀ g : FundamentalGroup P.space x,
          FundamentalGroup.map
            (⟨Set.inclusion hPU, continuous_inclusion hPU⟩ : C(P.space, U)) x g = 1) := by
  classical
  have hSp : IsPathConnected S.space :=
    SimplicialComplex.isPathConnected_geometricSpace S hSc
  letI : PathConnectedSpace S.space := isPathConnected_iff_pathConnectedSpace.mp hSp
  have hnotSC : ¬ SimplyConnectedSpace S.space := by
    intro h
    letI := h
    exact hnot (hS.isPLSphere_two_of_simplyConnectedSpace S)
  obtain ⟨b, hb⟩ := hSc.nonempty
  let s : S.space := ⟨b, hb⟩
  obtain ⟨g, hg⟩ := exists_fundamentalGroup_ne_one_of_not_simplyConnectedSpace hnotSC s
  obtain ⟨D, r, hr, hDU, hmeet, _hboundary, hnon⟩ :=
    hS.exists_essential_disk_in_neighborhood_of_fundamentalGroup_map_eq_one
      PinnedLoopCompatible.loop_theorem S hdim hSc hU hSU s g hg (hzero s g)
  obtain ⟨N, W, D₀, D₁, f, rho, r₀, r₁, hN, hNU, _hDN, _hinside,
      _hproper, _hNnear, _hf, _hzero, hwall, _hW, _hWpoly, _hWnear,
      hrho, hrhozero, _hcompatible, hr₀, hr₁, hdis, hfront, hmeet₀, hmeet₁, hbd₀, hbd₁⟩ :=
    hS.exists_compression_neighborhood_of_spanning_disk S hSc hdim hr hmeet hU hDU
  have hHN : H ⊆ Nᶜ := fun y hy hyN => hHU hy (hNU hyN)
  have hTN : T ⊆ Nᶜ := fun y hy hyN => hTU hy (hNU hyN)
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPC, hPsep, hbeta, _hPcomponent⟩ :=
    hS.exists_separating_component_bettiOne_lt_of_spanning_disk S hSc hdim
      hr hmeet hnon hrho hrhozero hN hwall hr₀ hr₁ hdis hfront hmeet₀ hmeet₁ hbd₀ hbd₁
      hH hT hsep hHN hTN
  letI := hPfin.to_subtype
  have hD₀N : D₀ ⊆ N := by
    intro y hy
    exact hN.isPolyhedron.isClosed.frontier_subset
      (hfront.symm.subset (Or.inl (Or.inr hy)))
  have hD₁N : D₁ ⊆ N := by
    intro y hy
    exact hN.isPolyhedron.isClosed.frontier_subset (hfront.symm.subset (Or.inr hy))
  have hD₀U : D₀ ⊆ U := hD₀N.trans hNU
  have hD₁U : D₁ ⊆ U := hD₁N.trans hNU
  have hSmeet₀ : S.space ∩ D₀ = r₀ '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · intro y hy
      exact hmeet₀.subset ⟨hwall.subset ⟨hy.1, hD₀N hy.2⟩, hy.2⟩
    · intro y hy
      have h := hmeet₀.symm.subset hy
      exact ⟨(hwall.symm.subset h.1).1, h.2⟩
  have hSmeet₁ : S.space ∩ D₁ = r₁ '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · intro y hy
      exact hmeet₁.subset ⟨hwall.subset ⟨hy.1, hD₁N hy.2⟩, hy.2⟩
    · intro y hy
      have h := hmeet₁.symm.subset hy
      exact ⟨(hwall.symm.subset h.1).1, h.2⟩
  let X₁ := S.space ∪ D₀
  have hX₁U : X₁ ⊆ U := union_subset hSU hD₀U
  have hX₁c : IsClosed X₁ := (isPolyhedron_space S).isClosed.union
    (show IsPLBall 2 D₀ from ⟨r₀, hr₀⟩).isPolyhedron.isClosed
  have hX₁p : IsPathConnected X₁ :=
    BingDiskAttachmentKernel.isPathConnected_union_of_exact_rim hSp hr₀ hSmeet₀
  have hzero₁ : ∀ x : X₁, ∀ g : FundamentalGroup X₁ x,
      FundamentalGroup.map
        (⟨Set.inclusion hX₁U, continuous_inclusion hX₁U⟩ : C(X₁, U)) x g = 1 :=
    BingDiskAttachmentKernel.fundamentalGroup_map_eq_one_of_pl_disk_attachment
      (isPolyhedron_space S).isClosed hSp hr₀ hSmeet₀ hSU hD₀U hzero
  have hX₁meet₁ : X₁ ∩ D₁ = r₁ '' stdSimplexBoundary 2 := by
    apply Subset.antisymm
    · rintro y ⟨hyS | hyD₀, hyD₁⟩
      · exact hSmeet₁.subset ⟨hyS, hyD₁⟩
      · exact False.elim (disjoint_left.mp hdis hyD₀ hyD₁)
    · intro y hy
      have h := hSmeet₁.symm.subset hy
      exact ⟨Or.inl h.1, h.2⟩
  let X₂ := X₁ ∪ D₁
  have hX₂U : X₂ ⊆ U := union_subset hX₁U hD₁U
  have hzero₂ : ∀ x : X₂, ∀ g : FundamentalGroup X₂ x,
      FundamentalGroup.map
        (⟨Set.inclusion hX₂U, continuous_inclusion hX₂U⟩ : C(X₂, U)) x g = 1 :=
    BingDiskAttachmentKernel.fundamentalGroup_map_eq_one_of_pl_disk_attachment
      hX₁c hX₁p hr₁ hX₁meet₁ hX₁U hD₁U hzero₁
  have hCX₂ : closure (S.space \ W) ∪ D₀ ∪ D₁ ⊆ X₂ := by
    rintro y ((hy | hy) | hy)
    · exact Or.inl (Or.inl
        ((closure_minimal sdiff_subset (isPolyhedron_space S).isClosed) hy))
    · exact Or.inl (Or.inr hy)
    · exact Or.inr hy
  have hPX₂ : P.space ⊆ X₂ := hPC.trans hCX₂
  have hPU : P.space ⊆ U := hPX₂.trans hX₂U
  refine ⟨P, hPfin, hPU, hP, hPc, hPo, hPt, hPsep, hbeta, ?_⟩
  let j : C(P.space, X₂) := ⟨Set.inclusion hPX₂, continuous_inclusion hPX₂⟩
  let i : C(X₂, U) := ⟨Set.inclusion hX₂U, continuous_inclusion hX₂U⟩
  exact BingDiskAttachmentKernel.fundamentalGroup_map_eq_one_of_subset j i hzero₂

/-- Genuine finite Betti descent constructs a separating PL sphere in the
same open set. The zero inclusion invariant is proved by actual cap attachment
at every step; no terminality or eventual sphere is an input. -/
theorem exists_separating_PL_sphere_of_zero_inclusion
    (hdim : Module.finrank ℝ E = 3) {U H T : Set E}
    (hU : IsOpen U) (hH : IsPreconnected H) (hT : IsPreconnected T)
    (hHU : H ⊆ Uᶜ) (hTU : T ⊆ Uᶜ)
    (S : Geometry.SimplicialComplex ℝ E) (hSfin : S.faces.Finite)
    (hS : IsCombinatorialManifold 2 S) (hSc : IsConnected S.space)
    (hSU : S.space ⊆ U) (hsep : Separates S.space H T)
    (hzero : ∀ x : S.space, ∀ g : FundamentalGroup S.space x,
      FundamentalGroup.map
        (⟨Set.inclusion hSU, continuous_inclusion hSU⟩ : C(S.space, U)) x g = 1) :
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
      IsOrientable 2 P ∧ IsTwoSided P.space ∧ P.space ⊆ U ∧
      Separates P.space H T ∧ IsPLSphere 2 P.space := by
  classical
  let Result : Prop :=
    ∃ (P : Geometry.SimplicialComplex ℝ E) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
      IsOrientable 2 P ∧ IsTwoSided P.space ∧ P.space ⊆ U ∧
      Separates P.space H T ∧ IsPLSphere 2 P.space
  have main : ∀ n : ℕ, ∀ (L : Geometry.SimplicialComplex ℝ E)
      (hLfin : L.faces.Finite),
      IsCombinatorialManifold 2 L → IsConnected L.space →
      ∀ (hLU : L.space ⊆ U), Separates L.space H T →
      (∀ x : L.space, ∀ g : FundamentalGroup L.space x,
        FundamentalGroup.map
          (⟨Set.inclusion hLU, continuous_inclusion hLU⟩ : C(L.space, U)) x g = 1) →
      DifferentialGeometry.Homology.bettiOne L.space = n → Result := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L hLfin hL hLc hLU hLsep hLzero hLn
      letI := hLfin.to_subtype
      by_cases hsphere : IsPLSphere 2 L.space
      · exact ⟨L, hLfin, hL, hLc,
          hL.isOrientable_of_finrank_eq_three L hdim hLc,
          hL.isTwoSided L hdim hLc, hLU, hLsep, hsphere⟩
      obtain ⟨P, hPfin, hPU, hP, hPc, _hPo, _hPt, hPsep, hbeta, hPzero⟩ :=
        exists_compression_preserving_zero_inclusion L hL hdim hLc hsphere
          hU hLU hH hT hHU hTU hLsep hLzero
      have hlt : DifferentialGeometry.Homology.bettiOne P.space < n := by rwa [hLn] at hbeta
      exact ih (DifferentialGeometry.Homology.bettiOne P.space) hlt P hPfin hP hPc hPU hPsep hPzero rfl
  exact main (DifferentialGeometry.Homology.bettiOne S.space) S hSfin hS hSc hSU hsep hzero rfl

abbrev Space3 := EuclideanSpace ℝ (Fin 3)
abbrev SourceSphere := ↥(Metric.sphere (0 : Space3) 1)

/-- Every prescribed original-sphere neighborhood contains a real PL sphere
in the chosen complementary component separating the whole original sphere
from the chosen component point. The initial surface, clean compressions,
cap kernel invariant, and finite descent are all constructed internally. -/
theorem exists_side_separating_PL_sphere_in_neighborhood
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (a : Space3) (ha : a ∈ (range e)ᶜ)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    {W : Set Space3} (hWo : IsOpen W) (hSW : range e ⊆ W) :
    ∃ (P : Geometry.SimplicialComplex ℝ Space3) (hPfin : P.faces.Finite),
      letI := hPfin.to_subtype
      IsCombinatorialManifold 2 P ∧ IsConnected P.space ∧
      IsOrientable 2 P ∧ IsTwoSided P.space ∧
      P.space ⊆ connectedComponentIn (range e)ᶜ a ∩ W ∧
      Separates P.space (range e) ({a} : Set Space3) ∧ IsPLSphere 2 P.space := by
  classical
  let U := connectedComponentIn (range e)ᶜ a
  let W₀ : Set Space3 := W \ {a}
  have hW₀o : IsOpen W₀ := hWo.sdiff isClosed_singleton
  have hSW₀ : range e ⊆ W₀ := by
    intro x hx
    refine ⟨hSW hx, ?_⟩
    intro hxa
    exact ha (mem_singleton_iff.mp hxa ▸ hx)
  obtain ⟨V, hVW₀, hVo, hSV, hkernel⟩ :=
    BingSideNeighborhoodKernel.exists_neighborhood_side_fundamentalGroup_map_eq_one
      e he a ha hfill hW₀o hSW₀
  obtain ⟨L, hLfin, hL, hLc, _hLo, _hLt, hLUV, hLsep⟩ :=
    BingSidePLSeparatingSurface.exists_side_separating_PL_surface_in_neighborhood
      e he ha hVo hSV
  let A : Set Space3 := U ∩ W₀
  have hAo : IsOpen A :=
    ((isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn).inter hW₀o
  have hLA : L.space ⊆ A := fun x hx => ⟨(hLUV hx).1, hVW₀ (hLUV hx).2⟩
  have hAUV : A ⊆ U ∩ W := fun x hx => ⟨hx.1, hx.2.1⟩
  let j : C(L.space, ↥(U ∩ V)) := ⟨Set.inclusion hLUV, continuous_inclusion hLUV⟩
  let i := BingSideNeighborhoodKernel.interInclusion U hVW₀
  have hLzero : ∀ x : L.space, ∀ g : FundamentalGroup L.space x,
      FundamentalGroup.map
        (⟨Set.inclusion hLA, continuous_inclusion hLA⟩ : C(L.space, A)) x g = 1 := by
    intro x g
    have h := hkernel (j x) (FundamentalGroup.map j x g)
    change Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map g j) i =
      Path.Homotopic.Quotient.refl (i (j x)) at h
    rw [← Path.Homotopic.Quotient.map_comp] at h
    exact h
  letI : SimplyConnectedSpace SourceSphere := sphereTwoSimplyConnectedSpace
  have hSc : IsPreconnected (range e) := (isConnected_range e.continuous).isPreconnected
  have hSA : range e ⊆ Aᶜ := by
    intro x hx hxA
    exact connectedComponentIn_subset (range e)ᶜ a hxA.1 hx
  have haA : ({a} : Set Space3) ⊆ Aᶜ := fun x hx hxA => hxA.2.2 hx
  obtain ⟨P, hPfin, hP, hPc, hPo, hPt, hPA, hPsep, hPsphere⟩ :=
    exists_separating_PL_sphere_of_zero_inclusion (by simp [Space3]) hAo hSc
      isConnected_singleton.isPreconnected hSA haA L hLfin hL hLc hLA hLsep hLzero
  exact ⟨P, hPfin, hP, hPc, hPo, hPt, hPA.trans hAUV, hPsep, hPsphere⟩

end RauzyN4.BingSurfaceCompressionKernel
