import RauzyN4.ActualCurveProductCut
import RauzyN4.ActualSurfaceProductTopology
import RauzyN4.NonseparatingPrismCover

/-!
The two-dimensional finite cut and the topological nonseparating cut
are the same actual subsets.  Both the outer complement and the
quarter cut are constructed from the actual specified curve product.
Connectedness of the original core complement produces connectedness
of this same finite cut, without any fundamental-group assumption.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualCurveProductTopology

open AnnularPrismClosedCut ActualSurfaceProductTopology

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

structure Data (N : Geometry.SimplicialComplex ℝ E)
    (A : Geometry.SimplicialComplex ℝ F) (f : F × ℝ → E) where
  outer : ActualCurveProductCut.Data N A f 0 1
  cut : ActualCurveProductCut.Data N A f (1 / 4) (3 / 4)

theorem exists_actual_cuts
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 2 N)
    (A : Geometry.SimplicialComplex ℝ F) [Finite A.faces]
    (hA : IsCombinatorialManifold 1 A)
    {f : F × ℝ → E} {W : Set E}
    (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
    (hWN : W ⊆ N.space) (hWB : Disjoint W (boundaryComplex 2 N).space) :
    Nonempty (Data N A f) := by
  obtain ⟨outer⟩ := ActualCurveProductCut.exists_actual_middle_cut
    N hN A hA hf hWN hWB (a := 0) (b := 1) le_rfl le_rfl zero_lt_one
  obtain ⟨cut⟩ := ActualCurveProductCut.exists_actual_middle_cut
    N hN A hA hf hWN hWB (a := 1 / 4) (b := 3 / 4)
      (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨outer, cut⟩⟩

namespace Data

variable {N : Geometry.SimplicialComplex ℝ E} {A : Geometry.SimplicialComplex ℝ F}
  {f : F × ℝ → E} (T : Data N A f)
  {W : Set E} (hf : IsPLHomeomorphOn f (A.space ×ˢ Icc (0 : ℝ) 1) W)
  (hWN : W ⊆ N.space)

def complement : Set N.space := ((↑) : N.space → E) ⁻¹' T.outer.remainder.space

theorem complement_closed : IsClosed T.complement := by
  letI : Finite T.outer.remainder.faces := T.outer.finite_remainder.to_subtype
  exact (isPolyhedron_space T.outer.remainder).isClosed.preimage continuous_subtype_val

include hf

theorem outer_space : T.outer.neighborhood.space = W :=
  T.outer.neighborhood_space.trans hf.image_eq

theorem complement_cover : T.complement ∪ ((↑) : N.space → E) ⁻¹' W = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  rcases T.outer.union_eq.symm.subset x.property with hx | hx
  · exact Or.inr ((T.outer_space hf).subset hx)
  · exact Or.inl hx

theorem complement_end_trace (p : A.space × unitInterval) :
    (productWithinHomeomorph N A hf hWN p : N.space) ∈ T.complement ↔
      p.2 = 0 ∨ p.2 = 1 := by
  change f (p.1.val, p.2.val) ∈ T.outer.remainder.space ↔ _
  constructor
  · intro hx
    have hxW : f (p.1.val, p.2.val) ∈ T.outer.neighborhood.space := by
      rw [T.outer_space hf]
      exact hf.bijOn.mapsTo ⟨p.1.property, p.2.property⟩
    obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, hval⟩ := T.outer.seam_eq.subset ⟨hxW, hx⟩
    have htI : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl <;> exact ⟨by norm_num, by norm_num⟩
    have hp : (a, t) = (p.1.val, p.2.val) :=
      hf.bijOn.injOn ⟨ha, htI⟩ ⟨p.1.property, p.2.property⟩ hval
    have htime : t = (p.2 : ℝ) := congrArg Prod.snd hp
    rw [htime] at ht
    exact ht.elim (fun h => Or.inl (Subtype.ext h)) (fun h => Or.inr (Subtype.ext h))
  · intro hp
    have ht : (p.2 : ℝ) ∈ ({0, 1} : Set ℝ) :=
      hp.elim (fun h => Or.inl (congrArg Subtype.val h))
        (fun h => Or.inr (congrArg Subtype.val h))
    exact (T.outer.seam_eq.symm.subset
      ⟨(p.1.val, p.2.val), ⟨p.1.property, ht⟩, rfl⟩).2

theorem remainder_preimage [Finite A.faces] :
    ((↑) : N.space → E) ⁻¹' T.cut.remainder.space =
      (band (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))ᶜ := by
  letI : CompactSpace A.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space A).isCompact
  have hQ : ((↑) : N.space → E) ⁻¹' T.cut.neighborhood.space =
      closedBand (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4) := by
    rw [T.cut.neighborhood_space]
    exact preimage_middleBand N A hf hWN (by norm_num) (by norm_num)
  exact ClosedCutCarrierIdentification.preimage_literal_remainder hQ T.cut.remainder_space
    (closed_cut_cover (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))
    (closed_cut_regular (productWithinHomeomorph N A hf hWN)
      T.complement_closed (T.complement_cover hf) (T.complement_end_trace hf hWN)
      (by norm_num) (by norm_num) (by norm_num)).1

def remainderHomeomorph [Finite A.faces] : T.cut.remainder.space ≃ₜ
    ↥((band (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))ᶜ) :=
  (ClosedCutCarrierIdentification.subspaceHomeomorph T.cut.remainder_subset).trans
    (Homeomorph.setCongr (T.remainder_preimage hf hWN))

theorem remainderHomeomorph_coe [Finite A.faces] (x : T.cut.remainder.space) :
    (((T.remainderHomeomorph hf hWN x :
      ↥((band (productWithinHomeomorph N A hf hWN) (1 / 4) (3 / 4))ᶜ)) : N.space) : E) =
      (x : E) := rfl

private theorem level_closed [Finite A.faces] (s : ℝ) :
    IsClosed (level (productWithinHomeomorph N A hf hWN) s) := by
  letI : CompactSpace A.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space A).isCompact
  have heq : closedBand (productWithinHomeomorph N A hf hWN) s s =
      level (productWithinHomeomorph N A hf hWN) s := by
    apply congrArg (fun U : Set (A.space × unitInterval) =>
      (fun p => (productWithinHomeomorph N A hf hWN p : N.space)) '' U)
    ext p
    change (s ≤ (p.2 : ℝ) ∧ (p.2 : ℝ) ≤ s) ↔ (p.2 : ℝ) = s
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  exact heq ▸ isClosed_closedBand (productWithinHomeomorph N A hf hWN) s s

/-- The finite cut has the actual connectedness needed by the next
surface stage; no group injection is used to manufacture it. -/
theorem remainder_pathConnected_of_nonseparating_core [Finite N.faces] [Finite A.faces]
    (a0 : A.space)
    (hcore : IsPreconnected
      (level (productWithinHomeomorph N A hf hWN) (1 / 2))ᶜ) :
    IsPathConnected T.cut.remainder.space := by
  let e := productWithinHomeomorph N A hf hWN
  letI : CompactSpace A.space :=
    isCompact_iff_compactSpace.mp (isPolyhedron_space A).isCompact
  letI : LocallyPathConnectedSpace N.space :=
    SimplicialComplex.locallyPathConnectedSpace_geometricSpace N
  have hne : ((level e (1 / 2))ᶜ).Nonempty := by
    refine ⟨(e (a0, 0) : N.space), ?_⟩
    change (e (a0, 0) : N.space) ∉ level e (1 / 2)
    rw [mem_level]
    norm_num
  have hp : IsPathConnected (level e (1 / 2))ᶜ :=
    (level_closed hf hWN (1 / 2)).isOpen_compl.isConnected_iff_isPathConnected.mp ⟨hne, hcore⟩
  have hcut := NonseparatingPrismCover.cut_pathConnected_of_core_complement e
    T.complement_closed (T.complement_cover hf) (T.complement_end_trace hf hWN) hp
  letI : PathConnectedSpace ↥((band e (1 / 4) (3 / 4))ᶜ) :=
    isPathConnected_iff_pathConnectedSpace.mp hcut
  letI : PathConnectedSpace T.cut.remainder.space :=
    (T.remainderHomeomorph hf hWN).symm.surjective.pathConnectedSpace
      (T.remainderHomeomorph hf hWN).symm.continuous
  exact isPathConnected_iff_pathConnectedSpace.mpr inferInstance

end Data
end RauzyN4.ActualCurveProductTopology
