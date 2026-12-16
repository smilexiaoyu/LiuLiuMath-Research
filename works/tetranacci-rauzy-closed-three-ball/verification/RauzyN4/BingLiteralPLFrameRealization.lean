import RauzyN4.R148LiteralFrameRealization
import RauzyN4.BingLocallyFinitePLCellExtension
import DifferentialGeometry.Topology.PiecewiseLinear.PLCellOnBoundary

/-! The original labelled macro skeletons admit a newly constructed PL
realization when their individual actual cells have the certified intrinsic
rims. No shared cell map or ambient map is input. All PL assertions live in
the original Euclidean chart of the stable plane. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingLiteralPLFrameRealization

open R148ActualSphereCompactification R148LiteralFrameRealization
open R148AmbientMacroCover R148LiteralMacroVertexOracle
open BingLocallyFinitePLCellExtension

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

abbrev PhysicalSpace := EuclideanSpace ℝ (Fin 3)

def physicalName (k : ℕ) (x : PhysicalSpace) : Set R148LiteralMacroVertexOracle.Address :=
  name k (planeEuclideanHomeomorph.symm x)

def physicalSkeleton (k d : ℕ) : Set PhysicalSpace :=
  planeEuclideanHomeomorph.symm ⁻¹' skeleton k d

def physicalCommon (k : ℕ) (L : Set R148LiteralMacroVertexOracle.Address) : Set PhysicalSpace :=
  planeEuclideanHomeomorph.symm ⁻¹' common k L

def physicalBody (k : ℕ) (s : R148LiteralMacroVertexOracle.Address) : Set PhysicalSpace :=
  planeEuclideanHomeomorph.symm ⁻¹' body k s

/-- This extracts a literal ambient PL simplex chart from an actual
Euclidean IsPLCellOn witness, including its specified whole rim. -/
theorem chart_of_euclidean_cell {d : ℕ} {S B : Set PhysicalSpace}
    (h : IsPLCellOn d S B) :
    ∃ q : (Fin (d+1) → ℝ) → PhysicalSpace,
      IsPLHomeomorphOn q (stdSimplex ℝ (Fin (d+1))) S ∧
      q '' stdSimplexBoundary d = B := by
  obtain ⟨P,r,u,hr,hu,hS,hB⟩ := h
  have hp : IsPolyhedron P := (show IsPLBall d P from ⟨r,hr⟩).isPolyhedron
  have hupu : IsPLHomeomorphOn u P (u '' P) :=
    isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp
      (isPLOn_iff_isPiecewiseAffineOn.mp hu.isPLOn) hu.injOn.bijOn_image
  refine ⟨u ∘ r,?_,?_⟩
  · rw [hS]
    exact hr.trans hupu
  · rw [image_comp]
    exact hB.symm

/-- Only individual source cells and their intrinsic boundaries are input.
The boundary map to the next tiling is constructed in the theorem below. -/
def IndividualCells (k : ℕ) : Prop :=
  ∀ d, d < 4 → ∀ i : Row d,
    IsPLCellOn d (physicalCommon k i.val)
      (physicalSkeleton k d ∩ physicalCommon k i.val)

theorem physicalSkeleton_closed (k d : ℕ) : IsClosed (physicalSkeleton k d) :=
  (closed_skeleton k d).preimage planeEuclideanHomeomorph.symm.continuous

theorem physicalCommon_locallyFinite (k d : ℕ) :
    LocallyFinite (fun i : Row d => physicalCommon k i.val) :=
  ((locallyFinite_common k).comp_injective
    (Subtype.val_injective : Function.Injective (fun i : Row d => i.val))).preimage_continuous
      planeEuclideanHomeomorph.symm.continuous

theorem physicalSkeleton_zero (k : ℕ) : physicalSkeleton k 0 = ∅ := by
  ext x
  simp [physicalSkeleton,skeleton]

theorem physicalSkeleton_four (k : ℕ) : physicalSkeleton k 4 = univ := by
  apply eq_univ_of_forall
  intro x
  exact rank_lt_four k (planeEuclideanHomeomorph.symm x)

theorem physicalSkeleton_mono (k d : ℕ) :
    physicalSkeleton k d ⊆ physicalSkeleton k (d+1) := by
  intro x hx
  exact Nat.lt_trans hx (Nat.lt_succ_self d)

theorem common_rank_le (k d : ℕ) (i : Row d) {x : PhysicalSpace}
    (hx : x ∈ physicalCommon k i.val) : rank (physicalName k x) ≤ d := by
  have hn : i.val.ncard ≤ (physicalName k x).ncard :=
    Set.ncard_le_ncard hx (name_finite k (planeEuclideanHomeomorph.symm x))
  have hi : 4 - i.val.ncard = d := i.property.2
  unfold rank
  omega

theorem layer_cover (k d : ℕ) (g : FrameGeometry k) :
    physicalSkeleton k (d+1) = physicalSkeleton k d ∪
      ⋃ i : Row d, physicalCommon k i.val := by
  ext x
  constructor
  · intro hx
    by_cases hl : x ∈ physicalSkeleton k d
    · exact Or.inl hl
    · have he : rank (physicalName k x) = d := by
        change rank (physicalName k x) < d+1 at hx
        change ¬ rank (physicalName k x) < d at hl
        omega
      let i : Row d := ⟨physicalName k x,g.occurs (planeEuclideanHomeomorph.symm x),he⟩
      exact Or.inr (mem_iUnion.mpr ⟨i,Subset.rfl⟩)
  · rintro (hx | hx)
    · exact physicalSkeleton_mono k d hx
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Nat.lt_succ_of_le (common_rank_le k d i hi)

theorem distinct_cells_meet_lower (k d : ℕ) (g : FrameGeometry k)
    (i j : Row d) (hne : i ≠ j) :
    physicalCommon k i.val ∩ physicalCommon k j.val ⊆ physicalSkeleton k d := by
  rintro x ⟨hi,hj⟩
  by_contra hn
  have he : rank (physicalName k x) = d := by
    have hle := common_rank_le k d i hi
    change ¬ rank (physicalName k x) < d at hn
    omega
  have ei := g.sameRank d i (planeEuclideanHomeomorph.symm x) he hi
  have ej := g.sameRank d j (planeEuclideanHomeomorph.symm x) he hj
  exact hne (Subtype.ext (ei.symm.trans ej))

private theorem matching_pl_skeleton (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (c3 : IndividualCells 3) (c4 : IndividualCells 4) (m : ℕ) (hm : m ≤ 4) :
    ∃ f : PhysicalSpace → PhysicalSpace,
      IsPLHomeomorphOn f (physicalSkeleton 3 m) (physicalSkeleton 4 m) ∧
      ∀ x ∈ physicalSkeleton 3 m, physicalName 4 (f x) = physicalName 3 x := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,?_,?_⟩
    · rw [physicalSkeleton_zero,physicalSkeleton_zero]
      refine ⟨⟨?_,?_,?_⟩,?_,?_⟩ <;> intro x hx <;> exact hx.elim
    · intro x hx
      rw [physicalSkeleton_zero] at hx
      exact hx.elim
  | succ d ih =>
    have hd : d < 4 := by omega
    obtain ⟨old,hold,oldName⟩ := ih (by omega)
    choose p hp prim using fun i : Row d => chart_of_euclidean_cell (c3 d hd i)
    choose q hq qrim using fun i : Row d => chart_of_euclidean_cell (c4 d hd i)
    have trace (i : Row d) : old '' (physicalSkeleton 3 d ∩ physicalCommon 3 i.val) =
        physicalSkeleton 4 d ∩ physicalCommon 4 i.val := by
      apply Subset.antisymm
      · rintro y ⟨x,hx,rfl⟩
        refine ⟨hold.bijOn.mapsTo hx.1,?_⟩
        change i.val ⊆ physicalName 4 (old x)
        rw [oldName x hx.1]
        exact hx.2
      · rintro y ⟨hy,hcell⟩
        obtain ⟨x,hx,hxy⟩ := hold.bijOn.surjOn hy
        refine ⟨x,⟨hx,?_⟩,hxy⟩
        change i.val ⊆ physicalName 3 x
        rw [← oldName x hx,hxy]
        exact hcell
    have next : ∃ f : PhysicalSpace → PhysicalSpace,
        IsPLHomeomorphOn f (physicalSkeleton 3 (d+1)) (physicalSkeleton 4 (d+1)) ∧
        EqOn f old (physicalSkeleton 3 d) ∧
        ∀ i : Row d, f '' physicalCommon 3 i.val = physicalCommon 4 i.val := by
      cases d with
      | zero =>
        have dis3 : Pairwise fun i j : Row 0 =>
            Disjoint (physicalCommon 3 i.val) (physicalCommon 3 j.val) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          intro x hx hy
          have h := distinct_cells_meet_lower 3 0 g3 i j hij ⟨hx,hy⟩
          rw [physicalSkeleton_zero] at h
          exact h
        have dis4 : Pairwise fun i j : Row 0 =>
            Disjoint (physicalCommon 4 i.val) (physicalCommon 4 j.val) := by
          intro i j hij
          apply Set.disjoint_left.mpr
          intro x hx hy
          have h := distinct_cells_meet_lower 4 0 g4 i j hij ⟨hx,hy⟩
          rw [physicalSkeleton_zero] at h
          exact h
        obtain ⟨f,hf,hcell⟩ := extend_disjoint_cells p q hp hq
          (physicalCommon_locallyFinite 3 0) (physicalCommon_locallyFinite 4 0) dis3 dis4
        refine ⟨f,?_,?_,hcell⟩
        · simpa only [layer_cover 3 0 g3,layer_cover 4 0 g4,physicalSkeleton_zero,
            empty_union] using hf
        · intro x hx
          rw [physicalSkeleton_zero] at hx
          exact hx.elim
      | succ n =>
        obtain ⟨f,hf,hbase,hcell⟩ := extend_positive_layer
          (physicalSkeleton_closed 3 (n+1)) (physicalSkeleton_closed 4 (n+1))
          p q hp hq prim qrim (physicalCommon_locallyFinite 3 (n+1))
          (physicalCommon_locallyFinite 4 (n+1))
          (distinct_cells_meet_lower 3 (n+1) g3) (distinct_cells_meet_lower 4 (n+1) g4)
          hold trace
        refine ⟨f,?_,hbase,hcell⟩
        simpa only [layer_cover 3 (n+1) g3,layer_cover 4 (n+1) g4] using hf
    obtain ⟨f,hf,hbase,hcell⟩ := next
    refine ⟨f,hf,?_⟩
    intro x hx
    by_cases hxold : x ∈ physicalSkeleton 3 d
    · rw [hbase hxold]
      exact oldName x hxold
    · have rsource : rank (physicalName 3 x) = d := by
        change rank (physicalName 3 x) < d+1 at hx
        change ¬ rank (physicalName 3 x) < d at hxold
        omega
      let i : Row d := ⟨physicalName 3 x,⟨planeEuclideanHomeomorph.symm x,rfl⟩,rsource⟩
      have hxi : x ∈ physicalCommon 3 i.val := Subset.rfl
      have hyi : f x ∈ physicalCommon 4 i.val := (hcell i).subset ⟨x,hxi,rfl⟩
      have hyold : f x ∉ physicalSkeleton 4 d := by
        intro hy
        obtain ⟨z,hz,hzy⟩ := hold.bijOn.surjOn hy
        have hzx : z=x := hf.bijOn.injOn (physicalSkeleton_mono 3 d hz) hx
          ((hbase hz).trans hzy)
        exact hxold (hzx ▸ hz)
      have rtarget : rank (physicalName 4 (f x)) = d := by
        have hy := hf.bijOn.mapsTo hx
        change rank (physicalName 4 (f x)) < d+1 at hy
        change ¬ rank (physicalName 4 (f x)) < d at hyold
        omega
      exact g4.sameRank d i (planeEuclideanHomeomorph.symm (f x)) rtarget hyi

/-- The initial 3-to-4 realization is built afresh by PL extensions.
The conclusion is locally PL in both directions in the fixed vendor sense. -/
theorem exists_initial_pl_realization (g3 : FrameGeometry 3) (g4 : FrameGeometry 4)
    (c3 : IndividualCells 3) (c4 : IndividualCells 4) :
    ∃ g : PhysicalSpace ≃ₜ PhysicalSpace, IsPLHomeomorphOn g univ univ ∧
      (∀ x, physicalName 4 (g x) = physicalName 3 x) ∧
      (∀ L : Set R148LiteralMacroVertexOracle.Address,
        g '' physicalCommon 3 L = physicalCommon 4 L) ∧
      ∀ s : R148LiteralMacroVertexOracle.Address, g '' physicalBody 3 s = physicalBody 4 s := by
  obtain ⟨f,hf,hname⟩ := matching_pl_skeleton g3 g4 c3 c4 4 (by decide)
  simp only [physicalSkeleton_four] at hf hname
  let g : PhysicalSpace ≃ₜ PhysicalSpace := {
    toFun := f
    invFun := Function.invFunOn f univ
    left_inv := fun x => hf.bijOn.invOn_invFunOn.1 (mem_univ x)
    right_inv := fun y => hf.bijOn.invOn_invFunOn.2 (mem_univ y)
    continuous_toFun := continuousOn_univ.mp hf.isPiecewiseAffineOn.continuousOn
    continuous_invFun := continuousOn_univ.mp
      hf.isPiecewiseAffineOn_invFunOn.continuousOn }
  have hn (x : PhysicalSpace) : physicalName 4 (g x) = physicalName 3 x := hname x (mem_univ x)
  have commonImage (L : Set R148LiteralMacroVertexOracle.Address) :
      g '' physicalCommon 3 L = physicalCommon 4 L := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩
      change L ⊆ physicalName 4 (g x)
      rw [hn]
      exact hx
    · intro hy
      refine ⟨g.symm y,?_,g.apply_symm_apply y⟩
      change L ⊆ physicalName 3 (g.symm y)
      rw [← hn,g.apply_symm_apply]
      exact hy
  refine ⟨g,hf,hn,commonImage,?_⟩
  intro s
  have eqn (k : ℕ) : physicalCommon k {s} = physicalBody k s := by
    ext x
    exact Set.singleton_subset_iff
  simpa only [eqn] using commonImage {s}

end RauzyN4.BingLiteralPLFrameRealization
