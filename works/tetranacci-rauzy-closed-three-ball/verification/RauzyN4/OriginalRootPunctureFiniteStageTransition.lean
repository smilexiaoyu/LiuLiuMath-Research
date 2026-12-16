import RauzyN4.OriginalRootPunctureUniformStageSmallness

/-! Entire-stage chain maps: discretization after one common subdivision
of the original realization. Boundary squares hold on ALL source chains.
No realization compatibility or coherent directed system is asserted here. -/
noncomputable section
open Set CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap
open DifferentialGeometry.Topology
namespace RauzyN4.PunctureGeometry.UniformStage
set_option autoImplicit false
set_option maxHeartbeats 8000000
variable {r : Fin 12} {x : rootContact r} {n floor : ℕ}
variable (D : StageData r x n floor)

abbrev targetDepth : ℕ := D.coverData.HitDepth

def subdividedR0 (k : ℕ) : HitC0 r x n →ₗ[ℤ]
    (integralSingularChains (Puncture r x)).X 0 :=
  (integralSingularSubdivisionIterate 0 k).comp (hitVertexChainMap r x n)

def subdividedR1 (k : ℕ) : HitC1 r x n →ₗ[ℤ]
    (integralSingularChains (Puncture r x)).X 1 :=
  (integralSingularSubdivisionIterate 1 k).comp (hitEdgeChainMap r x n)

def subdividedR2 (k : ℕ) : HitC2 r x n →ₗ[ℤ]
    (integralSingularChains (Puncture r x)).X 2 :=
  (integralSingularSubdivisionIterate 2 k).comp (hitTriangleFillMap r x n)

theorem subdividedR0_small (k : ℕ) (hk : D.threshold ≤ k) (c : HitC0 r x n) :
    subdividedR0 (r := r) (x := x) (n := n) k c ∈
      integralSingularSmallChains 0 D.coverData.openSet := by
  apply linear_image_mem_from_basis
    (subdividedR0 (r := r) (x := x) (n := n) k)
    (integralSingularSmallChains 0 D.coverData.openSet) _ c
  intro v
  change integralSingularSubdivisionIterate 0 k
    (hitVertexChainMap r x n (Finsupp.single v 1)) ∈ _
  rw [show hitVertexChainMap r x n (Finsupp.single v 1) = hitVertexChainValue v
    from linearCombination_single_one_int _ _]
  exact D.small k hk (.inl v)

theorem subdividedR1_small (k : ℕ) (hk : D.threshold ≤ k) (c : HitC1 r x n) :
    subdividedR1 (r := r) (x := x) (n := n) k c ∈
      integralSingularSmallChains 1 D.coverData.openSet := by
  apply linear_image_mem_from_basis
    (subdividedR1 (r := r) (x := x) (n := n) k)
    (integralSingularSmallChains 1 D.coverData.openSet) _ c
  intro e
  change integralSingularSubdivisionIterate 1 k
    (hitEdgeChainMap r x n (Finsupp.single e 1)) ∈ _
  rw [show hitEdgeChainMap r x n (Finsupp.single e 1) = hitEdgeChainValue e
    from linearCombination_single_one_int _ _]
  exact D.small k hk (.inr (.inl e))

theorem subdividedR2_small (k : ℕ) (hk : D.threshold ≤ k) (c : HitC2 r x n) :
    subdividedR2 (r := r) (x := x) (n := n) k c ∈
      integralSingularSmallChains 2 D.coverData.openSet := by
  apply linear_image_mem_from_basis
    (subdividedR2 (r := r) (x := x) (n := n) k)
    (integralSingularSmallChains 2 D.coverData.openSet) _ c
  intro t
  change integralSingularSubdivisionIterate 2 k
    (hitTriangleFillMap r x n (Finsupp.single t 1)) ∈ _
  rw [show hitTriangleFillMap r x n (Finsupp.single t 1) = hitTriangleFillChain t
    from linearCombination_single_one_int _ _]
  exact D.small k hk (.inr (.inr t))

def transition0 (k : ℕ) : HitC0 r x n →ₗ[ℤ] HitC0 r x (targetDepth D) :=
  D.coverData.vertexChainMap.comp (subdividedR0 k)
def transition1 (k : ℕ) : HitC1 r x n →ₗ[ℤ] HitC1 r x (targetDepth D) :=
  D.coverData.edgeChainMap.comp (subdividedR1 k)
def transition2 (k : ℕ) : HitC2 r x n →ₗ[ℤ] HitC2 r x (targetDepth D) :=
  D.coverData.triangleChainMap.comp (subdividedR2 k)

theorem transition_d1 (k : ℕ) (hk : D.threshold ≤ k) (c : HitC1 r x n) :
    DowkerOne.d1 (HitRelation r x (targetDepth D)) ((transition1 D) k c) =
      (transition0 D) k (DowkerOne.d1 (HitRelation r x n) c) := by
  have hc := (subdividedR1_small D) k hk c
  have hs := SmallCoverBoundary.edge_square_on_small D.coverData
    (subdividedR1 (r := r) (x := x) (n := n) k c) hc
  have hr := LinearMap.congr_fun (hitEdgeChain_boundary r x n) c
  change (integralSingularChains (Puncture r x)).d 1 0
      (hitEdgeChainMap r x n c) =
    hitVertexChainMap r x n (DowkerOne.d1 (HitRelation r x n) c) at hr
  change DowkerOne.d1 (HitRelation r x (targetDepth D))
      (D.coverData.edgeChainMap
        (integralSingularSubdivisionIterate 1 k (hitEdgeChainMap r x n c))) =
    D.coverData.vertexChainMap
      (integralSingularSubdivisionIterate 0 k
        (hitVertexChainMap r x n (DowkerOne.d1 (HitRelation r x n) c)))
  change DowkerOne.d1 (HitRelation r x (targetDepth D))
      (D.coverData.edgeChainMap
        (integralSingularSubdivisionIterate 1 k (hitEdgeChainMap r x n c))) =
    D.coverData.vertexChainMap
      ((integralSingularChains (Puncture r x)).d 1 0
        (integralSingularSubdivisionIterate 1 k (hitEdgeChainMap r x n c))) at hs
  rw [hs, integralSingularSubdivisionIterate_boundary, hr]

theorem transition_d2 (k : ℕ) (hk : D.threshold ≤ k) (c : HitC2 r x n) :
    DowkerOne.d2 (HitRelation r x (targetDepth D)) ((transition2 D) k c) =
      (transition1 D) k (DowkerOne.d2 (HitRelation r x n) c) := by
  have hc := (subdividedR2_small D) k hk c
  have hs := SmallCoverBoundary.triangle_square_on_small D.coverData
    (subdividedR2 (r := r) (x := x) (n := n) k c) hc
  have hr := LinearMap.congr_fun (hitTriangleFillMap_boundary r x n) c
  change (integralSingularChains (Puncture r x)).d 2 1
      (hitTriangleFillMap r x n c) =
    hitEdgeChainMap r x n (DowkerOne.d2 (HitRelation r x n) c) at hr
  change DowkerOne.d2 (HitRelation r x (targetDepth D))
      (D.coverData.triangleChainMap
        (integralSingularSubdivisionIterate 2 k (hitTriangleFillMap r x n c))) =
    D.coverData.edgeChainMap
      (integralSingularSubdivisionIterate 1 k
        (hitEdgeChainMap r x n (DowkerOne.d2 (HitRelation r x n) c)))
  change DowkerOne.d2 (HitRelation r x (targetDepth D))
      (D.coverData.triangleChainMap
        (integralSingularSubdivisionIterate 2 k (hitTriangleFillMap r x n c))) =
    D.coverData.edgeChainMap
      ((integralSingularChains (Puncture r x)).d 2 1
        (integralSingularSubdivisionIterate 2 k (hitTriangleFillMap r x n c))) at hs
  rw [hs, integralSingularSubdivisionIterate_boundary, hr]

def transitionCycles (k : ℕ) (hk : D.threshold ≤ k) :
    HitRelationCycles r x n →ₗ[ℤ] HitRelationCycles r x (targetDepth D) where
  toFun z := ⟨(transition1 D) k z.val, by
    change DowkerOne.d1 (HitRelation r x (targetDepth D)) ((transition1 D) k z.val) = 0
    rw [(transition_d1 D) k hk z.val]
    have hz : DowkerOne.d1 (HitRelation r x n) z.val = 0 := z.property
    rw [hz, map_zero]⟩
  map_add' a b := Subtype.ext (((transition1 D) k).map_add a.val b.val)
  map_smul' a b := Subtype.ext (((transition1 D) k).map_smul a b.val)

def transitionCycleClass (k : ℕ) (hk : D.threshold ≤ k) :
    HitRelationCycles r x n →ₗ[ℤ] hitSimplicialH1 r x (targetDepth D) :=
  (DowkerOne.cycleBoundaries (HitRelation r x (targetDepth D))).mkQ.comp
    ((transitionCycles D) k hk)

theorem transition_kills_source_boundaries (k : ℕ) (hk : D.threshold ≤ k) :
    DowkerOne.cycleBoundaries (HitRelation r x n) ≤
      LinearMap.ker ((transitionCycleClass D) k hk) := by
  intro z hz
  change z.val ∈ LinearMap.range (DowkerOne.d2 (HitRelation r x n)) at hz
  obtain ⟨b, hb⟩ := hz
  change (DowkerOne.cycleBoundaries (HitRelation r x (targetDepth D))).mkQ
    ((transitionCycles D) k hk z) = 0
  apply (Submodule.Quotient.mk_eq_zero
    (DowkerOne.cycleBoundaries (HitRelation r x (targetDepth D)))).mpr
  change (transition1 D) k z.val ∈ LinearMap.range
    (DowkerOne.d2 (HitRelation r x (targetDepth D)))
  exact ⟨(transition2 D) k b,
    ((transition_d2 D) k hk b).trans (congrArg ((transition1 D) k) hb)⟩

def transitionH1 (k : ℕ) (hk : D.threshold ≤ k) :
    hitSimplicialH1 r x n →ₗ[ℤ] hitSimplicialH1 r x (targetDepth D) :=
  (DowkerOne.cycleBoundaries (HitRelation r x n)).liftQ
    ((transitionCycleClass D) k hk) ((transition_kills_source_boundaries D) k hk)

theorem transitionH1_mk (k : ℕ) (hk : D.threshold ≤ k)
    (z : HitRelationCycles r x n) :
    (transitionH1 D) k hk (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk ((transitionCycles D) k hk z) := rfl

def chosenStageData (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    StageData r x n (max n lower) := stageData r x n (max n lower)

def chosenStageDepth (r : Fin 12) (x : rootContact r) (n lower : ℕ) : ℕ :=
  targetDepth (chosenStageData r x n lower)

theorem chosenStageDepth_ge (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    n ≤ chosenStageDepth r x n lower ∧ lower ≤ chosenStageDepth r x n lower := by
  have h := (chosenStageData r x n lower).depth_ge
  change n ≤ 16 * (chosenStageData r x n lower).coverData.depth ∧
    lower ≤ 16 * (chosenStageData r x n lower).coverData.depth
  omega

def chosenStageH1Map (r : Fin 12) (x : rootContact r) (n lower : ℕ) :
    hitSimplicialH1 r x n →ₗ[ℤ]
      hitSimplicialH1 r x (chosenStageDepth r x n lower) :=
  transitionH1 (chosenStageData r x n lower)
    (chosenStageData r x n lower).threshold le_rfl

end RauzyN4.PunctureGeometry.UniformStage
