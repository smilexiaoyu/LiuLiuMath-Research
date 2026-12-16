import RauzyN4.OriginalGridBoundary

noncomputable section
open Classical Set Topology
open scoped ContinuousMap
namespace RauzyN4.OriginalGridRelators
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen
open ActualPathGrid ControlledGridGoal ControlledEdgeGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal KernelGridGoal OriginalKernelGrid OriginalGridBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Only endpoint equality is used; no arbitrary basepoint isomorphism. -/
def idTransport {X : Type} [TopologicalSpace X] {x y : X} (h : x = y) :
    FundamentalGroup X x →* FundamentalGroup X y :=
  FundamentalGroup.mapOfEq (ContinuousMap.id X) h

theorem idTransport_loop {X : Type} [TopologicalSpace X] {x y : X}
    (h : x = y) (p : Path x x) :
    idTransport h (Path.Homotopic.Quotient.mk p) =
      Path.Homotopic.Quotient.mk (p.cast h.symm h.symm) := by
  rw [idTransport, FundamentalGroup.mapOfEq_apply]
  rfl

theorem idTransport_refl {X : Type} [TopologicalSpace X] (x : X)
    (z : FundamentalGroup X x) : idTransport (rfl : x = x) z = z := by
  induction z using Path.Homotopic.Quotient.ind with
  | mk p =>
    rw [idTransport_loop]
    exact congrArg Path.Homotopic.Quotient.mk (by ext t; rfl)

theorem idTransport_mem_kernel {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (j : C(X,Y)) {x y : X} (h : x = y) (z : FundamentalGroup X x)
    (hz : z ∈ (FundamentalGroup.map j x).ker) :
    idTransport h z ∈ (FundamentalGroup.map j y).ker := by
  subst y
  rw [idTransport_refl]
  exact hz

variable {inside : Bool} {O : Set Space3}
variable {a : ↥(openSide inside ∩ O)} {p : Path a a}
variable (H : (p.map (localInclusion inside O).continuous).Homotopy
  (Path.refl (localInclusion inside O a)))
variable {n : ℕ} {ε : ℝ} (R : Replacement H n ε)

/-- Each face word consists of actual grid paths and the canonical grid
anchor path, then the literal equality of the initial vertex with a. -/
def faceRelator (ij : Fin n × Fin n) : FundamentalGroup ↥(openSide inside ∩ O) a :=
  idTransport (left_point H R 0)
    (word ((actualGrid H R).anchors ij.1.castSucc ij.2.castSucc)
      ((actualGrid H R).face ij.1 ij.2)
      ((actualGrid H R).anchors ij.1.castSucc ij.2.castSucc))

theorem original_class_mem_face_normalClosure (hn : 0 < n) :
    (Path.Homotopic.Quotient.mk p : FundamentalGroup ↥(openSide inside ∩ O) a) ∈
      Subgroup.normalClosure (Set.range (faceRelator H R)) := by
  let N := Subgroup.normalClosure (Set.range (faceRelator H R))
  let T := idTransport (left_point H R 0)
  have h := ActualGridNormalGeneration.outer_mem_normal (actualGrid H R) (N.comap T)
    (fun i j => Subgroup.subset_normalClosure (Set.mem_range_self (i,j)))
  change T (Path.Homotopic.Quotient.mk (actualGrid H R).outer) ∈ N at h
  rw [show T (Path.Homotopic.Quotient.mk (actualGrid H R).outer) =
      Path.Homotopic.Quotient.mk p from
        (idTransport_loop _ _).trans (outer_original_class H R hn)] at h
  exact h

theorem bottom_in_cell (hn : 0 < n) (i j : Fin n) (t : unitInterval) :
    parameterEdge (Sum.inl (i,j.castSucc) : Edges n) t ∈ cell n i j := by
  change Set.Icc.convexComb (standardTime n i.castSucc) (standardTime n i.succ) t ∈
      Icc (standardTime n i.castSucc) (standardTime n i.succ) ∧
    standardTime n j.castSucc ∈ Icc (standardTime n j.castSucc) (standardTime n j.succ)
  exact ⟨⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn i) t,
    Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn i) t⟩,
    le_rfl, standardTime_castSucc_le_succ hn j⟩

theorem top_in_cell (hn : 0 < n) (i j : Fin n) (t : unitInterval) :
    parameterEdge (Sum.inl (i,j.succ) : Edges n) t ∈ cell n i j := by
  exact ⟨⟨Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn i) t,
    Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn i) t⟩,
    standardTime_castSucc_le_succ hn j, le_rfl⟩

theorem left_in_cell (hn : 0 < n) (i j : Fin n) (t : unitInterval) :
    parameterEdge (Sum.inr (i.castSucc,j) : Edges n) t ∈ cell n i j := by
  exact ⟨⟨le_rfl, standardTime_castSucc_le_succ hn i⟩,
    Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn j) t,
    Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn j) t⟩

theorem right_in_cell (hn : 0 < n) (i j : Fin n) (t : unitInterval) :
    parameterEdge (Sum.inr (i.succ,j) : Edges n) t ∈ cell n i j := by
  exact ⟨⟨standardTime_castSucc_le_succ hn i, le_rfl⟩,
    Set.Icc.le_convexComb (standardTime_castSucc_le_succ hn j) t,
    Set.Icc.convexComb_le (standardTime_castSucc_le_succ hn j) t⟩

/-- Every value of the WHOLE small face loop lies within 2ε of its original
closed-side corner. It is not merely a bound on its four vertices. -/
theorem face_small (hn : 0 < n)
    (hc : ∀ (i j : Fin n) (z : ParameterSquare), z ∈ cell n i j →
      dist (kernelSquare H z : Space3)
        (kernelSquare H (position (i.castSucc,j.castSucc)) : Space3) < ε)
    (i j : Fin n) (t : unitInterval) :
    dist ((actualGrid H R).face i j t : Space3)
      (kernelSquare H (position (i.castSucc,j.castSucc)) : Space3) < ε + ε := by
  have hedge (e : Edges n) (τ : unitInterval) (he : parameterEdge e τ ∈ cell n i j) :
      dist (R.edge e τ : Space3)
        (kernelSquare H (position (i.castSucc,j.castSucc)) : Space3) < ε + ε := by
    exact (dist_triangle _ (kernelSquare H (parameterEdge e τ) : Space3) _).trans_lt
      (add_lt_add (R.edge_close e τ) (hc i j _ he))
  simp only [Grid.face, Path.trans_apply, Path.symm_apply, Function.comp_apply]
  split_ifs
  · exact hedge (.inl (i,j.castSucc)) _ (bottom_in_cell hn i j _)
  · exact hedge (.inr (i.succ,j)) _ (right_in_cell hn i j _)
  · exact hedge (.inl (i,j.succ)) _ (top_in_cell hn i j _)
  · exact hedge (.inr (i.castSucc,j)) _ (left_in_cell hn i j _)

/-- The group element retains the actual face loop at the original anchor. -/
theorem faceRelator_mem_kernel (ij : Fin n × Fin n)
    (hnull : (((actualGrid H R).face ij.1 ij.2).map (localInclusion inside O).continuous).Homotopic
      (Path.refl (localInclusion inside O ((actualGrid H R).point ij.1.castSucc ij.2.castSucc)))) :
    faceRelator H R ij ∈ localKernel inside O a := by
  apply idTransport_mem_kernel (localInclusion inside O) (left_point H R 0)
  change FundamentalGroup.map (localInclusion inside O) ((actualGrid H R).point 0 0)
    (word ((actualGrid H R).anchors ij.1.castSucc ij.2.castSucc)
      ((actualGrid H R).face ij.1 ij.2)
      ((actualGrid H R).anchors ij.1.castSucc ij.2.castSucc)) = 1
  change FundamentalGroup.map (localInclusion inside O) ((actualGrid H R).point 0 0)
    (fundamentalGroupChangeBasepoint ((actualGrid H R).anchors ij.1.castSucc ij.2.castSucc)
      (Path.Homotopic.Quotient.mk ((actualGrid H R).face ij.1 ij.2))) = 1
  rw [← fundamentalGroupChangeBasepoint_map]
  have hz : FundamentalGroup.map (localInclusion inside O)
      ((actualGrid H R).point ij.1.castSucc ij.2.castSucc)
      (Path.Homotopic.Quotient.mk ((actualGrid H R).face ij.1 ij.2)) = 1 :=
    Path.Homotopic.Quotient.eq.mpr hnull
  rw [hz, map_one]

end RauzyN4.OriginalGridRelators
