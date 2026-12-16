import RauzyN4.ActualGridNormalGeneration

noncomputable section
open Classical Set Topology
open scoped ContinuousMap
namespace RauzyN4.OriginalGridBoundary
open DifferentialGeometry.Topology.VanKampen
open ActualPathGrid ControlledGridGoal ControlledEdgeGoal
open R148ActualEuclideanBoundarySphere SameKernelHomotopyGoal
open SameKernelCommutatorGoal KernelGridGoal OriginalKernelGrid
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false

/-- Values of dependent concatenations agree when all vertices and all
parameterized edges agree. No embedded-graph lifting assertion is used. -/
theorem concat_values {X : Type} [TopologicalSpace X] (n : ℕ)
    (x y : Fin (n+1) → X)
    (P : ∀ i : Fin n, Path (x i.castSucc) (x i.succ))
    (Q : ∀ i : Fin n, Path (y i.castSucc) (y i.succ))
    (hv : ∀ i, x i = y i) (he : ∀ i t, P i t = Q i t) :
    ∀ t, Path.concat x P t = Path.concat y Q t := by
  have hxy : x = y := funext hv
  subst y
  have hPQ : P = Q := funext fun i => Path.ext (funext (he i))
  rw [hPQ]
  exact fun _ => rfl

variable {inside : Bool} {O : Set Space3}
variable {a : ↥(openSide inside ∩ O)} {p : Path a a}
variable (H : (p.map (localInclusion inside O).continuous).Homotopy
  (Path.refl (localInclusion inside O a)))

abbrev Replacement (n : ℕ) (ε : ℝ) :=
  EdgeReplacement (openSide inside ∩ O)
    (fun v : Vertices n => (kernelSquare H (position v) : Space3))
    edgeSource edgeTarget
    (fun e => (parameterEdge e).map (ambientSquare inside O (kernelSquare H)).continuous)
    (boundaryVertices n) (boundaryEdges n) ε

variable {n : ℕ} {ε : ℝ} (R : Replacement H n ε)

def actualGrid : Grid (X := ↥(openSide inside ∩ O)) n n where
  point i j := R.vertex (i,j)
  horizontal i j := R.edge (.inl (i,j))
  vertical i j := R.edge (.inr (i,j))

theorem bottom_point (i : Fin (n+1)) :
    (actualGrid H R).point i 0 = p (standardTime n i) := by
  apply Subtype.ext
  change (R.vertex (i,0) : Space3) = _
  rw [R.vertex_fixed (i,0) (by simp [boundaryVertices])]
  change (H (standardTime n 0, standardTime n i) : Space3) = _
  rw [standardTime_zero]
  exact congrArg Subtype.val (H.map_zero_left _)

theorem top_point (hn : 0 < n) (i : Fin (n+1)) :
    (actualGrid H R).point i (Fin.last n) = a := by
  apply Subtype.ext
  change (R.vertex (i,Fin.last n) : Space3) = _
  rw [R.vertex_fixed (i,Fin.last n) (by simp [boundaryVertices])]
  change (H (standardTime n (Fin.last n), standardTime n i) : Space3) = _
  rw [standardTime_last hn]
  exact congrArg Subtype.val (H.map_one_left _)

theorem left_point (j : Fin (n+1)) : (actualGrid H R).point 0 j = a := by
  apply Subtype.ext
  change (R.vertex (0,j) : Space3) = _
  rw [R.vertex_fixed (0,j) (by simp [boundaryVertices])]
  change (H (standardTime n j, standardTime n 0) : Space3) = _
  rw [standardTime_zero, H.source]
  rfl

theorem right_point (hn : 0 < n) (j : Fin (n+1)) :
    (actualGrid H R).point (Fin.last n) j = a := by
  apply Subtype.ext
  change (R.vertex (Fin.last n,j) : Space3) = _
  rw [R.vertex_fixed (Fin.last n,j) (by simp [boundaryVertices])]
  change (H (standardTime n j, standardTime n (Fin.last n)) : Space3) = _
  rw [standardTime_last hn, H.target]
  rfl

theorem bottom_edge (i : Fin n) (t : unitInterval) :
    (actualGrid H R).horizontal i 0 t = standardSubpath p i t := by
  apply Subtype.ext
  change (R.edge (.inl (i,0)) t : Space3) = _
  rw [R.edge_fixed (.inl (i,0)) (by simp [boundaryEdges]) t]
  change (H (standardTime n 0, Set.Icc.convexComb (standardTime n i.castSucc)
    (standardTime n i.succ) t) : Space3) = _
  rw [standardTime_zero]
  exact congrArg Subtype.val (H.map_zero_left _)

theorem top_edge (hn : 0 < n) (i : Fin n) (t : unitInterval) :
    (actualGrid H R).horizontal i (Fin.last n) t = a := by
  apply Subtype.ext
  change (R.edge (.inl (i,Fin.last n)) t : Space3) = _
  rw [R.edge_fixed (.inl (i,Fin.last n)) (by simp [boundaryEdges]) t]
  change (H (standardTime n (Fin.last n), Set.Icc.convexComb
    (standardTime n i.castSucc) (standardTime n i.succ) t) : Space3) = _
  rw [standardTime_last hn]
  exact congrArg Subtype.val (H.map_one_left _)

theorem left_edge (j : Fin n) (t : unitInterval) :
    (actualGrid H R).vertical 0 j t = a := by
  apply Subtype.ext
  change (R.edge (.inr (0,j)) t : Space3) = _
  rw [R.edge_fixed (.inr (0,j)) (by simp [boundaryEdges]) t]
  change (H (Set.Icc.convexComb (standardTime n j.castSucc)
    (standardTime n j.succ) t, standardTime n 0) : Space3) = _
  rw [standardTime_zero, H.source]
  rfl

theorem right_edge (hn : 0 < n) (j : Fin n) (t : unitInterval) :
    (actualGrid H R).vertical (Fin.last n) j t = a := by
  apply Subtype.ext
  change (R.edge (.inr (Fin.last n,j)) t : Space3) = _
  rw [R.edge_fixed (.inr (Fin.last n,j)) (by simp [boundaryEdges]) t]
  change (H (Set.Icc.convexComb (standardTime n j.castSucc)
    (standardTime n j.succ) t, standardTime n (Fin.last n)) : Space3) = _
  rw [standardTime_last hn, H.target]
  rfl

theorem bottom_values (hn : 0 < n) (t : unitInterval) :
    (actualGrid H R).row 0 t = standardConcat p hn t := by
  exact concat_values n _ _ _ _ (bottom_point H R) (bottom_edge H R) t

theorem top_values (hn : 0 < n) (t : unitInterval) :
    (actualGrid H R).row (Fin.last n) t = a := by
  have h := concat_values n _ (fun _ => a) _ (fun _ => Path.refl a)
    (top_point H R hn) (top_edge H R hn) t
  simpa only [Grid.row, Grid.column, Path.concat_refl, Path.refl_apply] using h

theorem left_values (t : unitInterval) : (actualGrid H R).column 0 t = a := by
  have h := concat_values n _ (fun _ => a) _ (fun _ => Path.refl a)
    (left_point H R) (left_edge H R) t
  simpa only [Grid.row, Grid.column, Path.concat_refl, Path.refl_apply] using h

theorem right_values (hn : 0 < n) (t : unitInterval) :
    (actualGrid H R).column (Fin.last n) t = a := by
  have h := concat_values n _ (fun _ => a) _ (fun _ => Path.refl a)
    (right_point H R hn) (right_edge H R hn) t
  simpa only [Grid.row, Grid.column, Path.concat_refl, Path.refl_apply] using h

/-- After the ORIGINAL endpoint identification, the whole outer grid loop
is exactly the original loop CLASS, not merely a homology class. -/
theorem outer_original_class (hn : 0 < n) :
    (Path.Homotopic.Quotient.mk ((actualGrid H R).outer.cast
      (left_point H R 0).symm (left_point H R 0).symm) :
        FundamentalGroup ↥(openSide inside ∩ O) a) = Path.Homotopic.Quotient.mk p := by
  let q := (standardConcat p hn).trans ((Path.refl a).trans
    ((Path.refl a).symm.trans (Path.refl a).symm))
  have he : (actualGrid H R).outer.cast
      (left_point H R 0).symm (left_point H R 0).symm = q := by
    apply Path.ext
    funext t
    change (actualGrid H R).outer t = q t
    simp only [Grid.outer, q, Path.trans_apply, Path.symm_apply,
      Path.refl_apply, Function.comp_apply, bottom_values H R hn,
      top_values H R hn, left_values H R, right_values H R hn]
  have hs : (Path.refl a).symm = Path.refl a := by ext t; rfl
  rw [he]
  simp only [q, hs, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  exact standardConcat_quotient_eq p hn

end RauzyN4.OriginalGridBoundary
