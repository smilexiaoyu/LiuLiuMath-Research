import RauzyN4.PlanarMarkedForestReplay
import RauzyN4.PlanarSharedInitialGrid
import RauzyN4.PlanarMeshGlobalSchedule

/-! The marked charts are fixed once. Every grid order has an explicit
target edit plan starting at the same marked patch. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarMarkedGridTarget
open PlanarMesh PlanarSharedInitialGrid PlanarSharedEdgeSubdivision PlanarSharedEdgeSectors
open PlanarGlobalGridForest PlanarCurrentRectanglePorts PlanarMarkedForestReplay PlanarPatchEditChain

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
set_option autoImplicit false

theorem fixed_targets (T : MeshPatch E) [Fintype T.C] (A : SurfaceLevels E)
    (labels : Set (Set E)) (car : T.carrier=A.carrier) (old : ∀ B∈labels,FromCells T B)
    (w : T.C → Fin 4 → E) (hw : ∀c i,w c i∈T.rim c) (wi : ∀c,Function.Injective (w c)) :
    ∃ q : T.C → (ℝ×ℝ) → E, (∀c,IsPLHomeomorphOn (q c) squareDomain (T.X.disk c)) ∧
      ∀m:ℕ,2≤ m → ∃B : ChartGridTarget A q labels m, B.plan.stage 0=initialPatch T w := by
  classical
  let R := initialPatch T w
  letI := R.fI
  choose π q hq hp hcorners using fun c : T.C =>
    BingMarkedSquareCharts.exists_square_chart_with_marked_corners (T.X.chart_pl c) (w c) (hw c) (wi c)
  refine ⟨q,hq,?_⟩
  intro m hm
  have pos : 0< m := by omega
  have finite : R.ports.Finite := (finite_range (fun p : R.I × Bool => R.X.arc p.1 (portParam p.2))).subset
    (fun _ ⟨i,b,h⟩ => ⟨(i,b),h.symm⟩)
  obtain ⟨G,gh,apart⟩ := PlanarGridPorts.choose_patch_grids q (fun c => (hq c).bijOn.injOn) R.ports finite m hm
  let fs := (Finset.univ : Finset T.C).toList
  obtain ⟨keys,leaves,run,nd,count,_,boxes⟩ := full_forest pos G fs (Finset.nodup_toList _)
  have vals : (fs : Multiset T.C)=(Finset.univ : Finset T.C).val := Finset.coe_toList _
  have roots_map : roots fs = (fs : Multiset T.C).map (fun f => (f,squareDomain)) := rfl
  have bag : disks R=(roots fs).map (imageLabel q) := by
    rw [roots_map,Multiset.map_map,vals]
    change census T.X.disk = _
    rw [census_eq]
    apply congrArg (fun a : T.C → Set E => (Finset.univ : Finset T.C).val.map a)
    exact funext fun f => (hq f).image_eq.symm
  have root_legal : ∀z∈roots fs,legal q R z := by
    intro z hz
    rw [roots_map] at hz
    obtain ⟨f,_,rfl⟩ := Multiset.mem_map.mp hz
    have ballot : IsPLBall 2 squareDomain := isPLBall_two_prod
      (isPLBall_Icc (show (0:ℝ)<1 by norm_num)) (isPLBall_Icc (show (0:ℝ)<1 by norm_num))
    refine ⟨ballot.isPolyhedron,Subset.rfl,?_⟩
    change q f '' corners squareDomain ⊆ (initialPatch T w).ports
    rw [show corners squareDomain=fourCorners from rect_corners (show (0:ℝ)≤1 by norm_num)
      (show (0:ℝ)≤1 by norm_num),show q f '' fourCorners=range (w f) from hcorners f,all_ports T w hw]
    exact (subset_iUnion (fun c => range (w c)) f).trans subset_union_right
  have initialPorts : R.ports=used q G R.ports ∅ := by simp [used]
  obtain ⟨Z,C,final⟩ := replay pos q G T.X.disk hq (fun f => (gh f).1) R.ports
    (fun f => (gh f).2) apart run R ∅ bag initialPorts root_legal nd (by simp)
  have preserve : ∀B∈labels,FromCells R B :=
    fun B h => PlanarTargetRectangleStep.refine_labels T (marks T w) (old B h)
  obtain ⟨P,n,first,last,labs⟩ := plan C A ((refine_carrier T (marks T w)).trans car) labels preserve
  have terminal : ∀c:Z.C, ∃ (f:T.C) (i j:Fin m), Z.X.disk c=q f '' (G f).box i j := by
    intro c
    have mem : Z.X.disk c∈disks Z := (disk_mem Z _).mpr ⟨c,rfl⟩
    rw [final] at mem
    obtain ⟨z,hz,eq⟩ := Multiset.mem_map.mp mem
    obtain ⟨f,i,j,ez⟩ := boxes z hz
    subst z
    exact ⟨f,i,j,eq.symm⟩
  have ez : P.stage P.steps=Z := by rw [n]; exact last
  refine ⟨{plan:=P,labels:=labs,grid:=G,edits:=?_,box:=?_},first⟩
  · simpa [fs] using n.trans count
  · rw [ez]
    exact terminal

/-- Reindex chart names without changing the plan or its geometric patch
at any stage. This gives the exact finite index required by Reference. -/
def reindex {F J : Type} [Fintype F] [Fintype J] {A : SurfaceLevels E} {m : ℕ}
    {q : F → (ℝ×ℝ) → E} {labels : Set (Set E)} (B : ChartGridTarget A q labels m) (e : J ≃ F) :
    ChartGridTarget A (q ∘ e) labels m where
  plan := B.plan
  labels := B.labels
  edits := by rw [B.edits,Fintype.card_congr e]
  grid := B.grid ∘ e
  box := by
    intro c
    obtain ⟨f,i,j,eq⟩ := B.box c
    exact ⟨e.symm f,i,j,by simpa [Function.comp_apply] using eq⟩

end RauzyN4.PlanarMarkedGridTarget
