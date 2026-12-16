import RauzyN4.BingBisectedTerminalCellsGeometry
import DifferentialGeometry.Topology.PiecewiseLinear.PlanarDiskMove

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.BingBisectedTerminalCells
open BingClosedCellSuccessor (BoundaryMatching CellTrace)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

private def side (L : E →L[ℝ] ℝ) (p : E) : Bool → Set E
  | false => L ⁻¹' Iic (L p)
  | true => L ⁻¹' Ici (L p)

private theorem side_neg (L : E →L[ℝ] ℝ) (p : E) :
    (-L) ⁻¹' Iic ((-L) p) = side L p true := by
  ext x
  simp [side]

private theorem cut_ball {W : Set E} (hW : IsHPolytope W)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) {p : E} (hp : p ∈ interior W) (i : Bool) :
    IsPLBall 3 (W ∩ side L p i) := by
  cases i with
  | false => exact isPLBall_lower_cut hW L hL hp
  | true => rw [← side_neg]; exact isPLBall_lower_cut hW (-L) (neg_ne_zero.mpr hL) hp

private theorem cut_front {W : Set E} (hW : IsHPolytope W)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) (p : E) (i : Bool) :
    frontier (W ∩ side L p i) = (frontier W ∩ side L p i) ∪ (W ∩ {x | L x = L p}) := by
  cases i with
  | false => exact frontier_inter_preimage_Iic_of_ne_zero hW.isCompact.isClosed L hL _
  | true => exact frontier_inter_preimage_Ici_of_ne_zero hW.isCompact.isClosed L hL _

private theorem cap_rows {P : Set E} (hP : IsHPolytope P)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) {p : E} (hp : p ∈ interior P)
    {q : Tri → E} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (P ∩ {x | L x = L p}))
    (hqJ : q '' stdSimplexBoundary 2 = frontier P ∩ {x | L x = L p}) (i : Bool) :
    ∃ r : Tri → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (frontier P ∩ side L p i) ∧
      r '' stdSimplexBoundary 2 = frontier P ∩ {x | L x = L p} := by
  cases i with
  | false => exact cap_chart hP L hL hp hq hqJ
  | true =>
    have eq : {x | (-L) x = (-L) p} = {x | L x = L p} := by ext; simp
    have hq' : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (P ∩ {x | (-L) x = (-L) p}) := eq.symm ▸ hq
    have hJ' : q '' stdSimplexBoundary 2 = frontier P ∩ {x | (-L) x = (-L) p} := eq.symm ▸ hqJ
    simpa only [side_neg,eq] using cap_chart hP (-L) (neg_ne_zero.mpr hL) hp hq' hJ'

private theorem cut_disjoint (L : E →L[ℝ] ℝ) (hL : L ≠ 0) (p : E) (W : Set E) :
    Pairwise fun i j => Disjoint (interior (W ∩ side L p i)) (interior (W ∩ side L p j)) := by
  have hLin : L.toLinearMap ≠ 0 := fun h => hL (by ext x; exact LinearMap.congr_fun h x)
  have ho : IsOpenMap L := L.toLinearMap.isOpenMap_of_finiteDimensional (LinearMap.surjective hLin)
  have hd : Disjoint (interior (W ∩ side L p false)) (interior (W ∩ side L p true)) := by
    unfold side
    rw [interior_inter,interior_inter,← ho.preimage_interior_eq_interior_preimage L.continuous,
      ← ho.preimage_interior_eq_interior_preimage L.continuous,interior_Iic,interior_Ici]
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hlo : L x < L p := hx.2
    have hhi : L p < L x := hy.2
    exact hlo.not_gt hhi
  intro i j hij
  cases i <;> cases j
  · exact (hij rfl).elim
  · exact hd
  · exact hd.symm
  · exact (hij rfl).elim

private theorem common_cells_at_height {W : Set E} (hW : IsHPolytope W)
    (L : E →L[ℝ] ℝ) (hL : L ≠ 0) {p : E} (hpW : p ∈ interior W)
    (P Q : Set E) (hP : IsHPolytope P) (hQ : IsHPolytope Q)
    (hPW : P ⊆ interior W) (hQW : Q ⊆ interior W) (hpP : p ∈ interior P) (hpQ : p ∈ interior Q) :
    Nonempty (BoundaryMatching (fun i => W ∩ side L p i) (frontier P) (frontier Q)) := by
  classical
  let C (i : Bool) := W ∩ side L p i
  let Z := {x : E | L x = L p}
  let D := W ∩ Z
  let J (V : Set E) := frontier V ∩ Z
  have hLin : L.toLinearMap ≠ 0 := fun h => hL (by ext x; exact LinearMap.congr_fun h x)
  obtain ⟨e,π,he,hfix,hlevel⟩ := exists_affine_coordinates_of_linear_fiber (n := 2)
    (by simp : Module.finrank ℝ E = 2+1) L.toLinearMap hLin (L p)
  have row (V : Set E) (hV : IsHPolytope V) (h : p ∈ interior V) :=
    affine_section_chart hV L p h e π he hfix hlevel
  obtain ⟨dW,eW,jW⟩ := row W hW hpW
  obtain ⟨dP,eP,jP⟩ := row P hP hpP
  obtain ⟨dQ,eQ,jQ⟩ := row Q hQ hpQ
  let U := interior (e ⁻¹' W)
  have pU : e ⁻¹' P ⊆ U := fun _ hx =>
    preimage_interior_subset_interior_preimage e.continuous_of_finiteDimensional (hPW hx)
  have qU : e ⁻¹' Q ⊆ U := fun _ hx =>
    preimage_interior_subset_interior_preimage e.continuous_of_finiteDimensional (hQW hx)
  obtain ⟨v,hv,vfix,vP⟩ := exists_isPLHomeomorphOn_map_disk_eqOn_compl dP dQ
    isOpen_interior dW.isConnected_interior.isPreconnected pU qU
  have vJ : v '' frontier (e ⁻¹' P) = frontier (e ⁻¹' Q) := by rw [v.image_frontier,vP]
  have vU : v '' U = U := by
    have h := vfix.image_eq_self
    rwa [v.image_compl,compl_inj_iff] at h
  have vW : v '' (e ⁻¹' W) = e ⁻¹' W := by
    rw [← dW.closure_interior (n := 1),v.image_closure,vU]
  have vWr : IsPLHomeomorphOn v (e ⁻¹' W) (e ⁻¹' W) := by
    simpa only [vW] using hv.restrict dW.isPolyhedron (subset_univ (e ⁻¹' W))
  let w := e ∘ v ∘ Function.invFunOn e (e ⁻¹' W)
  have hw : IsPLHomeomorphOn w D D := (eW.symm.trans vWr).trans eW
  have wval {y : Plane} (hy : y ∈ e ⁻¹' W) : w (e y) = e (v y) :=
    congrArg (fun z => e (v z)) (eW.bijOn.invOn_invFunOn.1 hy)
  have wfix : EqOn w id (frontier W ∩ D) := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := jW.symm.subset ⟨hx.1,hx.2.2⟩
    exact (wval ((dW.isPolyhedron.isClosed).frontier_subset hy)).trans (congrArg e (vfix hy.2))
  have wJ : w '' J P = J Q := by
    change w '' (frontier P ∩ {x | L x = L p}) = frontier Q ∩ {x | L x = L p}
    rw [← jP,← jQ]
    calc
      w '' (e '' frontier (e ⁻¹' P)) = (e ∘ v) '' frontier (e ⁻¹' P) := by
        rw [Set.image_image]
        exact Set.image_congr fun y hy => wval (interior_subset (pU (dP.isPolyhedron.isClosed.frontier_subset hy)))
      _ = e '' frontier (e ⁻¹' Q) := by rw [Set.image_comp,vJ]
  have hD : IsPolyhedron D := (dW.of_isPLHomeomorphOn eW).isPolyhedron
  have houter : IsPolyhedron (frontier W) := hW.isPolyhedron_frontier
  obtain ⟨g,hg,gout,gw⟩ := exists_isPLHomeomorphOn_union houter hD houter.isPLHomeomorphOn_id hw
    wfix.symm (show SurjOn id (frontier W ∩ D) (frontier W ∩ D) by intro y hy; exact ⟨y,hy,rfl⟩)
  have gD : g '' D = D := gw.image_eq.trans hw.image_eq
  have subJ : J P ⊆ D := fun x hx =>
    ⟨interior_subset (hPW (hP.isCompact.isClosed.frontier_subset hx.1)),hx.2⟩
  have gJ : g '' J P = J Q := (gw.mono subJ).image_eq.trans wJ
  have front (i) : frontier (C i) = (frontier W ∩ side L p i) ∪ D := cut_front hW L hL p i
  have gfront (i) : IsPLHomeomorphOn g (frontier (C i)) (frontier (C i)) := by
    have sub : frontier (C i) ⊆ frontier W ∪ D := by
      rw [front]; exact union_subset_union_left _ inter_subset_left
    have hs := hg.restrict ((cut_ball hW L hL hpW i).isPLSphere_frontier (n := 2)).isPolyhedron sub
    have himg : g '' frontier (C i) = frontier (C i) := by
      rw [front,Set.image_union,(gout.mono inter_subset_left).image_eq,Set.image_id,gD]
    rwa [himg] at hs
  have cover : (⋃ i, C i) = W := by
    apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    rcases le_total (L x) (L p) with h | h
    · exact mem_iUnion.mpr ⟨false,hx,h⟩
    · exact mem_iUnion.mpr ⟨true,hx,h⟩
  have meet (i j : Bool) (h : i ≠ j) : C i ∩ C j = D := by
    have m : C false ∩ C true = D := by
      ext x
      change ((x ∈ W ∧ L x ≤ L p) ∧ (x ∈ W ∧ L p ≤ L x)) ↔ (x ∈ W ∧ L x = L p)
      exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.1,h.2.ge⟩⟩
    cases i <;> cases j
    · exact (h rfl).elim
    · exact m
    · rwa [inter_comm]
    · exact (h rfl).elim
  have cap (V : Set E) (hV : IsHPolytope V) (hVW : V ⊆ interior W) (hp : p ∈ interior V) (i : Bool) :
      ∃ r : Tri → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (frontier V ∩ C i) ∧
        (frontier V ∩ C i) ∩ frontier (C i) = r '' stdSimplexBoundary 2 ∧
        r '' stdSimplexBoundary 2 = J V := by
    obtain ⟨d,eV,jV⟩ := row V hV hp
    obtain ⟨a,ha⟩ := d
    have hJ : (e ∘ a) '' stdSimplexBoundary 2 = J V := by
      rw [Set.image_comp,ha.image_stdSimplexBoundary (n := 1)]; exact jV
    obtain ⟨r,hr,hrJ⟩ := cap_rows hV L hL hp (ha.trans eV) hJ i
    have hVW' := hV.isCompact.isClosed.frontier_subset.trans hVW
    have cs : frontier V ∩ C i = frontier V ∩ side L p i := by
      ext x
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,interior_subset (hVW' h.1),h.2⟩⟩
    refine ⟨r,cs.symm ▸ hr,?_,hrJ⟩
    rw [cs,front,hrJ]
    ext x
    constructor
    · rintro ⟨⟨hx,_⟩,h⟩
      exact ⟨hx,h.elim (fun h => (h.1.2 (hVW' hx)).elim) (fun h => h.2)⟩
    · rintro ⟨hx,hz⟩
      have hside : x ∈ side L p i := by
        cases i with
        | false => exact hz.le
        | true => exact hz.ge
      exact ⟨⟨hx,hside⟩,Or.inr ⟨interior_subset (hVW' hx),hz⟩⟩
  have outside (V : Set E) (hV : IsHPolytope V) (hVW : V ⊆ interior W) :
      frontier V \ (⋃ i, C i) = ∅ := by
    rw [cover]
    exact sdiff_eq_empty.mpr (hV.isCompact.isClosed.frontier_subset.trans (hVW.trans interior_subset))
  refine ⟨⟨cut_ball hW L hL hpW,cut_disjoint L hL p W,fun _ => g,gfront,?_,
    fun _ _ _ => Set.eqOn_refl _ _,?_,?_,(outside P hP hPW).trans (outside Q hQ hQW).symm⟩⟩
  · intro i
    obtain ⟨r,hr,h₁,h₂⟩ := cap P hP hPW hpP i
    obtain ⟨s,hs,h₃,h₄⟩ := cap Q hQ hQW hpQ i
    exact Or.inr ⟨r,s,hr,hs,h₁,h₃,by rw [h₂,h₄]; exact gJ⟩
  · intro i j h
    rw [meet i j h]; exact gD
  · intro i
    rw [cover]
    exact gout.mono inter_subset_right

/-- The same two closed cells work for all pairs of convex polyhedral
boundaries enclosing p in the window. Both actual traces in each cell are
complete proper disks. The shared planar face carries all moving rims. -/
theorem exists_common_cells_with_window {W : Set E} {p : E} (hW : IsHPolytope W) (hpW : p ∈ interior W) :
    ∃ C : Bool → Set E, (⋃ i, C i) = W ∧ IsPLBall 2 (C false ∩ C true) ∧
      p ∈ C false ∩ C true ∧ ∀ P Q : Set E, IsHPolytope P → IsHPolytope Q →
      P ⊆ interior W → Q ⊆ interior W → p ∈ interior P → p ∈ interior Q →
      Nonempty (BoundaryMatching C (frontier P) (frontier Q)) := by
  let L : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 3)
  have hL : L ≠ 0 := by
    intro h
    have hh := congrArg (fun f : E →L[ℝ] ℝ => f (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))) h
    change (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 = 0 at hh
    simpa [EuclideanSpace.single_apply] using hh
  let C (i : Bool) := W ∩ side L p i
  have face : C false ∩ C true = W ∩ {x | L x = L p} := by
    ext x
    change ((x ∈ W ∧ L x ≤ L p) ∧ (x ∈ W ∧ L p ≤ L x)) ↔ (x ∈ W ∧ L x = L p)
    exact ⟨fun h => ⟨h.1.1,le_antisymm h.1.2 h.2.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.1,h.2.ge⟩⟩
  refine ⟨C,?_,?_,face.symm ▸ ⟨interior_subset hpW,rfl⟩,common_cells_at_height hW L hL hpW⟩
  · apply Subset.antisymm (iUnion_subset fun _ => inter_subset_left)
    intro x hx
    rcases le_total (L x) (L p) with h | h
    · exact mem_iUnion.mpr ⟨false,hx,h⟩
    · exact mem_iUnion.mpr ⟨true,hx,h⟩
  · rw [face]
    exact hW.isPLBall_inter_fiber (by simp : Module.finrank ℝ E = 2+1) L.toLinearMap
      (fun h => hL (by ext x; exact LinearMap.congr_fun h x)) ⟨p,hpW,rfl⟩

theorem exists_common_cells {W : Set E} {p : E} (hW : IsHPolytope W) (hpW : p ∈ interior W) :
    ∃ C : Bool → Set E, ∀ P Q : Set E, IsHPolytope P → IsHPolytope Q →
      P ⊆ interior W → Q ⊆ interior W → p ∈ interior P → p ∈ interior Q →
      Nonempty (BoundaryMatching C (frontier P) (frontier Q)) := by
  obtain ⟨C,_,_,_,hm⟩ := exists_common_cells_with_window hW hpW
  exact ⟨C,hm⟩

end RauzyN4.BingBisectedTerminalCells
