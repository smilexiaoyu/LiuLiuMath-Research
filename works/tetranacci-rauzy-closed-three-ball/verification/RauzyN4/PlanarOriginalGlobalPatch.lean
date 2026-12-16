import RauzyN4.PlanarOriginalWallRegions
import RauzyN4.BingActualInitialPLRealization
import DifferentialGeometry.Topology.PiecewiseLinear.PLBallSphere
import DifferentialGeometry.Topology.PiecewiseLinear.CirclePair

/-! Complete address sets serve as shared edge IDs across absolute
central roots and across different stopping depths. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGlobalPatch
open R148ActualSphereCompactification R148LiteralFrameRealization BingLiteralPLFrameRealization
open BingActualInitialPLRealization BingFrameGeometryFromIntrinsicCells R148AmbientCellAttachment
open PlanarMesh PlanarOriginalWallLevels PlanarOriginalWallRegions BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option maxHeartbeats 5000000

abbrev body {d : ℕ} (i : Row d) := physicalCommon 3 i.val
abbrev skel (d : ℕ) := physicalSkeleton 3 d

private theorem row_nonempty {d : ℕ} (i : Row d) : (body i).Nonempty := by
  obtain ⟨x,hx⟩ := i.property.1
  refine ⟨planeEuclideanHomeomorph x,?_⟩
  change i.val ⊆ name 3 (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph x))
  rw [Homeomorph.symm_apply_apply,hx]

private theorem singleton_row (i : Row 0) : (body i).Subsingleton := by
  let h := (physicalRowHomeomorph 3 0 i).trans (sourceGeometry.chart 0 (by decide) i).symm
  intro x hx y hy
  exact congrArg Subtype.val (h.injective
    (Subsingleton.elim (h ⟨x,hx⟩) (h ⟨y,hy⟩)))

theorem disk_data (i : Row 2) : ∃ q : (Fin 3 → ℝ) → E3,
    IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (body i) ∧
      q '' stdSimplexBoundary 2 = skel 2 ∩ body i :=
  chart_of_euclidean_cell (source_cells 2 (by decide) i)

theorem interval_data (i : Row 1) : ∃ a : ℝ → E3,
    IsPLHomeomorphOn a (Icc 0 1) (body i) ∧ skel 1 ∩ body i = {a 0,a 1} := by
  obtain ⟨q,hq,rim⟩ := chart_of_euclidean_cell (source_cells 1 (by decide) i)
  let L := AffineMap.lineMap (k := ℝ) (![1,0] : Fin 2 → ℝ) ![0,1]
  have hL : IsPLHomeomorphOn L (Icc 0 1) (stdSimplex ℝ (Fin 2)) := by
    have hL0 : ∀ t : ℝ, L t 0 = 1 - t := by
      intro t
      simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      simp
      ring
    have hL1 : ∀ t : ℝ, L t 1 = t := by
      intro t
      simp only [L, AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      simp
    have hLbij : BijOn L (Icc 0 1) (stdSimplex ℝ (Fin 2)) := by
      refine ⟨fun t ht => ⟨fun i => ?_, ?_⟩, fun s _ t _ hst => ?_, fun x hx => ?_⟩
      · fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, hL0]
          linarith [ht.2]
        · simp only [Fin.mk_one, Fin.isValue, hL1]
          exact ht.1
      · rw [Fin.sum_univ_two, hL0, hL1]
        ring
      · have := congrFun hst 1
        rwa [hL1, hL1] at this
      · refine ⟨x 1, ⟨hx.1 1, ?_⟩, ?_⟩
        · have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
          linarith [hx.1 0]
        · funext j
          fin_cases j
          · simp only [Fin.zero_eta, Fin.isValue, hL0]
            have hsum : x 0 + x 1 = 1 := by simpa [Fin.sum_univ_two] using hx.2
            linarith
          · simp only [Fin.mk_one, Fin.isValue, hL1]
    exact isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine L isOpen_univ).mono_of_isPolyhedron
        isHPolytope_Icc.isPolyhedron (subset_univ _)) hLbij
  refine ⟨q ∘ L,hL.trans hq,?_⟩
  rw [←rim,stdSimplexBoundary_one_eq_pair,image_pair]
  simp only [Function.comp_apply,L,AffineMap.lineMap_apply_zero,AffineMap.lineMap_apply_one]

private theorem zero_set_finite {S : Set E3} (cs : IsCompact S) : (skel 1 ∩ S).Finite := by
  classical
  let J := {i : Row 0 | (body i ∩ S).Nonempty}
  have jf : J.Finite := (physicalCommon_locallyFinite 3 0).finite_nonempty_inter_compact cs
  have U := jf.biUnion (fun i _ => (singleton_row i).finite)
  apply U.subset
  intro x hx
  have h0 : rank (physicalName 3 x) = 0 := by
    have h : rank (physicalName 3 x) < 1 := hx.1
    omega
  let i : Row 0 := ⟨physicalName 3 x,⟨_,rfl⟩,h0⟩
  have xi : x ∈ body i := Subset.rfl
  exact mem_iUnion₂.mpr ⟨i,⟨x,xi,hx.2⟩,xi⟩

/-- Every point on a disk rim is covered by an incident whole rank-one
edge. A rank-zero point missing all such edges would be isolated on
a PL circle, because the exceptional point set on the disk is finite. -/
theorem rim_by_whole_edges (f : Row 2) :
    skel 2 ∩ body f = ⋃ i : {i : Row 1 // f.val ⊆ i.val}, body i.val := by
  classical
  obtain ⟨q,hq,rim⟩ := disk_data f
  let S := skel 2 ∩ body f
  let U := ⋃ i : {i : Row 1 // f.val ⊆ i.val}, body i.val
  let Z := skel 1 ∩ body f
  have zf : Z.Finite := zero_set_finite (show IsPLBall 2 (body f) from ⟨q,hq⟩).isPolyhedron.isCompact
  have cu : IsClosed U := ((physicalCommon_locallyFinite 3 1).comp_injective
    (Subtype.val_injective : Function.Injective (fun i : {i : Row 1 // f.val ⊆ i.val} => i.val))).isClosed_iUnion
      (fun i => (closed_common 3 i.val.val).preimage planeEuclideanHomeomorph.symm.continuous)
  have cover : S ⊆ U ∪ Z := by
    intro x hx
    have low : rank (physicalName 3 x) < 2 := hx.1
    by_cases z : rank (physicalName 3 x) < 1
    · exact Or.inr ⟨z,hx.2⟩
    have one : rank (physicalName 3 x) = 1 := by omega
    let i : Row 1 := ⟨physicalName 3 x,⟨_,rfl⟩,one⟩
    exact Or.inl (mem_iUnion.mpr ⟨⟨i,hx.2⟩,Subset.rfl⟩)
  have cons : IsConnected S := by
    rw [show S = q '' stdSimplexBoundary 2 from rim.symm]
    exact (DifferentialGeometry.Topology.PiecewiseLinear.isConnected_stdSimplexBoundary 0).image q
      (hq.isPiecewiseAffineOn.continuousOn.mono (fun _ hx => hx.1))
  have distinct : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
    let u : Fin 3 → ℝ := Pi.single (0 : Fin 3) (1 : ℝ)
    let v : Fin 3 → ℝ := Pi.single (1 : Fin 3) (1 : ℝ)
    have hu : u ∈ stdSimplexBoundary 2 := ⟨single_mem_stdSimplex ℝ _,2,by simp [u]⟩
    have hv : v ∈ stdSimplexBoundary 2 := ⟨single_mem_stdSimplex ℝ _,2,by simp [v]⟩
    refine ⟨q u,rim.subset ⟨u,hu,rfl⟩,q v,rim.subset ⟨v,hv,rfl⟩,?_⟩
    intro eq
    have bad := congrFun (hq.bijOn.injOn hu.1 hv.1 eq) (0 : Fin 3)
    norm_num [u,v] at bad
  apply Subset.antisymm
  · intro x hx
    by_contra h
    let B := U ∪ (Z \ {x})
    have cb : IsClosed B := cu.union (zf.subset diff_subset).isClosed
    have xb : x ∉ B := by
      rintro (inU | rest)
      · exact h inU
      · exact rest.2 rfl
    have cover' : S ⊆ {x} ∪ B := by
      intro y hy
      by_cases e : y=x
      · exact Or.inl e
      exact Or.inr ((cover hy).imp_right (fun z => ⟨z,e⟩))
    obtain ⟨u,hu,v,hv,uv⟩ := distinct
    have another : (S ∩ B).Nonempty := by
      by_cases eu : u=x
      · exact ⟨v,hv,(cover' hv).resolve_left (fun ev => uv (eu.trans ev.symm))⟩
      · exact ⟨u,hu,(cover' hu).resolve_left eu⟩
    obtain ⟨y,_,ey,yb⟩ := isPreconnected_closed_iff.mp cons.isPreconnected _ _ isClosed_singleton cb
      cover' ⟨x,hx,rfl⟩ another
    exact xb ((show y=x from ey) ▸ yb)
  · apply iUnion_subset
    intro i x hx
    have le := common_rank_le 3 1 i.val hx
    exact ⟨by change rank (physicalName 3 x)<2; omega,i.property.trans hx⟩

abbrev Edge {C : Type} (F : C → Row 2) :=
  {i : Row 1 // ∃ f : C, (F f).val ⊆ i.val}

private theorem edge_finite {C : Type} [Finite C] (F : C → Row 2) : Finite (Edge F) := by
  let K := ⋃ f, body (F f)
  have kc : IsCompact K := isCompact_iUnion fun f => by
    obtain ⟨q,hq,_⟩ := disk_data (F f)
    exact (show IsPLBall 2 (body (F f)) from ⟨q,hq⟩).isPolyhedron.isCompact
  have hit := (physicalCommon_locallyFinite 3 1).finite_nonempty_inter_compact kc
  have fin : {i : Row 1 | ∃ f : C, (F f).val ⊆ i.val}.Finite := by
    apply hit.subset
    rintro i ⟨f,sub⟩
    obtain ⟨x,hx⟩ := row_nonempty i
    exact ⟨x,hx,mem_iUnion.mpr ⟨f,sub.trans hx⟩⟩
  exact fin.to_subtype

/-- A simultaneous physical drawing for any finite selection of
distinct original rank-two rows, even with different central roots. -/
def patch {C : Type} [fc : Finite C] (F : C → Row 2) (inj : Function.Injective F) : MeshPatch E3 := by
  classical
  choose q hq rim using fun c : C => disk_data (F c)
  choose a ha endpoints using fun e : Edge F => interval_data e.val
  let ends (i : Edge F) (b : Bool) := a i (portParam b)
  let inc (c : C) (i : Edge F) := (F c).val ⊆ i.val.val
  let X : FaceDrawing E3 ends inc := {
    vertex := id, vertex_inj := Function.injective_id, side := fun e => body e.val, arc := a, arc_pl := ha,
    port := fun _ _ => rfl, disk := fun c => body (F c), chart := q, chart_pl := hq,
    edge_inter := by
      intro i j ne t ht u hu eq
      have it := (ha i).bijOn.mapsTo ht
      have ju := (ha j).bijOn.mapsTo hu
      have inSk := distinct_cells_meet_lower 3 1 sourceGeometry i.val j.val
        (fun e => ne (Subtype.ext e)) ⟨it,eq.symm ▸ ju⟩
      have endpoint (e : Edge F) (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) (he : a e v ∈ skel 1) :
          ∃ b : Bool, v=portParam b := by
        rcases (endpoints e).subset ⟨he,(ha e).bijOn.mapsTo hv⟩ with zero | one
        · exact ⟨false,(ha e).bijOn.injOn hv (by norm_num : (0:ℝ) ∈ Icc 0 1) zero⟩
        · exact ⟨true,(ha e).bijOn.injOn hv (by norm_num : (1:ℝ) ∈ Icc 0 1) one⟩
      exact ⟨endpoint i t ht inSk,endpoint j u hu (eq ▸ inSk)⟩,
    rim := by
      intro c
      rw [rim c,rim_by_whole_edges]
      ext x
      constructor
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨⟨i.val,⟨c,i.property⟩⟩,i.property⟩,hi⟩
      · intro h
        obtain ⟨i,hi⟩ := mem_iUnion.mp h
        exact mem_iUnion.mpr ⟨⟨i.val.val,i.property⟩,hi⟩,
    disk_inter := by
      intro c b ne x hx
      rw [rim c]
      exact ⟨distinct_cells_meet_lower 3 2 sourceGeometry _ _ (fun e => ne (inj e)) hx,hx.1⟩ }
  exact ⟨E3,Edge F,C,edge_finite F,fc,ends,inc,X,fun i => i.property⟩

theorem patch_carrier {C : Type} [Finite C] (F : C → Row 2) (inj : Function.Injective F) :
    (patch F inj).carrier = ⋃ f, body (F f) := rfl

theorem patch_graph {C : Type} [Finite C] (F : C → Row 2) (inj : Function.Injective F) :
    (patch F inj).graph ⊆ skel 2 := by
  intro x hx
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  have le := common_rank_le 3 1 i.val hi
  change rank (physicalName 3 x)<2
  omega

theorem patch_ports {C : Type} [Finite C] (F : C → Row 2) (inj : Function.Injective F) :
    (patch F inj).ports ⊆ skel 1 := by
  rintro x ⟨i,b,rfl⟩
  let a := (interval_data i.val).choose
  have ends := (interval_data i.val).choose_spec.2
  change a (portParam b) ∈ skel 1
  apply (ends.symm.subset ?_).1
  cases b <;> simp [portParam,a]

end RauzyN4.PlanarOriginalGlobalPatch
