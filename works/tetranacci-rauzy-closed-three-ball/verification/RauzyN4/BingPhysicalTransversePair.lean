import RauzyN4.BingTransversePrismPair
import RauzyN4.BingTransverseFiberBudget
import RauzyN4.BingSharedFacePhysical

noncomputable section
open Set Metric Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPhysicalTransversePair

open BingRadialSuccessor (E)
open BingSharedFacePhysical (ProperCap)
open BingClosedCellSuccessor (CellTrace)
open BingTransversePrismPair
open BingTransverseFiberBudget (fiber bufferedBox)
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3500000

/-- These are restrictions of one move and one inverse on two real
three-cells. The common face cuts each surface in a complete closed arc. -/
structure Sections (S T : Set E) (x y : E) (B : Bool → Set E) (f g : E → E) : Prop where
  balls : ∀ i, IsPLBall 3 (B i)
  separate : Disjoint (interior (B false)) (interior (B true))
  face_disk : IsPLBall 2 (B false ∩ B true)
  old_caps : ∀ i, ProperCap S (B i) (frontier (B i))
  new_caps : ∀ i, ProperCap T (B i) (frontier (B i))
  traces : ∀ i, CellTrace (B i) S T f
  old_seam : IsPLBall 1 (S ∩ (B false ∩ B true))
  new_seam : IsPLBall 1 (T ∩ (B false ∩ B true))
  on_cells : ∀ i, IsPLHomeomorphOn f (B i) (B i) ∧ IsPLHomeomorphOn g (B i) (B i) ∧
    InvOn g f (B i) (B i)
  on_boundaries : ∀ i, IsPLHomeomorphOn f (frontier (B i)) (frontier (B i))
  on_caps : ∀ i, IsPLHomeomorphOn f (S ∩ B i) (T ∩ B i) ∧
    IsPLHomeomorphOn g (T ∩ B i) (S ∩ B i)
  on_face : IsPLHomeomorphOn f (B false ∩ B true) (B false ∩ B true) ∧
    IsPLHomeomorphOn g (B false ∩ B true) (B false ∩ B true)
  on_seams : IsPLHomeomorphOn f (S ∩ (B false ∩ B true)) (T ∩ (B false ∩ B true)) ∧
    IsPLHomeomorphOn g (T ∩ (B false ∩ B true)) (S ∩ (B false ∩ B true))
  marks : x ∈ S ∩ (B false ∩ B true) ∧ y ∈ T ∩ (B false ∩ B true) ∧ f x = y ∧ g y = x

/-- On the full intersection the inverses defined separately from each
closed cell agree pointwise with the one physical inverse. -/
theorem Sections.inverse_agreement {S T : Set E} {x y : E} {B : Bool → Set E} {f g : E → E}
    (p : Sections S T x y B f g) (i : Bool) :
    EqOn (Function.invFunOn f (B i)) g (B false ∩ B true) := by
  intro z hz
  have hc : z ∈ B i := by cases i; exact hz.1; exact hz.2
  obtain ⟨fw,back,inv⟩ := p.on_cells i
  exact fw.bijOn.injOn (fw.bijOn.surjOn.mapsTo_invFunOn hc) (back.bijOn.mapsTo hc)
    ((fw.bijOn.invOn_invFunOn.2 hc).trans (inv.2 hc).symm)

def boxCell (G : Space ≃ₜ E) (i : Bool) (r : ℝ) : Set E :=
  G '' cell i r (1-r) (2+r)

theorem cell_in_box (i : Bool) {r : ℝ} (hr : 0 ≤ r) :
    cell i r (1-r) (2+r) ⊆ bufferedBox r 1 2 := by
  rintro ⟨⟨u,v⟩,t⟩ hx
  refine ⟨mem_closedBall_zero_iff.mpr ?_,hx.2⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
  cases i
  · exact ⟨⟨hx.1.1.1,hx.1.1.2.trans hr⟩,hx.1.2⟩
  · exact ⟨⟨(neg_nonpos.mpr hr).trans hx.1.1.1,hx.1.1.2⟩,hx.1.2⟩

theorem fiber_in_cell (i : Bool) {r : ℝ} (hr : 0 < r) : fiber 1 2 ⊆ cell i r (1-r) (2+r) := by
  rintro ⟨u,z⟩ ⟨hu,hz⟩
  obtain rfl := mem_singleton_iff.mp hu
  exact mark_mem_cell i hr ⟨(sub_le_self _ hr.le).trans hz.1,hz.2.trans (le_add_of_nonneg_right hr.le)⟩

private theorem conjugate {G : Space ≃ₜ E} (hG : IsPLHomeomorphOn G univ univ)
    {X Y : Set Space} (hX : IsPolyhedron X) (hY : IsPolyhedron Y)
    {f : Space → Space} (hf : IsPLHomeomorphOn f X Y) :
    IsPLHomeomorphOn (G ∘ f ∘ G.symm) (G '' X) (G '' Y) :=
  ((hG.restrict hX (subset_univ _)).homeomorph_symm.trans hf).trans (hG.restrict hY (subset_univ _))

private theorem surface_trace {G : Space ≃ₜ E} {S : Set E} {r z : ℝ}
    (loc : ∀ v ∈ bufferedBox r 1 2, G v ∈ S ↔ v ∈ level z)
    {X : Set Space} (hX : X ⊆ bufferedBox r 1 2) :
    S ∩ (G '' X) = G '' (X ∩ level z) := by
  ext p
  constructor
  · rintro ⟨hs,⟨v,hv,rfl⟩⟩
    exact ⟨v,⟨hv,(loc v (hX hv)).mp hs⟩,rfl⟩
  · rintro ⟨v,⟨hv,hz⟩,rfl⟩
    exact ⟨(loc v (hX hv)).mpr hz,mem_image_of_mem _ hv⟩

private theorem physical_cap (G : Space ≃ₜ E) (hG : IsPLHomeomorphOn G univ univ)
    {S : Set E} {r z : ℝ} (hr : 0 < r) (hl : 1-r < z) (hu : z < 2+r)
    (loc : ∀ v ∈ bufferedBox r 1 2, G v ∈ S ↔ v ∈ level z) (i : Bool) :
    let B := boxCell G i r
    ProperCap S B (frontier B) ∧ S ∩ B = G '' disk i r z ∧ S ∩ frontier B = G '' rim i r z := by
  let V := cell i r (1-r) (2+r)
  let B := boxCell G i r
  have secEq : S ∩ B = G '' disk i r z := (surface_trace loc (cell_in_box i hr.le)).trans
    (congrArg (Set.image G) (cell_inter_level i ⟨hl.le,hu.le⟩))
  have fr : frontier B = G '' frontier V := (G.image_frontier V).symm
  have closed : IsClosed B := ((cell_compact i r (1-r) (2+r)).image G.continuous).isClosed
  have proper : (S ∩ B) ∩ frontier B = S ∩ frontier B := by
    ext x
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,closed.frontier_subset h.2⟩,h.2⟩⟩
  have rimEq : S ∩ frontier B = G '' rim i r z := by
    calc
      S ∩ frontier B = (S ∩ B) ∩ frontier B := proper.symm
      _ = G '' (disk i r z ∩ frontier V) := by rw [secEq,fr,image_inter G.injective]
      _ = G '' rim i r z := congrArg (Set.image G) (disk_inter_frontier i hl hu)
  obtain ⟨q,hq,hqB⟩ := disk_chart i hr hl hu
  have ball := disk_ball i hr z
  have chart := hq.trans (hG.restrict ball.isPolyhedron (subset_univ _))
  have cap : ProperCap S B (frontier B) := by
    refine ⟨⟨G ∘ q,secEq.symm ▸ chart,?_⟩,secEq.symm ▸ ball.nonempty.image G,proper⟩
    rw [Set.image_comp,hqB,disk_inter_frontier i hl hu,rimEq]
  exact ⟨cap,secEq,rimEq⟩

/-- A single pair of physical three-cells, with the old and new surfaces
read on the whole cells and on their entire common face. -/
theorem transport_sections (G : Space ≃ₜ E) (hG : IsPLHomeomorphOn G univ univ)
    {S T : Set E} {r : ℝ} (hr : 0 < r)
    (old : ∀ v ∈ bufferedBox r 1 2, G v ∈ S ↔ v ∈ level 1)
    (new : ∀ v ∈ bufferedBox r 1 2, G v ∈ T ↔ v ∈ level 2) :
    ∃ f g : E → E, Sections S T (G (mark 1)) (G (mark 2)) (fun i => boxCell G i r) f g := by
  let l := 1-r
  let u := 2+r
  have h₁ : l < 1 := by dsimp [l]; linarith
  have h₂ : 2 < u := by dsimp [u]; linarith
  have hab : (1:ℝ) < 2 := by norm_num
  have bounds := h₁.trans (hab.trans h₂)
  let B := fun i => boxCell G i r
  have cap₀ := physical_cap G hG hr h₁ (hab.trans h₂) old
  have cap₁ := physical_cap G hG hr (h₁.trans hab) h₂ new
  have meet : B false ∩ B true = G '' face r l u := by
    change G '' cell false r l u ∩ G '' cell true r l u = _
    rw [← image_inter G.injective,cell_inter_cell hr]
  have inTube : face r l u ⊆ bufferedBox r 1 2 := (face_subset_cell false hr).trans (cell_in_box false hr.le)
  have oldSeam : S ∩ (B false ∩ B true) = G '' (face r l u ∩ level 1) := meet ▸ surface_trace old inTube
  have newSeam : T ∩ (B false ∩ B true) = G '' (face r l u ∩ level 2) := meet ▸ surface_trace new inTube
  have srcArc := face_trace_arc (l := l) (u := u) hr (show (1:ℝ) ∈ Icc l u from ⟨h₁.le,(hab.trans h₂).le⟩)
  have dstArc := face_trace_arc (l := l) (u := u) hr (show (2:ℝ) ∈ Icc l u from ⟨(h₁.trans hab).le,h₂.le⟩)
  obtain ⟨F,K,m⟩ := marked_model hr h₁ hab h₂
  let f := G ∘ F ∘ G.symm
  let g := G ∘ K ∘ G.symm
  have cnv := fun i => (cell_ball i hr bounds).isPolyhedron
  have shell (i) : IsPLHomeomorphOn f (frontier (B i)) (frontier (B i)) := by
    change IsPLHomeomorphOn f (frontier (G '' cell i r l u)) (frontier (G '' cell i r l u))
    rw [← G.image_frontier]
    have poly : IsPolyhedron (frontier (cell i r l u)) :=
      ((base_polytope i r).prod (isHPolytope_Icc (a := l) (b := u))).isPolyhedron_frontier
    exact conjugate hG poly poly (cell_boundary_pl (m.cell_pl i))
  have full (i) : IsPLHomeomorphOn f (S ∩ B i) (T ∩ B i) ∧ IsPLHomeomorphOn g (T ∩ B i) (S ∩ B i) := by
    rw [(cap₀ i).2.1,(cap₁ i).2.1]
    exact ⟨conjugate hG (disk_ball i hr 1).isPolyhedron (disk_ball i hr 2).isPolyhedron (m.disk_pl i),
      conjugate hG (disk_ball i hr 2).isPolyhedron (disk_ball i hr 1).isPolyhedron (m.disk_inv_pl i)⟩
  have closedRim (i) (z : ℝ) : IsPolyhedron (rim i r z) := by
    let p := (base_polytope i r).isPolyhedron_frontier
    have h := p.isPLHomeomorphOn_prod_const z
    change IsPolyhedron (frontier (base i r) ×ˢ {z})
    rw [← h.image_eq]
    exact h.isPiecewiseAffineOn.isPolyhedron_image p
  have trace (i) : CellTrace (B i) S T f := by
    have P := (cap₀ i).1
    have Q := (cap₁ i).1
    obtain ⟨q,hq,rq⟩ := P.chart
    obtain ⟨v,hv,rv⟩ := Q.chart
    refine Or.inr ⟨q,v,hq,hv,P.proper.trans rq.symm,Q.proper.trans rv.symm,?_⟩
    rw [rq,rv,(cap₀ i).2.2,(cap₁ i).2.2]
    exact (conjugate hG (closedRim i 1) (closedRim i 2) (m.rim_pl i)).image_eq
  have markIn (z : ℝ) (hz : z ∈ Icc l u) : mark z ∈ face r l u ∩ level z :=
    ⟨(cell_inter_cell hr).subset ⟨mark_mem_cell false hr hz,mark_mem_cell true hr hz⟩,rfl⟩
  refine ⟨f,g,{
    balls := fun i => (cell_ball i hr bounds).of_isPLHomeomorphOn (hG.restrict (cnv i) (subset_univ _))
    separate := ?_
    face_disk := meet.symm ▸ (face_ball hr bounds).of_isPLHomeomorphOn (hG.restrict (face_ball hr bounds).isPolyhedron (subset_univ _))
    old_caps := fun i => (cap₀ i).1
    new_caps := fun i => (cap₁ i).1
    traces := trace
    old_seam := oldSeam.symm ▸ srcArc.of_isPLHomeomorphOn (hG.restrict srcArc.isPolyhedron (subset_univ _))
    new_seam := newSeam.symm ▸ dstArc.of_isPLHomeomorphOn (hG.restrict dstArc.isPolyhedron (subset_univ _))
    on_cells := ?_
    on_boundaries := shell
    on_caps := full
    on_face := ?_
    on_seams := ?_
    marks := ?_ }⟩
  · change Disjoint (interior (G '' cell false r l u)) (interior (G '' cell true r l u))
    rw [← G.image_interior,← G.image_interior]
    exact disjoint_image_of_injective G.injective (cell_interiors_disjoint hr bounds)
  · intro i
    refine ⟨conjugate hG (cnv i) (cnv i) (m.cell_pl i),conjugate hG (cnv i) (cnv i) (m.cell_inv_pl i),?_,?_⟩
    · rintro _ ⟨v,hv,rfl⟩
      simp only [f,g,Function.comp_apply,G.symm_apply_apply,(m.inverse i).1 hv]
    · rintro _ ⟨v,hv,rfl⟩
      simp only [f,g,Function.comp_apply,G.symm_apply_apply,(m.inverse i).2 hv]
  · rw [meet]
    have poly := (face_ball hr bounds).isPolyhedron
    exact ⟨conjugate hG poly poly m.face_pl,conjugate hG poly poly m.face_inv_pl⟩
  · rw [oldSeam,newSeam]
    exact ⟨conjugate hG srcArc.isPolyhedron dstArc.isPolyhedron m.face_trace_pl,
      conjugate hG dstArc.isPolyhedron srcArc.isPolyhedron m.face_trace_inv_pl⟩
  · exact ⟨oldSeam.symm.subset (mem_image_of_mem G (markIn 1 ⟨h₁.le,(hab.trans h₂).le⟩)),
      newSeam.symm.subset (mem_image_of_mem G (markIn 2 ⟨(h₁.trans hab).le,h₂.le⟩)),
      by simp only [f,Function.comp_apply,G.symm_apply_apply,m.mark_to],
      by simp only [g,Function.comp_apply,G.symm_apply_apply,m.mark_from]⟩

end RauzyN4.BingPhysicalTransversePair
