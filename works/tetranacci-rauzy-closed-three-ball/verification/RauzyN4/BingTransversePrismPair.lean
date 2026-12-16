import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphTopology
import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
import DifferentialGeometry.Topology.PiecewiseLinear.PrismBoundary
import DifferentialGeometry.Topology.PiecewiseLinear.BallFrontier
import DifferentialGeometry.Topology.PiecewiseLinear.ConvexPolytope

noncomputable section

open Set Topology
open DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingTransversePrismPair

set_option autoImplicit false
set_option Elab.async false

abbrev Space := (ℝ × ℝ) × ℝ

def base (b : Bool) (r : ℝ) : Set (ℝ × ℝ) :=
  (if b then Icc 0 r else Icc (-r) 0) ×ˢ Icc (-r) r

def cell (b : Bool) (r l u : ℝ) : Set Space := base b r ×ˢ Icc l u

def level (z : ℝ) : Set Space := {p | p.2 = z}

def disk (b : Bool) (r z : ℝ) : Set Space := base b r ×ˢ {z}

def rim (b : Bool) (r z : ℝ) : Set Space := frontier (base b r) ×ˢ {z}

def faceBase (r : ℝ) : Set (ℝ × ℝ) := Icc 0 0 ×ˢ Icc (-r) r

def face (r l u : ℝ) : Set Space := faceBase r ×ˢ Icc l u

def mark (z : ℝ) : Space := ((0, 0), z)

theorem base_polytope (b : Bool) (r : ℝ) : IsHPolytope (base b r) := by
  cases b <;> exact isHPolytope_Icc.prod isHPolytope_Icc

theorem cell_compact (b : Bool) (r l u : ℝ) : IsCompact (cell b r l u) :=
  (base_polytope b r).isCompact.prod isCompact_Icc

theorem base_ball (b : Bool) {r : ℝ} (hr : 0 < r) : IsPLBall 2 (base b r) := by
  have full : IsPLBall 1 (Icc (-r) r) := isPLBall_Icc (by linarith)
  cases b with
  | false => exact isPLBall_two_prod (isPLBall_Icc (neg_lt_zero.mpr hr)) full
  | true => exact isPLBall_two_prod (isPLBall_Icc hr) full

theorem cell_ball (b : Bool) {r l u : ℝ} (hr : 0 < r) (hlu : l < u) :
    IsPLBall 3 (cell b r l u) := isPLBall_three_prod (base_ball b hr) (isPLBall_Icc hlu)

theorem disk_ball (b : Bool) {r : ℝ} (hr : 0 < r) (z : ℝ) : IsPLBall 2 (disk b r z) :=
  (base_ball b hr).of_isPLHomeomorphOn ((base_polytope b r).isPolyhedron.isPLHomeomorphOn_prod_const z)

theorem cell_inter_level (b : Bool) {r l u z : ℝ} (hz : z ∈ Icc l u) :
    cell b r l u ∩ level z = disk b r z := by
  ext p
  change ((p.1 ∈ base b r ∧ p.2 ∈ Icc l u) ∧ p.2 = z) ↔ p.1 ∈ base b r ∧ p.2 = z
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hz⟩, h.2⟩⟩

theorem cell_inter_cell {r l u : ℝ} (hr : 0 < r) :
    cell false r l u ∩ cell true r l u = face r l u := by
  ext p
  simp only [cell, base, face, faceBase, Bool.false_eq_true, if_false, if_true,
    mem_inter_iff, mem_prod, mem_Icc]
  constructor
  · rintro ⟨⟨⟨⟨_, hx⟩, hy⟩, hz⟩, ⟨⟨⟨hx', _⟩, _⟩, _⟩⟩
    exact ⟨⟨⟨hx', hx⟩, hy⟩, hz⟩
  · rintro ⟨⟨⟨hx, hx'⟩, hy⟩, hz⟩
    exact ⟨⟨⟨⟨by linarith, hx'⟩, hy⟩, hz⟩, ⟨⟨⟨hx, by linarith⟩, hy⟩, hz⟩⟩

theorem mark_mem_cell (b : Bool) {r l u z : ℝ} (hr : 0 < r) (hz : z ∈ Icc l u) :
    mark z ∈ cell b r l u := by
  refine ⟨?_, hz⟩
  cases b <;> simp [mark, base, hr.le]

theorem mark_mem_rim (b : Bool) {r : ℝ} (hr : 0 < r) (z : ℝ) :
    mark z ∈ rim b r z := by
  refine ⟨?_, rfl⟩
  change ((0,0) : ℝ × ℝ) ∈ frontier (base b r)
  rw [base, frontier_prod_eq]
  refine Or.inr ⟨?_, subset_closure (show (0 : ℝ) ∈ Icc (-r) r from ⟨by linarith, hr.le⟩)⟩
  cases b with
  | false =>
    change (0 : ℝ) ∈ frontier (Icc (-r) 0)
    rw [frontier_Icc (show -r ≤ 0 by linarith)]
    exact Or.inr rfl
  | true =>
    change (0 : ℝ) ∈ frontier (Icc 0 r)
    rw [frontier_Icc hr.le]
    exact Or.inl rfl

theorem face_base_arc {r : ℝ} (hr : 0 < r) : IsPLBall 1 (faceBase r) := by
  let a : ℝ →ᵃ[ℝ] (ℝ × ℝ) := (AffineMap.const ℝ ℝ (0 : ℝ)).prod (AffineMap.id ℝ ℝ)
  have hp : IsHPolytope (Icc (-r) r) := isHPolytope_Icc
  have h : IsPLHomeomorphOn a (Icc (-r) r) (faceBase r) := by
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn hp.isPolyhedron
      (isPiecewiseAffineOn_of_affine_of_isHPolytope a hp)
    refine ⟨fun x hx => ⟨⟨le_rfl, le_rfl⟩, hx⟩, fun x _ y _ hxy => congrArg Prod.snd hxy, ?_⟩
    rintro ⟨x,y⟩ ⟨⟨hx,hx'⟩, hy⟩
    exact ⟨y, hy, Prod.ext (le_antisymm hx hx') rfl⟩
  exact (isPLBall_Icc (show -r < r by linarith)).of_isPLHomeomorphOn h

theorem face_ball {r l u : ℝ} (hr : 0 < r) (hlu : l < u) : IsPLBall 2 (face r l u) :=
  isPLBall_two_prod (face_base_arc hr) (isPLBall_Icc hlu)

theorem cell_interiors_disjoint {r l u : ℝ} (hr : 0 < r) (hlu : l < u) :
    Disjoint (interior (cell false r l u)) (interior (cell true r l u)) := by
  rw [Set.disjoint_iff_inter_eq_empty, ← interior_inter, cell_inter_cell hr]
  exact (face_ball hr hlu).interior_eq_empty_of_lt_finrank (by simp [Space, Module.finrank_prod])

theorem face_subset_cell (b : Bool) {r l u : ℝ} (hr : 0 < r) :
    face r l u ⊆ cell b r l u := by
  rw [← cell_inter_cell hr]
  cases b
  · exact inter_subset_left
  · exact inter_subset_right

theorem face_subset_cell_frontier (b : Bool) {r l u : ℝ} (hr : 0 < r) :
    face r l u ⊆ frontier (cell b r l u) := by
  intro p hp
  have hc := face_subset_cell b hr hp
  refine ⟨subset_closure hc, ?_⟩
  have hx : p.1.1 = 0 := le_antisymm hp.1.1.2 hp.1.1.1
  rw [cell, interior_prod_eq]
  rintro ⟨hi, _⟩
  rw [base, interior_prod_eq] at hi
  have hfirst := hi.1
  cases b with
  | false =>
    change p.1.1 ∈ interior (Icc (-r) 0) at hfirst
    rw [interior_Icc, hx] at hfirst
    exact lt_irrefl _ hfirst.2
  | true =>
    change p.1.1 ∈ interior (Icc 0 r) at hfirst
    rw [interior_Icc, hx] at hfirst
    exact lt_irrefl _ hfirst.1

theorem face_inter_level {r l u z : ℝ} (hz : z ∈ Icc l u) :
    face r l u ∩ level z = faceBase r ×ˢ {z} := by
  ext p
  change ((p.1 ∈ faceBase r ∧ p.2 ∈ Icc l u) ∧ p.2 = z) ↔ p.1 ∈ faceBase r ∧ p.2 = z
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hz⟩, h.2⟩⟩

theorem face_trace_arc {r l u z : ℝ} (hr : 0 < r) (hz : z ∈ Icc l u) :
    IsPLBall 1 (face r l u ∩ level z) := by
  rw [face_inter_level hz]
  exact (face_base_arc hr).of_isPLHomeomorphOn
    ((face_base_arc hr).isPolyhedron.isPLHomeomorphOn_prod_const z)

theorem cell_boundary_pl {b : Bool} {r l u : ℝ} {F : Space → Space}
    (h : IsPLHomeomorphOn F (cell b r l u) (cell b r l u)) :
    IsPLHomeomorphOn F (frontier (cell b r l u)) (frontier (cell b r l u)) := by
  have hC : IsHPolytope (cell b r l u) := (base_polytope b r).prod isHPolytope_Icc
  have hc := hC.isCompact.isClosed
  have hr := h.restrict hC.isPolyhedron_frontier hc.frontier_subset
  rwa [h.image_frontier rfl hc hc] at hr

theorem disk_inter_frontier (b : Bool) {r l u z : ℝ} (hl : l < z) (hu : z < u) :
    disk b r z ∩ frontier (cell b r l u) = rim b r z := by
  have hclosed := (base_polytope b r).isCompact.isClosed
  rw [cell, frontier_prod_eq, hclosed.closure_eq, frontier_Icc (hl.trans hu).le,
    isClosed_Icc.closure_eq]
  ext p
  simp only [disk, rim, mem_inter_iff, mem_union, mem_prod, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨⟨hx, hz⟩, (⟨_, he | he⟩ | ⟨hf, _⟩)⟩
    · exact (hl.ne (he.symm.trans hz)).elim
    · exact (hu.ne (hz.symm.trans he)).elim
    · exact ⟨hf, hz⟩
  · rintro ⟨hf, hz⟩
    exact ⟨⟨hclosed.frontier_subset hf, hz⟩, Or.inr ⟨hf, hz.symm ▸ ⟨hl.le, hu.le⟩⟩⟩

/-- The image of the whole simplex boundary is precisely the intersection of the
section with the boundary of its three-dimensional half-box. -/
theorem disk_chart (b : Bool) {r l u z : ℝ} (hr : 0 < r) (hl : l < z) (hu : z < u) :
    ∃ p : (Fin 3 → ℝ) → Space, IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) (disk b r z) ∧
      p '' stdSimplexBoundary 2 = disk b r z ∩ frontier (cell b r l u) := by
  classical
  obtain ⟨q, hq⟩ := base_ball b hr
  obtain ⟨K, hfin, hK⟩ := (base_polytope b r).isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hfin.to_subtype
  have hball : IsPLBall 2 K.space := hK.symm ▸ base_ball b hr
  have boundary : (boundaryComplex 2 K).space = q '' stdSimplexBoundary 2 := by
    have h := boundaryComplex_space_of_isPLHomeomorphOn_stdSimplex K (hK.symm ▸ hq)
    rwa [simplexBoundary_stdVertices_space] at h
  have hfront : frontier K.space = (boundaryComplex 2 K).space :=
    frontier_space_eq_boundaryComplex_space_of_finrank (by simp [Module.finrank_prod]) K
      hball.isCombinatorialManifoldWithBoundary
  have hb : q '' stdSimplexBoundary 2 = frontier (base b r) := by rw [← boundary, ← hfront, hK]
  let liftZ : (ℝ × ℝ) → Space := fun x => (x,z)
  refine ⟨liftZ ∘ q, hq.trans ((base_polytope b r).isPolyhedron.isPLHomeomorphOn_prod_const z), ?_⟩
  rw [Set.image_comp, hb, disk_inter_frontier b hl hu]
  exact ((base_polytope b r).isPolyhedron_frontier.isPLHomeomorphOn_prod_const z).image_eq

private theorem height_matching {l s t u : ℝ} (hs : l < s) (hst : s < t) (ht : t < u) :
    ∃ f : ℝ → ℝ, IsPLHomeomorphOn f (Icc l u) (Icc l u) ∧ f l = l ∧ f s = t ∧ f u = u := by
  obtain ⟨a, ha, hal, has⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints hs (hs.trans hst)
  obtain ⟨b, hb, hbs, hbu⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints (hst.trans ht) ht
  have hcompat : EqOn a b (Icc l s ∩ Icc s u) := by
    intro x hx
    rw [le_antisymm hx.1.2 hx.2.1, has, hbs]
  have hmeet : SurjOn a (Icc l s ∩ Icc s u) (Icc l t ∩ Icc t u) := by
    intro x hx
    exact ⟨s, ⟨⟨hs.le, le_rfl⟩, le_rfl, (hst.trans ht).le⟩,
      has.trans (le_antisymm hx.1.2 hx.2.1).symm⟩
  obtain ⟨f, hf, hfa, hfb⟩ := exists_isPLHomeomorphOn_union
    isHPolytope_Icc.isPolyhedron isHPolytope_Icc.isPolyhedron ha hb hcompat hmeet
  rw [Icc_union_Icc_eq_Icc hs.le (hst.trans ht).le,
    Icc_union_Icc_eq_Icc (hs.trans hst).le ht.le] at hf
  exact ⟨f, hf, (hfa ⟨le_rfl, hs.le⟩).trans hal, (hfa ⟨hs.le, le_rfl⟩).trans has,
    (hfb ⟨(hst.trans ht).le, le_rfl⟩).trans hbu⟩

private theorem move_slice {P : Set (ℝ × ℝ)} (hP : IsPolyhedron P) {f : ℝ → ℝ}
    {s t : ℝ} (he : f s = t) : IsPLHomeomorphOn (Prod.map id f) (P ×ˢ {s}) (P ×ˢ {t}) := by
  have h := (hP.isPLHomeomorphOn_fst_prod_const s).trans (hP.isPLHomeomorphOn_prod_const t)
  apply h.congr
  intro x hx
  exact Prod.ext rfl ((congrArg f (show x.2 = s from hx.2)).trans he)

/-- The same ambient formulas serve as the two cell maps and their two inverses. -/
structure Motion (r l s t u : ℝ) (F G : Space → Space) : Prop where
  cell_pl : ∀ b, IsPLHomeomorphOn F (cell b r l u) (cell b r l u)
  cell_inv_pl : ∀ b, IsPLHomeomorphOn G (cell b r l u) (cell b r l u)
  inverse : ∀ b, InvOn G F (cell b r l u) (cell b r l u)
  face_pl : IsPLHomeomorphOn F (face r l u) (face r l u)
  face_inv_pl : IsPLHomeomorphOn G (face r l u) (face r l u)
  face_trace_pl : IsPLHomeomorphOn F (face r l u ∩ level s) (face r l u ∩ level t)
  face_trace_inv_pl : IsPLHomeomorphOn G (face r l u ∩ level t) (face r l u ∩ level s)
  disk_pl : ∀ b, IsPLHomeomorphOn F (disk b r s) (disk b r t)
  disk_inv_pl : ∀ b, IsPLHomeomorphOn G (disk b r t) (disk b r s)
  rim_pl : ∀ b, IsPLHomeomorphOn F (rim b r s) (rim b r t)
  rim_inv_pl : ∀ b, IsPLHomeomorphOn G (rim b r t) (rim b r s)
  mark_to : F (mark s) = mark t
  mark_from : G (mark t) = mark s

theorem marked_model {r l s t u : ℝ} (hr : 0 < r) (hs : l < s) (hst : s < t) (ht : t < u) :
    ∃ F G : Space → Space, Motion r l s t u F G := by
  obtain ⟨f, hf, _, hfs, _⟩ := height_matching hs hst ht
  let g := Function.invFunOn f (Icc l u)
  have hinv : InvOn g f (Icc l u) (Icc l u) := hf.bijOn.invOn_invFunOn
  have hgt : g t = s := by
    rw [← hfs]
    exact hinv.1 (show s ∈ Icc l u from ⟨hs.le, (hst.trans ht).le⟩)
  have hface : IsPolyhedron (faceBase r) := (face_base_arc hr).isPolyhedron
  have hsi : s ∈ Icc l u := ⟨hs.le, (hst.trans ht).le⟩
  have hti : t ∈ Icc l u := ⟨(hs.trans hst).le, ht.le⟩
  refine ⟨Prod.map id f, Prod.map id g, {
    cell_pl := fun b => (base_polytope b r).isPolyhedron.isPLHomeomorphOn_id.prodMap hf
    cell_inv_pl := fun b => (base_polytope b r).isPolyhedron.isPLHomeomorphOn_id.prodMap hf.symm
    inverse := fun b => ⟨fun x hx => Prod.ext rfl (hinv.1 hx.2), fun x hx => Prod.ext rfl (hinv.2 hx.2)⟩
    face_pl := hface.isPLHomeomorphOn_id.prodMap hf
    face_inv_pl := hface.isPLHomeomorphOn_id.prodMap hf.symm
    face_trace_pl := by rw [face_inter_level hsi, face_inter_level hti]; exact move_slice hface hfs
    face_trace_inv_pl := by rw [face_inter_level hti, face_inter_level hsi]; exact move_slice hface hgt
    disk_pl := fun b => move_slice (base_polytope b r).isPolyhedron hfs
    disk_inv_pl := fun b => move_slice (base_polytope b r).isPolyhedron hgt
    rim_pl := fun b => move_slice (base_polytope b r).isPolyhedron_frontier hfs
    rim_inv_pl := fun b => move_slice (base_polytope b r).isPolyhedron_frontier hgt
    mark_to := Prod.ext rfl hfs
    mark_from := Prod.ext rfl hgt }⟩

/-- Inverses computed independently on the two closed cells agree along the
whole common face and there coincide with the inverse used for its PL map. -/
theorem inverse_agrees_on_face {r l s t u : ℝ} {F G : Space → Space}
    (h : Motion r l s t u F G) (hr : 0 < r) (b : Bool) :
    EqOn (Function.invFunOn F (cell b r l u)) G (face r l u) := by
  intro x hx
  have hBoth := (cell_inter_cell hr).symm.subset hx
  have hxC : x ∈ cell b r l u := by cases b; exact hBoth.1; exact hBoth.2
  have hF := (h.cell_pl b).bijOn
  exact hF.injOn (hF.surjOn.mapsTo_invFunOn hxC) ((h.cell_inv_pl b).bijOn.mapsTo hxC)
    ((hF.invOn_invFunOn.2 hxC).trans ((h.inverse b).2 hxC).symm)

end RauzyN4.BingTransversePrismPair
