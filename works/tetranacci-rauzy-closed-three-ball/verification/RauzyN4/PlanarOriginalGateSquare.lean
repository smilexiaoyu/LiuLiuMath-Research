import RauzyN4.PlanarOriginalSideGate
import RauzyN4.PlanarSharedEdgeSectors
import RauzyN4.BingFourPointCirclePort

/-! A disk chart in which the two actual depth-27 gates are entire
opposite sides, and the complementary paths are the other two whole
sides. The four marked endpoints are obtained from the two literal gates. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGateSquare
open PlanarMesh PlanarSharedEdgeSectors
open PlanarOriginalSideGate PlanarOriginalFixedReference PlanarOriginalWallLevels
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open BingPhysicalColouredTileTransport
set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def line : SquareSide → ℝ → ℝ × ℝ
  | (false,b), t => (portParam b,t)
  | (true,b), t => (t,portParam b)

theorem side_square (s : SquareSide) : side s ⊆ BingMarkedSquareCharts.square := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> rintro ⟨x,y⟩ <;> simp [side,portParam,BingMarkedSquareCharts.square] <;> grind

theorem marks_square : fourCorners ⊆ BingMarkedSquareCharts.square := by
  rintro ⟨x,y⟩ ⟨hx,hy⟩
  rcases hx with h | h <;> rcases hy with k | k <;>
    simp_all [BingMarkedSquareCharts.square,Set.mem_singleton_iff]

private theorem line_chart (s : SquareSide) : IsPLHomeomorphOn (line s) (Icc 0 1) (side s) := by
  rcases s with ⟨a,b⟩
  cases a with
  | true => exact isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_prod_const (portParam b)
  | false =>
    let p := portParam b
    let f : ℝ →ᵃ[ℝ] (ℝ × ℝ) := (AffineMap.const ℝ ℝ p).prod (AffineMap.id ℝ ℝ)
    change IsPLHomeomorphOn f (Icc 0 1) ({p} ×ˢ Icc 0 1)
    apply isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn isHPolytope_Icc.isPolyhedron
      ((isPiecewiseAffineOn_of_affine f isOpen_univ).mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron (subset_univ _))
    refine ⟨fun _ ht => ⟨rfl,ht⟩,fun _ _ _ _ eq => congrArg Prod.snd eq,?_⟩
    rintro ⟨x,y⟩ ⟨hx,hy⟩
    exact ⟨y,hy,Prod.ext (mem_singleton_iff.mp hx).symm rfl⟩

theorem side_ends (s : SquareSide) : side s ∩ fourCorners={line s 0,line s 1} := by
  rcases s with ⟨a,b⟩
  ext ⟨x,y⟩
  cases a <;> cases b <;>
    simp only [side,line,portParam,fourCorners,mem_prod,mem_insert_iff,mem_singleton_iff,mem_inter_iff,
      mem_Icc,Prod.mk.injEq] <;> grind

def boundaryGraph {D : Set E} (q : (ℝ × ℝ) → E) (hq : IsPLHomeomorphOn q BingMarkedSquareCharts.square D) :
    LiteralEdgeGraph E SquareSide where
  vertices := q '' fourCorners
  finite_vertices := (((Set.finite_singleton (1:ℝ)).insert 0).prod
    ((Set.finite_singleton (1:ℝ)).insert 0)).image q
  edge s := q '' side s
  arc s := q ∘ line s
  chart s := (line_chart s).trans (hq.restrict
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (line_chart s)).isPolyhedron (side_square s))
  meet i j ne := by
    rw [←hq.bijOn.injOn.image_inter (side_square i) (side_square j)]
    exact image_mono (side_seams i j ne)
  endpoints i := by
    rw [←hq.bijOn.injOn.image_inter (side_square i) marks_square,side_ends,image_pair]
    exact Subset.rfl

def opposite (s : SquareSide) : SquareSide := (s.1,!s.2)
def transverse (s : SquareSide) (b : Bool) : SquareSide := (!s.1,b)

private theorem disjoint_sides (s t : SquareSide) : Disjoint (side s) (side t) ↔ t=opposite s := by
  have hI : (Icc (0:ℝ) 1).Nonempty := ⟨0,by norm_num⟩
  rcases s with ⟨i,b⟩
  rcases t with ⟨j,c⟩
  cases i <;> cases j <;> cases b <;> cases c <;>
    simp [side,opposite,portParam,Set.disjoint_left,hI] <;>
    (try push_neg) <;> norm_num <;> aesop

private theorem exhaust (s i : SquareSide) :
    i=s ∨ i=opposite s ∨ i=transverse s false ∨ i=transverse s true := by
  rcases s with ⟨a,b⟩
  rcases i with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem opposite_disjoint {D : Set E} {q : (ℝ × ℝ) → E} (hq : IsPLHomeomorphOn q BingMarkedSquareCharts.square D)
    (s : SquareSide) : Disjoint (q '' side s) (q '' side (opposite s)) := by
  apply disjoint_left.mpr
  rintro _ ⟨x,hx,eq⟩ ⟨y,hy,ey⟩
  have xy := hq.bijOn.injOn (side_square s hx) (side_square _ hy) (eq.trans ey.symm)
  exact disjoint_left.mp ((disjoint_sides _ _).mpr rfl) hx (xy.symm ▸ hy)

structure Frame (D rim L R : Set E) where
  q : (ℝ × ℝ) → E
  pl : IsPLHomeomorphOn q BingMarkedSquareCharts.square D
  s : SquareSide
  left : L=q '' side s
  right : R=q '' side (opposite s)
  boundary : rim=⋃ i : SquareSide, q '' side i
  corners : q '' fourCorners ⊆ L ∪ R

def Frame.path {D rim L R : Set E} (M : Frame D rim L R) (b : Bool) : Set E := M.q '' side (transverse M.s b)

theorem Frame.partition {D rim L R : Set E} (M : Frame D rim L R) :
    rim = (M.path false ∪ M.path true) ∪ (L ∪ R) ∧ Disjoint (M.path false) (M.path true) := by
  constructor
  · refine M.boundary.trans ?_
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      rcases exhaust M.s i with rfl | rfl | rfl | rfl
      · exact Or.inr (Or.inl (M.left.symm.subset hi))
      · exact Or.inr (Or.inr (M.right.symm.subset hi))
      · exact Or.inl (Or.inl hi)
      · exact Or.inl (Or.inr hi)
    · rintro x ((a | b) | (l | r))
      · exact mem_iUnion.mpr ⟨transverse M.s false,a⟩
      · exact mem_iUnion.mpr ⟨transverse M.s true,b⟩
      · exact mem_iUnion.mpr ⟨M.s,M.left.subset l⟩
      · exact mem_iUnion.mpr ⟨opposite M.s,M.right.subset r⟩
  · exact opposite_disjoint M.pl (transverse M.s false)

private theorem four_ends {α β : ℝ → E} {L R : Set E}
    (ha : IsPLHomeomorphOn α (Icc 0 1) L) (hb : IsPLHomeomorphOn β (Icc 0 1) R) (away : Disjoint L R) :
    Function.Injective (![α 0,α 1,β 0,β 1] : Fin 4 → E) := by
  have ai : α 0≠α 1 := fun h => zero_ne_one (ha.bijOn.injOn (by norm_num) (by norm_num) h)
  have bi : β 0≠β 1 := fun h => zero_ne_one (hb.bijOn.injOn (by norm_num) (by norm_num) h)
  have mixed (u v : ℝ) (hu : u∈Icc 0 1) (hv : v∈Icc 0 1) : α u≠β v := fun h =>
    disjoint_left.mp away (ha.bijOn.mapsTo hu) (h.symm ▸ hb.bijOn.mapsTo hv)
  have m0 := mixed 0 0 (by norm_num) (by norm_num)
  have m1 := mixed 0 1 (by norm_num) (by norm_num)
  have m2 := mixed 1 0 (by norm_num) (by norm_num)
  have m3 := mixed 1 1 (by norm_num) (by norm_num)
  have m0r : β 0≠α 0 := fun h => m0 h.symm
  have m1r : β 1≠α 0 := fun h => m1 h.symm
  have m2r : β 0≠α 1 := fun h => m2 h.symm
  have m3r : β 1≠α 1 := fun h => m3 h.symm
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem gate_frame_marks {D : Set E} {p : (Fin 3 → ℝ) → E} (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) D)
    {L R : Set E} {α β : ℝ → E} (ha : IsPLHomeomorphOn α (Icc 0 1) L)
    (hb : IsPLHomeomorphOn β (Icc 0 1) R) (l : L⊆p '' stdSimplexBoundary 2) (r : R⊆p '' stdSimplexBoundary 2)
    (away : Disjoint L R) : ∃ M : Frame D (p '' stdSimplexBoundary 2) L R, M.q '' fourCorners=({α 0,α 1}:Set E) ∪ {β 0,β 1} := by
  classical
  let w : Fin 4 → E := ![α 0,α 1,β 0,β 1]
  have a0 := ha.bijOn.mapsTo (show (0:ℝ)∈Icc 0 1 by norm_num)
  have a1 := ha.bijOn.mapsTo (show (1:ℝ)∈Icc 0 1 by norm_num)
  have b0 := hb.bijOn.mapsTo (show (0:ℝ)∈Icc 0 1 by norm_num)
  have b1 := hb.bijOn.mapsTo (show (1:ℝ)∈Icc 0 1 by norm_num)
  obtain ⟨_,q,hq,_,marks⟩ := BingMarkedSquareCharts.exists_square_chart_with_marked_corners hp w
    (by intro i; fin_cases i <;> first | exact l a0 | exact l a1 | exact r b0 | exact r b1)
    (four_ends ha hb away)
  let G := boundaryGraph q hq
  have boundary : p '' stdSimplexBoundary 2=⋃ i : SquareSide,q '' side i := by
    rw [←BingMarkedSquareCharts.square_chart_boundary hp hq,square_frontier,image_iUnion]
  have marklist : G.vertices=({α 0,α 1}:Set E) ∪ {β 0,β 1} := by
    change q '' (({0,1} : Set ℝ) ×ˢ ({0,1} : Set ℝ))=_
    rw [marks]
    ext x
    constructor
    · rintro ⟨i,hi⟩
      fin_cases i <;> simp_all [w]
    · rintro ((h | h) | (h | h))
      · exact ⟨0,h.symm⟩
      · exact ⟨1,(mem_singleton_iff.mp h).symm⟩
      · exact ⟨2,h.symm⟩
      · exact ⟨3,(mem_singleton_iff.mp h).symm⟩
  have arcside {f : ℝ → E} {S T : Set E} (hf : IsPLHomeomorphOn f (Icc 0 1) S)
      (into : S⊆p '' stdSimplexBoundary 2) (dis : Disjoint S T)
      (vs : G.vertices={f 0,f 1}∪T) : ∃ i : SquareSide, S=q '' side i := by
    have f0 : f 0∈G.vertices := vs.symm ▸ Or.inl (by simp)
    have f1 : f 1∈G.vertices := vs.symm ▸ Or.inl (by simp)
    have all : f '' Icc 0 1⊆⋃ i,G.edge i := hf.image_eq.subset.trans (into.trans boundary.subset)
    obtain ⟨i,e⟩ := trace_between_vertices G hf.isPiecewiseAffineOn.continuousOn hf.bijOn.injOn all
      (by norm_num : (0:ℝ)≤0) zero_lt_one (by norm_num) f0 f1 (by
        intro t ht v
        rcases vs.subset v with (same | same) | other
        · exact ht.1.ne' (hf.bijOn.injOn ⟨ht.1.le,ht.2.le⟩ (by norm_num) same)
        · exact ht.2.ne (hf.bijOn.injOn ⟨ht.1.le,ht.2.le⟩ (by norm_num) (mem_singleton_iff.mp same))
        · exact disjoint_left.mp dis (hf.bijOn.mapsTo ⟨ht.1.le,ht.2.le⟩) other)
    exact ⟨i,hf.image_eq.symm.trans e⟩
  obtain ⟨s,ls⟩ := arcside ha l (away.mono_right (insert_subset b0 (singleton_subset_iff.mpr b1))) marklist
  obtain ⟨t,rt⟩ := arcside hb r (away.symm.mono_right (insert_subset a0 (singleton_subset_iff.mpr a1)))
    (marklist.trans (union_comm _ _))
  have sides : Disjoint (side s) (side t) := disjoint_left.mpr (fun x hx hy =>
    disjoint_left.mp away (ls.symm.subset (mem_image_of_mem q hx)) (rt.symm.subset (mem_image_of_mem q hy)))
  have op := (disjoint_sides s t).mp sides
  refine ⟨⟨q,hq,s,ls,op ▸ rt,boundary,?_⟩,marklist⟩
  change G.vertices ⊆ L ∪ R
  rw [marklist]
  exact union_subset_union (insert_subset a0 (singleton_subset_iff.mpr a1)) (insert_subset b0 (singleton_subset_iff.mpr b1))

theorem gate_frame {D : Set E} {p : (Fin 3 → ℝ) → E} (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) D)
    {L R : Set E} {α β : ℝ → E} (ha : IsPLHomeomorphOn α (Icc 0 1) L)
    (hb : IsPLHomeomorphOn β (Icc 0 1) R) (l : L⊆p '' stdSimplexBoundary 2) (r : R⊆p '' stdSimplexBoundary 2)
    (away : Disjoint L R) : Nonempty (Frame D (p '' stdSimplexBoundary 2) L R) := by
  obtain ⟨M,_⟩ := gate_frame_marks hp ha hb l r away
  exact ⟨M⟩

end RauzyN4.PlanarOriginalGateSquare
