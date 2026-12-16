import RauzyN4.BingInheritedChartConstant
import RauzyN4.BingBisectedTerminalCellsRims
import DifferentialGeometry.Topology.PiecewiseLinear.SphericalDiskComplement
import DifferentialGeometry.Topology.PiecewiseLinear.SphereGluing
import DifferentialGeometry.Topology.PiecewiseLinear.SphereInclusion

/-! The two consecutive inside surgeries use a single physical face. On
both sides the terminal sections are complete proper disk charts. Their
boundary circles are the entire intersections with that face. -/
noncomputable section

open Set Metric Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingSharedFacePhysical

open BingRadialSuccessor (E S2)
open BingTerminalHistory (Frame)
open BingClosedCellSuccessor (BoundaryMatching)
open BingInheritedChart (terminal)
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

abbrev Tri := Fin 3 → ℝ

abbrev face (C : Bool → Set E) := C false ∩ C true

theorem two_cell_union (C : Bool → Set E) : (⋃ i, C i) = C false ∪ C true := by
  apply Subset.antisymm
  · apply iUnion_subset
    intro i
    cases i
    · exact subset_union_left
    · exact subset_union_right
  · exact union_subset (subset_iUnion C false) (subset_iUnion C true)

private theorem interior_first_of_not_mem_second {A B : Set E} (hB : IsClosed B)
    {x : E} (hU : x ∈ interior (A ∪ B)) (hx : x ∉ B) : x ∈ interior A := by
  have hs : interior (A ∪ B) ∩ Bᶜ ⊆ A := fun y hy => (interior_subset hy.1).resolve_right hy.2
  exact interior_maximal hs (isOpen_interior.inter hB.isOpen_compl) ⟨hU,hx⟩

/-- The proper rim on either side equals the full intersection with the face. -/
theorem complete_rim_eq {C : Bool → Set E} {S T V : Set E} (m : BoundaryMatching C S T)
    (hV : V ⊆ interior (C false ∪ C true)) (i : Bool) :
    (V ∩ C i) ∩ frontier (C i) = V ∩ (C false ∩ C true) := by
  have one (a b : Bool) (hne : a ≠ b) (hu : C a ∪ C b = C false ∪ C true) :
      (V ∩ C a) ∩ frontier (C a) = V ∩ (C a ∩ C b) := by
    ext x
    constructor
    · rintro ⟨⟨hx,ha⟩,hf⟩
      refine ⟨hx,ha,?_⟩
      by_contra hb
      exact hf.2 (interior_first_of_not_mem_second (m.ball b).isPolyhedron.isClosed
        (hu.symm ▸ hV hx) hb)
    · rintro ⟨hv,hab⟩
      exact ⟨⟨hv,hab.1⟩,BingClosedCellSuccessor.shared_subset_frontier m hne hab⟩
  cases i with
  | false => exact one false true (by decide) rfl
  | true => simpa only [inter_comm (C true) (C false)] using one true false (by decide) (union_comm _ _)

/-- The entire chart rim of the physical face lies on the outer boundary
of the two-cell union. Each of the two boundary maps fixes it pointwise. -/
theorem fixed_perimeter {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T)
    {q : Tri → E} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (face C)) :
    q '' stdSimplexBoundary 2 ⊆ frontier (⋃ i, C i) ∩ face C ∧
      ∀ i, EqOn (m.boundary i) id (q '' stdSimplexBoundary 2) := by
  let U := C false ∪ C true
  have hs : IsPLSphere 2 (frontier (C false)) := (m.ball false).isPLSphere_frontier
  have hF : face C ⊆ frontier (C false) := BingClosedCellSuccessor.shared_subset_frontier m (by decide : false ≠ true)
  have hJ := hs.inter_closure_sdiff_eq_image_stdSimplexBoundary hq hF
  have hA := (m.ball false).isPolyhedron.isClosed
  have hB := (m.ball true).isPolyhedron.isClosed
  have hout : frontier (C false) \ face C ⊆ frontier U := by
    intro x hx
    have ha := hA.frontier_subset hx.1
    have hb : x ∉ C true := fun h => hx.2 ⟨ha,h⟩
    exact ⟨subset_closure (show x ∈ U from Or.inl ha),fun hi =>
      hx.1.2 (interior_first_of_not_mem_second hB hi hb)⟩
  have incl : q '' stdSimplexBoundary 2 ⊆ frontier (⋃ i, C i) ∩ face C := by
    rw [two_cell_union,← hJ]
    exact fun x hx => ⟨closure_minimal hout isClosed_frontier hx.2,hx.1⟩
  refine ⟨incl,?_⟩
  intro i x hx
  obtain ⟨hr,ha,hb⟩ := incl hx
  apply m.exterior_fixed i
  exact ⟨by cases i <;> assumption,hr⟩

private theorem two_disk_sphere {P Q : Set E} {p q : Tri → E}
    (hp : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) P)
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) Q)
    (hP : P ∩ Q = p '' stdSimplexBoundary 2) (hQ : P ∩ Q = q '' stdSimplexBoundary 2) :
    IsPLSphere 2 (P ∪ Q) := by
  classical
  have bP : IsPLBall 2 P := ⟨p,hp⟩
  have bQ : IsPLBall 2 Q := ⟨q,hq⟩
  obtain ⟨K,hK,KP⟩ := bP.isPolyhedron.exists_simplicialComplex
  obtain ⟨J,hJ,JQ⟩ := bQ.isPolyhedron.exists_simplicialComplex
  let _ : Finite K.faces := hK.to_subtype
  let _ : Finite J.faces := hJ.to_subtype
  have rimP : p '' stdSimplexBoundary 2 = (boundaryComplex 2 K).space := hp.image_stdSimplexBoundary_eq_boundaryComplex K KP
  have rimQ : q '' stdSimplexBoundary 2 = (boundaryComplex 2 J).space := hq.image_stdSimplexBoundary_eq_boundaryComplex J JQ
  have h := isPLSphere_union_of_isPLBall K J (KP.symm ▸ bP) (JQ.symm ▸ bQ)
    (by
      rw [KP,JQ,hP,rimP]
      exact congrArg (fun d : DecidableEq E => (@boundaryComplex E _ _ d 2 K).space) (Subsingleton.elim _ _))
    (by
      rw [KP,JQ,hQ,rimQ]
      exact congrArg (fun d : DecidableEq E => (@boundaryComplex E _ _ d 2 J).space) (Subsingleton.elim _ _))
  rwa [KP,JQ] at h

/-- The entire outer surface consists of the complementary disks on the
cell boundaries. They meet the common face precisely along its rim. -/
theorem full_perimeter_eq {C : Bool → Set E} {S T : Set E} (m : BoundaryMatching C S T)
    {q : Tri → E} (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (face C))
    (hOuter : IsPLSphere 2 (frontier (⋃ i, C i))) :
    q '' stdSimplexBoundary 2 = frontier (⋃ i, C i) ∩ face C := by
  let D := face C
  let K (i : Bool) := closure (frontier (C i) \ D)
  let J := q '' stdSimplexBoundary 2
  have bd (i : Bool) : D ⊆ frontier (C i) := by
    cases i with
    | false => exact BingClosedCellSuccessor.shared_subset_frontier m (by decide : false ≠ true)
    | true =>
      exact fun x hx => BingClosedCellSuccessor.shared_subset_frontier m (by decide : true ≠ false) ⟨hx.2,hx.1⟩
  have hS (i : Bool) : IsPLSphere 2 (frontier (C i)) := (m.ball i).isPLSphere_frontier
  have meet (i : Bool) : D ∩ K i = J := (hS i).inter_closure_sdiff_eq_image_stdSimplexBoundary hq (bd i)
  have own (i : Bool) : K i ⊆ C i :=
    closure_minimal (sdiff_subset.trans (m.ball i).isPolyhedron.isClosed.frontier_subset) (m.ball i).isPolyhedron.isClosed
  have capOuter (i : Bool) : K i ⊆ frontier (⋃ j, C j) := by
    apply closure_minimal _ isClosed_frontier
    intro x hx
    have ha := (m.ball i).isPolyhedron.isClosed.frontier_subset hx.1
    refine ⟨subset_closure (mem_iUnion.mpr ⟨i,ha⟩),?_⟩
    rw [two_cell_union]
    intro hi
    cases i with
    | false =>
      exact hx.1.2 (interior_first_of_not_mem_second (m.ball true).isPolyhedron.isClosed hi
        (fun hb => hx.2 ⟨ha,hb⟩))
    | true =>
      exact hx.1.2 (interior_first_of_not_mem_second (m.ball false).isPolyhedron.isClosed
        (show x ∈ interior (C true ∪ C false) by rwa [union_comm]) (fun hb => hx.2 ⟨hb,ha⟩))
  have capMeet : K false ∩ K true = J := by
    ext x
    constructor
    · intro hx
      exact (meet false).subset ⟨⟨own false hx.1,own true hx.2⟩,hx.1⟩
    · intro hx
      exact ⟨((meet false).symm.subset hx).2,((meet true).symm.subset hx).2⟩
  have capChart (i : Bool) : ∃ r : Tri → E,
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (K i) ∧ r '' stdSimplexBoundary 2 = J := by
    have hb : IsPLBall 2 D := ⟨q,hq⟩
    obtain ⟨r,hr⟩ := (hS i).isPLBall_closure_sdiff hb (bd i)
    exact ⟨r,hr,((hS i).image_stdSimplexBoundary_complement hb (bd i) hr).trans
      ((inter_comm (K i) D).trans (meet i))⟩
  obtain ⟨p₀,h₀,j₀⟩ := capChart false
  obtain ⟨p₁,h₁,j₁⟩ := capChart true
  have sphere := two_disk_sphere h₀ h₁ (capMeet.trans j₀.symm) (capMeet.trans j₁.symm)
  have allOuter := eq_of_subset_of_isPLSphere sphere hOuter (union_subset (capOuter false) (capOuter true))
  refine Subset.antisymm (fixed_perimeter m hq).1 ?_
  rintro x ⟨hx,hD⟩
  rcases allOuter.symm.subset hx with h | h
  · exact (meet false).subset ⟨hD,h⟩
  · exact (meet true).subset ⟨hD,h⟩

/-- A complete disk chart whose domain boundary is its exact intersection
with the boundary of its physical cell and with the common face. -/
structure ProperCap (S B D : Set E) : Prop where
  chart : ∃ r : Tri → E, IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) (S ∩ B) ∧
    r '' stdSimplexBoundary 2 = S ∩ D
  nonempty : (S ∩ B).Nonempty
  proper : (S ∩ B) ∩ frontier B = S ∩ D

structure PhysicalWitness (C : Bool → Set E) {S₀ S₁ S₂ : Set E}
    (m₀ : BoundaryMatching C S₀ S₁) (m₁ : BoundaryMatching C S₁ S₂) (Outer : Set E) : Prop where
  outer_frontier : frontier (⋃ i, C i) = Outer
  buffer : ∃ d > (0 : ℝ), cthickening d ((S₀ ∪ S₁) ∪ S₂) ⊆ interior (⋃ i, C i)
  interior_initial : S₀ ⊆ interior (C false ∪ C true)
  interior_source : S₁ ⊆ interior (C false ∪ C true)
  interior_target : S₂ ⊆ interior (C false ∪ C true)
  cell_inside : ∀ i, C i ⊆ euclideanInside
  face_disk : IsPLBall 2 (face C)
  initial_circle : IsPLSphere 1 (S₀ ∩ face C)
  source_circle : IsPLSphere 1 (S₁ ∩ face C)
  target_circle : IsPLSphere 1 (S₂ ∩ face C)
  disjoint_rims : Disjoint (S₁ ∩ face C) (S₂ ∩ face C)
  initial_cap : ∀ i, ProperCap S₀ (C i) (face C)
  source_cap : ∀ i, ProperCap S₁ (C i) (face C)
  target_cap : ∀ i, ProperCap S₂ (C i) (face C)
  agrees : EqOn (m₁.boundary false) (m₁.boundary true) (face C)
  face_pl : IsPLHomeomorphOn (m₁.boundary false) (face C) (face C)
  initial_rim_image : ∀ i, m₀.boundary i '' (S₀ ∩ face C) = S₁ ∩ face C
  rim_image : ∀ i, m₁.boundary i '' (S₁ ∩ face C) = S₂ ∩ face C
  outer_circle : IsPLSphere 1 (Outer ∩ face C)
  outer_fixed_circle : ∃ q : Tri → E, IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) (face C) ∧
    IsPLSphere 1 (q '' stdSimplexBoundary 2) ∧ q '' stdSimplexBoundary 2 ⊆ Outer ∩ face C ∧
    ∀ i, EqOn (m₁.boundary i) id (q '' stdSimplexBoundary 2)

/-- Select both cells before any of the internal indices. All triples in
this one block use the very same physical disk at their common face. -/
theorem actual_shared_face_family {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {H : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (H n) (H (n+1))) (N : ℕ) :
    ∃ C : Bool → Set E, (∀ i, C i ⊆ euclideanInside) ∧
      ∀ i₀ i₁ i₂ : ℕ, i₀ < i₁ → i₁ < i₂ → i₂ ≤ N →
      ∃ (m₀ : BoundaryMatching C (terminal s i₀) (terminal s i₁))
        (m₁ : BoundaryMatching C (terminal s i₁) (terminal s i₂)),
        PhysicalWitness C m₀ m₁ (terminal s (N+1)) := by
  classical
  obtain ⟨C,d,hd,outer,hface,hbuf,hmatch⟩ :=
    BingPhysicalTerminalCells.actual_common_terminal_cells_buffered ha s 0 N
  have allMatch (i j : Fin (N+1)) : Nonempty (BoundaryMatching C (terminal s i.val) (terminal s j.val)) := by
    have h : Nonempty (BoundaryMatching C (terminal s (0+i.val)) (terminal s (0+j.val))) := hmatch i j
    simpa only [Nat.zero_add] using h
  let block := ⋃ i : Fin (N+1), terminal s i.val
  have hbuffer : cthickening d block ⊆ interior (⋃ t, C t) := by
    change cthickening d (⋃ i : Fin (N+1), terminal s (0+i.val)) ⊆ interior (⋃ t, C t) at hbuf
    simpa only [block,Nat.zero_add] using hbuf
  have houter : frontier (⋃ t, C t) = terminal s (N+1) := by
    change frontier (⋃ t, C t) = terminal s (0+N+1) at outer
    simpa only [Nat.zero_add] using outer
  have inBlock (i : Fin (N+1)) : terminal s i.val ⊆ block :=
    subset_iUnion (fun j : Fin (N+1) => terminal s j.val) i
  have within (i : Fin (N+1)) : terminal s i.val ⊆ interior (C false ∪ C true) := by
    rw [← two_cell_union]
    exact (inBlock i).trans ((Metric.self_subset_cthickening (δ := d) block).trans hbuffer)
  have ord := BingPrepaidRayHistory.ordered_inside_prepaid_sets ha s
  let ref := Classical.choice (allMatch 0 0)
  have inside : (⋃ i, C i) ⊆ euclideanInside :=
    BingInheritedChart.compact_inside_of_frontier_inside (isCompact_iUnion fun i => (ref.ball i).isPolyhedron.isCompact)
      (by rw [houter]; exact ord.inside _)
  refine ⟨C,fun i => (subset_iUnion C i).trans inside,?_⟩
  intro i₀ i₁ i₂ h₀₁ h₁₂ hN
  let j₀ : Fin (N+1) := ⟨i₀,by omega⟩
  let j₁ : Fin (N+1) := ⟨i₁,by omega⟩
  let j₂ : Fin (N+1) := ⟨i₂,by omega⟩
  let m₀ := Classical.choice (allMatch j₀ j₁)
  let m₁ := Classical.choice (allMatch j₁ j₂)
  have hsub : ((terminal s i₀ ∪ terminal s i₁) ∪ terminal s i₂) ⊆ block :=
    union_subset (union_subset (inBlock j₀) (inBlock j₁)) (inBlock j₂)
  have full₀ := BingBisectedTerminalRims.complete_traces m₀ (s i₀).selected.chosen.stage.isPLSphere
    (within j₀) (within j₁)
  have full₁ := BingBisectedTerminalRims.complete_traces m₁ (s i₁).selected.chosen.stage.isPLSphere
    (within j₁) (within j₂)
  obtain ⟨_,_,_,_,_,_,c₀,_,_⟩ := full₀ false
  obtain ⟨_,_,_,_,_,_,c₁,c₂,_⟩ := full₁ false
  obtain ⟨q,hq⟩ := hface
  have hface' : IsPLBall 2 (face C) := ⟨q,hq⟩
  obtain ⟨qsub,qfix⟩ := fixed_perimeter m₁ hq
  have outerSphere : IsPLSphere 2 (frontier (⋃ i, C i)) := by
    rw [houter]
    exact (s (N+1)).selected.chosen.stage.isPLSphere
  have hfacesub : face C ⊆ frontier (C false) := BingClosedCellSuccessor.shared_subset_frontier m₁ (by decide : false ≠ true)
  have faceMap := (m₁.boundary_pl false).restrict hface'.isPolyhedron hfacesub
  have eqF : m₁.boundary false '' face C = face C := m₁.face_image false true (by decide)
  have faceMap' : IsPLHomeomorphOn (m₁.boundary false) (face C) (face C) := by
    rwa [eqF] at faceMap
  have hdis : Disjoint (terminal s i₁ ∩ face C) (terminal s i₂ ∩ face C) := by
    exact Set.disjoint_left.mpr fun _ hx hy =>
      (ord.separates i₂).right_subset_compl (ord.earlier_in_protection i₁ i₂ h₁₂ hx.1) hy.1
  refine ⟨m₀,m₁,{
    outer_frontier := houter
    buffer := ⟨d,hd,(Metric.cthickening_subset_of_subset d hsub).trans hbuffer⟩
    interior_initial := within j₀
    interior_source := within j₁
    interior_target := within j₂
    cell_inside := fun i => (subset_iUnion C i).trans inside
    face_disk := hface'
    initial_circle := c₀
    source_circle := c₁
    target_circle := c₂
    disjoint_rims := hdis
    initial_cap := ?_
    source_cap := ?_
    target_cap := ?_
    agrees := m₁.agree false true (by decide)
    face_pl := faceMap'
    initial_rim_image := ?_
    rim_image := ?_
    outer_circle := by rw [← houter,← full_perimeter_eq m₁ hq outerSphere]; exact hq.isPLSphere_image_stdSimplexBoundary (n := 1)
    outer_fixed_circle := ⟨q,hq,hq.isPLSphere_image_stdSimplexBoundary (n := 1),by rwa [← houter],qfix⟩ }⟩
  · intro i
    obtain ⟨r,_,hr,_,rJ,_,_,_,_⟩ := full₀ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₀ (within j₀) i⟩
  · intro i
    obtain ⟨r,_,hr,_,rJ,_,_,_,_⟩ := full₁ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₁ (within j₁) i⟩
  · intro i
    obtain ⟨_,r,_,hr,_,rJ,_,_,_⟩ := full₁ i
    exact ⟨⟨r,hr,rJ⟩,(show IsPLBall 2 _ from ⟨r,hr⟩).nonempty,complete_rim_eq m₁ (within j₂) i⟩
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := full₀ i
    exact h
  · intro i
    obtain ⟨_,_,_,_,_,_,_,_,h⟩ := full₁ i
    exact h

/-- Three arbitrary increasing indices on the same actual history share
one pair of physical cells. The next true terminal bounds the window. -/
theorem actual_shared_face {a : E} (ha : a ∈ euclideanInside)
    {W : C(unitInterval × S2,E)} {b : ℕ → ℝ} {H : ℕ → Frame a}
    (s : ∀ n, BingLateCrossingMotion.Step a W b n (H n) (H (n+1)))
    (i₀ i₁ i₂ : ℕ) (h₀₁ : i₀ < i₁) (h₁₂ : i₁ < i₂) :
    ∃ (C : Bool → Set E)
      (m₀ : BoundaryMatching C (terminal s i₀) (terminal s i₁))
      (m₁ : BoundaryMatching C (terminal s i₁) (terminal s i₂)),
      PhysicalWitness C m₀ m₁ (terminal s (i₂+1)) := by
  obtain ⟨C,_,rows⟩ := actual_shared_face_family ha s i₂
  obtain ⟨m₀,m₁,p⟩ := rows i₀ i₁ i₂ h₀₁ h₁₂ le_rfl
  exact ⟨C,m₀,m₁,p⟩

end RauzyN4.BingSharedFacePhysical
