import RauzyN4.R148RegionalFourPathSupport

/-! Ordered, nonrepeating full fine edges on each of the four sides of
the specific gate frame chosen for the regional support. -/

noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarOriginalOrderedGateSides

open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalSideGate
open PlanarOriginalRegionalTrace PlanarOriginalGateSquare PlanarSharedEdgeSectors
open R148RegionalFourPathSupport R148RegionalWallDrawing R148PlanarRestartGeometry
open R148ActualStoppedHierarchy BingPhysicalColouredTileTransport

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

private theorem edge_carrier (d j : ℕ) (e : EdgeAt d j) :
    edgeSet d j e ⊆ (A d).carrier := by
  obtain ⟨w,inc⟩ := e.property
  intro x hx
  apply (A d).faces_in j w
  exact (whole_iff g (d+8+j) w.val (position d x)).mpr (fun a ha => hx a (inc ha))

/-- An entire fine edge carried to the target region is genuinely represented
among its selected edges. A sample with the exact three-address name forces
one of the covering regional face rows into that name. -/
theorem regional_index (d j N : ℕ) (later : N ≤ j) (T : MeshPatch E3) (c : T.C)
    (H : E3 → E3) (home : IsPLHomeomorphOn H (A d).carrier T.carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton N) (e : EdgeAt d j)
    (inside : H '' edgeSet d j e ⊆ T.X.disk c) :
    ∃ a : (regionalPatch d j T H c).I, a.val=e.val := by
  obtain ⟨z,ez⟩ := e.val.property.1
  let x := (position d).symm ((R148ActualStoppedHierarchy.level g (d+8+j)).symm z)
  have exactName : nameAt d j x=e.val.val := by
    simpa only [nameAt,x,Homeomorph.apply_symm_apply] using ez
  have xe : x ∈ edgeSet d j e := by
    change e.val.val ⊆ nameAt d j x
    rw [exactName]
  have xc := inside (mem_image_of_mem H xe)
  obtain ⟨f,y,hy,eq⟩ := mem_iUnion.mp ((region_cover d j N later T H home graph c).subset xc)
  have yx := home.bijOn.injOn ((A d).faces_in j f.val hy) (edge_carrier d j e xe) eq
  have sub := (whole_iff g (d+8+j) f.val.val (position d x)).mp
    (show x ∈ (A d).closedFace j f.val from yx ▸ hy)
  exact ⟨⟨e.val,⟨f,sub.trans exactName.subset⟩⟩,rfl⟩

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3} {embed : MeshPlane → E3}

/-- Target parametrization and its pullback to the fine raw row coordinates.
These use the frame stored inside the supplied BoundaryPaths. -/
def arc (Q : BoundaryPaths d N T b H embed) (s : SquareSide) : ℝ → E3 :=
  (boundaryGraph Q.frame.q Q.frame.pl).arc s

def raw (Q : BoundaryPaths d N T b H embed) (s : SquareSide) : ℝ → E3 :=
  toRaw d (N+36) ∘ Function.invFunOn H (A d).carrier ∘ arc Q s

set_option maxRecDepth 4000 in
structure Ordered (Q : BoundaryPaths d N T b H embed) (s : SquareSide) where
  word : SideWord (edgeGraph (rawPatch d (N+36))) (raw Q s)
  index : Fin word.n → (regionalPatch d (N+36) T H b.c).I
  injective : Function.Injective index
  row : ∀ i, (index i).val = (word.edge i).val
  full : ∀ i, arc Q s '' Icc (word.knot i.castSucc) (word.knot i.succ) =
    H '' edgeSet d (N+36) (word.edge i)

set_option maxRecDepth 4000 in
/-- Every frame side, including both complementary paths, is read at the
cutting depth. The regional indexes identify entire rank-one rows. -/
theorem ordered (Q : BoundaryPaths d N T b H embed)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton N) (s : SquareSide) :
    Nonempty (Ordered Q s) := by
  classical
  let j := N+36
  let P := rawPatch d j
  letI := P.fI
  let K := boundaryGraph Q.frame.q Q.frame.pl
  let a := arc Q s
  let pull := Function.invFunOn H (A d).carrier
  let ha := K.chart s
  have onRim (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ T.rim b.c :=
    Q.frame.boundary.symm.subset (mem_iUnion.mpr ⟨s,ha.bijOn.mapsTo ht⟩)
  have lands : MapsTo a (Icc 0 1) (A d).carrier :=
    fun t ht => car.subset (subset_iUnion T.X.disk b.c (T.rim_disk b.c (onRim t ht)))
  have undo {S : Set E3} (sub : S⊆(A d).carrier) {x : E3} (hx : x∈H '' S) : pull x∈S := by
    obtain ⟨y,hy,rfl⟩ := hx
    have pull_eq : pull (H y) = y := home.bijOn.invOn_invFunOn.1 (sub hy)
    rw [pull_eq]
    exact hy
  have hc : ContinuousOn (raw Q s) (Icc 0 1) :=
    (toRaw d j).continuous.comp_continuousOn
      (home.symm.isPiecewiseAffineOn.continuousOn.comp ha.isPiecewiseAffineOn.continuousOn lands)
  have hi : InjOn (raw Q s) (Icc 0 1) := by
    intro u hu v hv eq
    exact ha.bijOn.injOn hu hv (home.symm.bijOn.injOn (lands hu) (lands hv) ((toRaw d j).injective eq))
  have gr : T.graph ⊆ H '' (A d).skeleton j :=
    graph.trans (image_mono ((A d).skel_mono (by dsimp [j]; omega)))
  have graphRaw : (raw Q s) '' Icc 0 1 ⊆ ⋃ i, (edgeGraph P).edge i := by
    rintro _ ⟨t,ht,rfl⟩
    exact raw_graph d j (undo ((A d).skel_in j) (gr (T.rim_graph b.c (onRim t ht))))
  have ends (k : Bool) : (raw Q s) (portParam k) ∈ (edgeGraph P).vertices := by
    have corner : line s (portParam k) ∈ fourCorners := by
      rcases s with ⟨v,w⟩
      cases v <;> cases w <;> cases k <;> simp [line,portParam,fourCorners]
    have at27 := Q.corners (mem_image_of_mem Q.frame.q corner)
    have atj : a (portParam k) ∈ H '' (A d).vertices j :=
      (image_mono ((A d).vert_mono (by dsimp [j]; omega : N+27 ≤ j))) at27
    exact raw_ports d j (undo (fun _ h => h.1) atj)
  obtain ⟨W⟩ := trace_all (edgeGraph P) (raw Q s) hc hi graphRaw (ends false) (ends true)
  let interval (i : Fin W.n) := Icc (W.knot i.castSucc) (W.knot i.succ)
  have unit (i : Fin W.n) : interval i ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (W.first ▸ W.strict.monotone (Fin.zero_le i.castSucc))
      (W.last ▸ W.strict.monotone (Fin.le_last i.succ))
  have full (i : Fin W.n) : a '' interval i = H '' edgeSet d j (W.edge i) := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact ⟨pull (a t),(mem_edgeSet d j _ _).mp ((W.whole i).subset ⟨t,ht,rfl⟩),
        home.bijOn.invOn_invFunOn.2 (lands (unit i ht))⟩
    · rintro ⟨z,hz,rfl⟩
      obtain ⟨t,ht,eq⟩ := (W.whole i).symm.subset ((mem_edgeSet d j _ _).mpr hz)
      have same := (toRaw d j).injective eq
      exact ⟨t,ht,(home.bijOn.invOn_invFunOn.2 (lands (unit i ht))).symm.trans (congrArg H same)⟩
  have opts (i : Fin W.n) :
      ∃ e : (regionalPatch d j T H b.c).I, e.val=(W.edge i).val := by
    apply regional_index d j N (by dsimp [j]; omega) T b.c H (car.symm ▸ home) graph (W.edge i)
    rw [←full i]
    rintro _ ⟨t,ht,rfl⟩
    exact T.rim_disk b.c (onRim t (unit i ht))
  choose index eq using opts
  refine ⟨⟨W,index,?_,eq,full⟩⟩
  intro i k h
  exact W.noRepeat (Subtype.ext ((eq i).symm.trans ((congrArg Subtype.val h).trans (eq k))))

/-- Which parameter end is in the designated left gate depends on the
side convention of the chosen square chart. This equality retains it. -/
theorem path_ends (Q : BoundaryPaths d N T b H embed) (k : Bool) :
    arc Q (transverse Q.frame.s k) (portParam Q.frame.s.2) ∈ H '' edgeSet d (N+27) Q.leftRaw ∧
    arc Q (transverse Q.frame.s k) (portParam (!Q.frame.s.2)) ∈ H '' edgeSet d (N+27) Q.rightRaw := by
  have left (s : SquareSide) : line (transverse s k) (portParam s.2) ∈ side s := by
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> cases k <;> simp [line,transverse,side,portParam]
  have right (s : SquareSide) : line (transverse s k) (portParam (!s.2)) ∈ side (opposite s) := by
    rcases s with ⟨a,b⟩
    cases a <;> cases b <;> cases k <;> simp [line,transverse,opposite,side,portParam]
  exact ⟨Q.frame.left.symm.subset (mem_image_of_mem Q.frame.q (left Q.frame.s)),
    Q.frame.right.symm.subset (mem_image_of_mem Q.frame.q (right Q.frame.s))⟩

end RauzyN4.PlanarOriginalOrderedGateSides
