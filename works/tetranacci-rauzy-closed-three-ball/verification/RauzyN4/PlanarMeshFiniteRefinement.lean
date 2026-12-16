import DifferentialGeometry.Topology.PiecewiseLinear.BoundaryExtension
import DifferentialGeometry.Topology.PiecewiseLinear.FiniteGluing
import DifferentialGeometry.Topology.PiecewiseLinear.PolygonalSchoenflies
import Mathlib.Tactic
import RauzyN4.PlanarMeshInterface
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Logic.Equiv.Set
import RauzyN4.PlanarMeshPLCut
import RauzyN4.PlanarMeshSchedule
import DifferentialGeometry.Topology.PiecewiseLinear.IntervalHomeomorph
import DifferentialGeometry.Topology.PiecewiseLinear.PLHomeomorphGluing
set_option Elab.async false

/- BEGIN PlanarMeshAssembly -/
section OriginPlanarMeshAssembly

/-! Finite face drawings. Start with endpoint flags, interval charts and
unmatched disk charts. Construct the common map on every edge parameter
first, then correct every disk on its entire boundary and glue the disks. -/

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

/-- The nine-level certificate can use a different parent and a different
support witness for each tile. Closed rim paths contain the local supports
in every containing parent. This constructs the single support function
used by the crossing theorem. -/
theorem supports_from_parents {X P T : Type*} (body : P → Set X)
    (verts : P → X → Set X) (tile : T → Set X) (A B : Set X)
    (hparent : ∀ i, ∃ p, tile i ⊆ body p ∧ ∃ v, ∀ x ∈ tile i, v ∈ verts p x)
    (hA : ∀ p x, x ∈ body p → x ∈ A → verts p x ⊆ A)
    (hB : ∀ p x, x ∈ body p → x ∈ B → verts p x ⊆ B) :
    ∃ vtx : X → Set X, (∀ i, ∃ v, ∀ x ∈ tile i, v ∈ vtx x) ∧
      (∀ x ∈ A, vtx x ⊆ A) ∧ (∀ x ∈ B, vtx x ⊆ B) := by
  refine ⟨fun x => {v | ∃ p, x ∈ body p ∧ v ∈ verts p x}, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨p, hsub, v, hv⟩ := hparent i
    exact ⟨v, fun x hx => ⟨p, hsub hx, hv x hx⟩⟩
  · rintro x hx v ⟨p, hp, hv⟩
    exact hA p x hp hx hv
  · rintro x hx v ⟨p, hp, hv⟩
    exact hB p x hp hx hv

def portParam : Bool → ℝ
  | false => 0
  | true => 1

/-- An individual drawing, with an oriented chart for each shared side.
Its disk charts have independently chosen boundary parameters. Distinct
disks can meet along several edges and at isolated vertices. -/
structure FaceDrawing (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V I C : Type*} (ends : I → Bool → V) (onRim : C → I → Prop) where
  vertex : V → E
  vertex_inj : Function.Injective vertex
  side : I → Set E
  arc : I → ℝ → E
  arc_pl : ∀ i, IsPLHomeomorphOn (arc i) (Icc 0 1) (side i)
  port : ∀ i b, arc i (portParam b) = vertex (ends i b)
  edge_inter : ∀ i j, i ≠ j → ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 1,
    arc i t = arc j u → (∃ b, t = portParam b) ∧ (∃ c, u = portParam c)
  disk : C → Set E
  chart : C → (Fin 3 → ℝ) → E
  chart_pl : ∀ c, IsPLHomeomorphOn (chart c) (stdSimplex ℝ (Fin 3)) (disk c)
  rim : ∀ c, chart c '' stdSimplexBoundary 2 = ⋃ i : {i // onRim c i}, side i.1
  disk_inter : ∀ c d, c ≠ d → disk c ∩ disk d ⊆ chart c '' stdSimplexBoundary 2

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V I C : Type*} {ends : I → Bool → V} {onRim : C → I → Prop}

private theorem match_side_coordinates (X : FaceDrawing E ends onRim)
    (Y : FaceDrawing F ends onRim) {i j : I} {t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (he : X.arc i t = X.arc j u) :
    Y.arc i t = Y.arc j u := by
  by_cases h : i = j
  · subst j
    exact congrArg (Y.arc i) ((X.arc_pl i).bijOn.injOn ht hu he)
  obtain ⟨⟨b, rfl⟩, ⟨c, rfl⟩⟩ := X.edge_inter i j h t ht u hu he
  have hends : ends i b = ends j c :=
    X.vertex_inj ((X.port i b).symm.trans (he.trans (X.port j c)))
  rw [Y.port i b, Y.port j c, hends]

private theorem draw_sides [Finite I] (X : FaceDrawing E ends onRim)
    (Y : FaceDrawing F ends onRim) :
    ∃ g : E → F, IsPLHomeomorphOn g (⋃ i, X.side i) (⋃ i, Y.side i) ∧
      (∀ i t, t ∈ Icc (0 : ℝ) 1 → g (X.arc i t) = Y.arc i t) ∧
      ∀ i, g '' X.side i = Y.side i := by
  classical
  let f (i : I) := Y.arc i ∘ Function.invFunOn (X.arc i) (Icc (0 : ℝ) 1)
  have hf (i : I) : IsPLHomeomorphOn (f i) (X.side i) (Y.side i) :=
    (X.arc_pl i).symm.trans (Y.arc_pl i)
  have val (i : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f i (X.arc i t) = Y.arc i t :=
    congrArg (Y.arc i) ((X.arc_pl i).bijOn.invOn_invFunOn.1 ht)
  have agree (i j : I) : EqOn (f i) (f j) (X.side i ∩ X.side j) := by
    intro x hx
    obtain ⟨t, ht, ex⟩ := (X.arc_pl i).bijOn.surjOn hx.1
    obtain ⟨u, hu, ey⟩ := (X.arc_pl j).bijOn.surjOn hx.2
    calc
      f i x = Y.arc i t := (congrArg (f i) ex.symm).trans (val i ht)
      _ = Y.arc j u := match_side_coordinates X Y ht hu (ex.trans ey.symm)
      _ = f j x := (val j hu).symm.trans (congrArg (f j) ey)
  have meet (i j : I) : f i '' (X.side i ∩ X.side j) = Y.side i ∩ Y.side j := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨(hf i).bijOn.mapsTo hx.1, (agree i j hx).symm ▸ (hf j).bijOn.mapsTo hx.2⟩
    · intro y hy
      obtain ⟨t, ht, ex⟩ := (Y.arc_pl i).bijOn.surjOn hy.1
      obtain ⟨u, hu, ey⟩ := (Y.arc_pl j).bijOn.surjOn hy.2
      have same := match_side_coordinates Y X ht hu (ex.trans ey.symm)
      exact ⟨X.arc i t, ⟨(X.arc_pl i).bijOn.mapsTo ht,
        same.symm ▸ (X.arc_pl j).bijOn.mapsTo hu⟩, (val i ht).trans ex⟩
  have poly (i : I) : IsPolyhedron (X.side i) :=
    ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (X.arc_pl i)).isPolyhedron
  obtain ⟨g, hg, hgEq⟩ := exists_isPLHomeomorphOn_iUnion poly hf agree meet
  exact ⟨g, hg, fun i t ht => (hgEq i ((X.arc_pl i).bijOn.mapsTo ht)).trans (val i ht),
    fun i => (hgEq i).image_eq.trans (hf i).image_eq⟩

private theorem rim_in_sides (X : FaceDrawing E ends onRim) (c : C) :
    X.chart c '' stdSimplexBoundary 2 ⊆ ⋃ i, X.side i := by
  rw [X.rim]
  exact iUnion_subset fun i => subset_iUnion X.side i.1

private theorem rim_in_disk (X : FaceDrawing E ends onRim) (c : C) :
    X.chart c '' stdSimplexBoundary 2 ⊆ X.disk c := by
  rintro x ⟨p, hp, rfl⟩
  exact (X.chart_pl c).bijOn.mapsTo hp.1

/-- Construct one map on a finite set of whole disk regions from their
endpoint flags, side charts and disk incidences. Each common side chart
is followed pointwise, in particular across a pair of corrected halves. -/
theorem realize_finite_disk_drawing [Finite I] [Finite C]
    (X : FaceDrawing E ends onRim) (Y : FaceDrawing F ends onRim)
    (used : ∀ i, ∃ c, onRim c i) :
    ∃ H : E → F, IsPLHomeomorphOn H (⋃ c, X.disk c) (⋃ c, Y.disk c) ∧
      (∀ c, H '' X.disk c = Y.disk c) ∧
      ∀ i t, t ∈ Icc (0 : ℝ) 1 → H (X.arc i t) = Y.arc i t := by
  classical
  obtain ⟨g, hg, hgval, hgside⟩ := draw_sides X Y
  have gr (c : C) : g '' (X.chart c '' stdSimplexBoundary 2) =
      Y.chart c '' stdSimplexBoundary 2 := by
    rw [X.rim c, Y.rim c, image_iUnion]
    simp only [hgside]
  have extend (c : C) : ∃ f : E → F, IsPLHomeomorphOn f (X.disk c) (Y.disk c) ∧
      EqOn f g (X.chart c '' stdSimplexBoundary 2) := by
    have polyRim : IsPolyhedron (X.chart c '' stdSimplexBoundary 2) := by
      rw [X.rim c]
      exact IsPolyhedron.iUnion fun i =>
        ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (X.arc_pl i.1)).isPolyhedron
    have hr := hg.restrict polyRim (rim_in_sides X c)
    rw [gr c] at hr
    exact exists_isPLHomeomorphOn_of_stdSimplexBoundary (X.chart_pl c) (Y.chart_pl c) hr
  choose f hf hfg using extend
  have agree (c d : C) : EqOn (f c) (f d) (X.disk c ∩ X.disk d) := by
    intro x hx
    by_cases he : c = d
    · subst d
      rfl
    exact (hfg c (X.disk_inter c d he hx)).trans
      (hfg d (X.disk_inter d c (Ne.symm he) ⟨hx.2, hx.1⟩)).symm
  have meet (c d : C) : f c '' (X.disk c ∩ X.disk d) = Y.disk c ∩ Y.disk d := by
    by_cases he : c = d
    · subst d
      simpa only [inter_self] using (hf c).image_eq
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact ⟨(hf c).bijOn.mapsTo hx.1, (agree c d hx).symm ▸ (hf d).bijOn.mapsTo hx.2⟩
    · intro y hy
      have yc := Y.disk_inter c d he hy
      have yd := Y.disk_inter d c (Ne.symm he) ⟨hy.2, hy.1⟩
      obtain ⟨x, hx, hxy⟩ := (gr c).symm.subset yc
      obtain ⟨z, hz, hzy⟩ := (gr d).symm.subset yd
      have e : x = z := hg.bijOn.injOn (rim_in_sides X c hx) (rim_in_sides X d hz)
        (hxy.trans hzy.symm)
      exact ⟨x, ⟨rim_in_disk X c hx, e.symm ▸ rim_in_disk X d hz⟩, (hfg c hx).trans hxy⟩
  have poly (c : C) : IsPolyhedron (X.disk c) :=
    (show IsPLBall 2 (X.disk c) from ⟨X.chart c, X.chart_pl c⟩).isPolyhedron
  obtain ⟨H, hH, hHf⟩ := exists_isPLHomeomorphOn_iUnion poly hf agree meet
  refine ⟨H, hH, fun c => (hHf c).image_eq.trans (hf c).image_eq, ?_⟩
  intro i t ht
  obtain ⟨c, hi⟩ := used i
  have hr : X.arc i t ∈ X.chart c '' stdSimplexBoundary 2 := by
    rw [X.rim c]
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, (X.arc_pl i).bijOn.mapsTo ht⟩
  exact (hHf c (rim_in_disk X c hr)).trans ((hfg c hr).trans (hgval i t ht))

end RauzyN4.PlanarMesh
end OriginPlanarMeshAssembly
/- END PlanarMeshAssembly -/

/- BEGIN PlanarMeshIncidence -/
section OriginPlanarMeshIncidence

/-! Compute the oriented dart permutations of a regional disk from
cyclic polygon lists and the actual shared edge identifiers. Expand
every occurrence of a split side with the sign prescribed by its rim. -/

open Set

namespace RauzyN4.PlanarMesh

abbrev WordDart {F : Type*} (size : F → ℕ) := Σ f, Fin (size f)

def wordNext {F : Type*} (size : F → ℕ) : Equiv.Perm (WordDart size) :=
  Equiv.sigmaCongrRight fun f => finRotate (size f)

abbrev OtherDart {F : Type*} {size : F → ℕ} {n : ℕ} (bottom : Fin n → WordDart size) :=
  {d : WordDart size // d ∉ range bottom}

/-- The inputs are oriented cyclic face words, the physical identifier
of each side, and the ordered bottom boundary chain. Fibers of a side
identifier have at most two elements. No dart permutation is input. -/
theorem make_disk_darts_from_face_words {V F S : Type*} (size : F → ℕ)
    (start : WordDart size → V) (edge : WordDart size → S)
    (two : ∀ {a b c}, b ≠ a → c ≠ a → edge b = edge a → edge c = edge a → b = c)
    (opposed : ∀ {a b}, b ≠ a → edge b = edge a →
      start b = start (wordNext size a) ∧ start (wordNext size b) = start a)
    {n : ℕ} (bottom : Fin n → WordDart size) (distinct : Function.Injective bottom)
    (outer : ∀ i d, edge d = edge (bottom i) → d = bottom i)
    (rim : Fin (n + 1) → V) (first : ∀ i, start (bottom i) = rim i.castSucc)
    (last : ∀ i, start (wordNext size (bottom i)) = rim i.succ) :
    ∃ (readDart : (Fin n ⊕ OtherDart bottom) ≃ WordDart size)
      (D : DiskDarts V F (OtherDart bottom) n),
      (∀ i, readDart (.inl i) = bottom i) ∧ (∀ j, readDart (.inr j) = j.1) ∧
      (∀ d, D.tail d = start (readDart d)) ∧
      (∀ d, D.head d = start (wordNext size (readDart d))) ∧
      (∀ d, D.face d = (readDart d).1) ∧ D.rim = rim ∧
      (∀ j, edge (D.mate j).1 = edge j.1) ∧
      (∀ j, D.mate j = j ↔ ∀ a, edge a = edge j.1 → a = j.1) := by
  classical
  let other (a : WordDart size) := if h : ∃ b, b ≠ a ∧ edge b = edge a then h.choose else a
  have flip {a b : WordDart size} (ne : b ≠ a) (same : edge b = edge a) : other a = b := by
    have h : ∃ d, d ≠ a ∧ edge d = edge a := ⟨b, ne, same⟩
    dsimp only [other]
    rw [dif_pos h]
    exact two h.choose_spec.1 ne h.choose_spec.2 same
  have same (a : WordDart size) : edge (other a) = edge a := by
    dsimp only [other]
    split_ifs with h
    · exact h.choose_spec.2
    · rfl
  have inv (a : WordDart size) : other (other a) = a := by
    by_cases e : other a = a
    · exact (congrArg other e).trans e
    · exact flip (Ne.symm e) (same a).symm
  have fixBottom (i : Fin n) : other (bottom i) = bottom i := outer i _ (same _)
  have stays (j : OtherDart bottom) : other j.1 ∉ range bottom := by
    rintro ⟨i, e⟩
    exact j.2 ⟨i, (fixBottom i).symm.trans ((congrArg other e).trans (inv j.1))⟩
  let m (j : OtherDart bottom) : OtherDart bottom := ⟨other j.1, stays j⟩
  have mm (j : OtherDart bottom) : m (m j) = j := Subtype.ext (inv j.1)
  let mate : Equiv.Perm (OtherDart bottom) := ⟨m, m, mm, mm⟩
  let key : (Fin n ⊕ OtherDart bottom) ≃ WordDart size :=
    ((Equiv.ofInjective bottom distinct).sumCongr (Equiv.refl (OtherDart bottom))).trans
      (Equiv.sumCompl fun a => a ∈ range bottom)
  let turn := (key.trans (wordNext size)).trans key.symm
  have nextKey (d) : key (turn d) = wordNext size (key d) := key.apply_symm_apply _
  let D : DiskDarts V F (OtherDart bottom) n := {
    tail := fun d => start (key d)
    head := fun d => start (wordNext size (key d))
    face := fun d => (key d).1
    turn := turn
    turn_tail := fun d => congrArg start (nextKey d)
    turn_face := fun d => calc
      (key (turn d)).1 = ((wordNext size) (key d)).1 :=
        congrArg (fun e : WordDart size => e.1) (nextKey d)
      _ = (key d).1 := rfl
    mate := mate
    opposite := fun j hj => opposed (fun e => hj (Subtype.ext e)) (same j.1)
    rim := rim
    bottom_tail := first
    bottom_head := last }
  refine ⟨key, D, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ => rfl, rfl, fun j => same j.1, ?_⟩
  intro j
  constructor
  · intro fixed a he
    by_contra ne
    have e : other j.1 = j.1 := congrArg Subtype.val fixed
    exact ne ((flip ne he).symm.trans e)
  · intro unique
    exact Subtype.ext (unique _ (same _))

/-- A positive occurrence follows the chosen orientation of that shared side. -/
def flipFlag {S : Type*} (d : S × Bool) : S × Bool := (d.1, !d.2)

noncomputable def backwards {S : Type*} : List (S × Bool) → List (S × Bool)
  | [] => []
  | d :: w => backwards w ++ [flipFlag d]

private theorem backwards_append {S : Type*} (a b : List (S × Bool)) :
    backwards (a ++ b) = backwards b ++ backwards a := by
  induction a with
  | nil => simp [backwards]
  | cons d a ih => simp [backwards, ih, List.append_assoc]

private theorem backwards_twice {S : Type*} (w : List (S × Bool)) : backwards (backwards w) = w := by
  have flip2 (d : S × Bool) : flipFlag (flipFlag d) = d := by
    obtain ⟨i, b⟩ := d
    cases b <;> rfl
  induction w with
  | nil => rfl
  | cons d w ih => simp [backwards, backwards_append, ih, flip2]

noncomputable def expandFlag {I J : Type*} (parts : I → List (J × Bool)) (d : I × Bool) :
    List (J × Bool) := if d.2 then parts d.1 else backwards (parts d.1)

noncomputable def expandRim {I J : Type*} (parts : I → List (J × Bool)) (w : List (I × Bool)) :
    List (J × Bool) := w.flatMap (expandFlag parts)

/-- A single shared-side replacement table works on every incident rim,
including those traversed in opposite orientations. -/
theorem expand_reversed_rim {I J : Type*} (parts : I → List (J × Bool))
    (w : List (I × Bool)) : expandRim parts (backwards w) = backwards (expandRim parts w) := by
  have one (d : I × Bool) : expandFlag parts (flipFlag d) = backwards (expandFlag parts d) := by
    obtain ⟨i, b⟩ := d
    cases b <;> simp [flipFlag, expandFlag, backwards_twice]
  induction w with
  | nil => rfl
  | cons d w ih =>
    change (backwards w ++ [flipFlag d]).flatMap (expandFlag parts) =
      backwards (expandFlag parts d ++ expandRim parts w)
    rw [List.flatMap_append, backwards_append]
    change expandRim parts (backwards w) ++ (expandFlag parts (flipFlag d) ++ []) = _
    simp only [List.append_nil, ih, one]

end RauzyN4.PlanarMesh
end OriginPlanarMeshIncidence
/- END PlanarMeshIncidence -/

/- BEGIN PlanarMeshAdvance -/
section OriginPlanarMeshAdvance

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

abbrev MeshPlane := EuclideanSpace ℝ (Fin 2)

/-- Readable data on an uncut region. The two complementary old paths
are indexed by their whole old edges. Parent support is tested locally. -/
structure GateFrame (V F J P S : Type) (n : ℕ) where
  darts : DiskDarts V F J n
  drawing : DrawnDisk MeshPlane darts
  faces : ∀ i, IsPLBall 2 (drawing.cell i)
  cover : (⋃ i, drawing.cell i) = drawing.disk
  outsideOpen : ∀ i, Disjoint (interior (drawing.cell i)) drawing.skeleton
  body : P → Set MeshPlane
  support : P → MeshPlane → Set MeshPlane
  parent : ∀ f, ∃ p, drawing.cell f ⊆ body p ∧ ∃ v, ∀ x ∈ drawing.cell f, v ∈ support p x
  oldEdge : S → Set MeshPlane
  inEdge : ∀ p s x, x ∈ body p → x ∈ oldEdge s → support p x ⊆ oldEdge s
  bottomEdges : Set S
  topEdges : Set S
  A : Set MeshPlane
  B : Set MeshPlane
  Aeq : A = ⋃ s : bottomEdges, oldEdge s.1
  Beq : B = ⋃ s : topEdges, oldEdge s.1
  L : Set MeshPlane
  R : Set MeshPlane
  separated : Disjoint A B
  gates : Disjoint L R
  left : L ⊆ drawing.rim
  right : R ⊆ drawing.rim
  border : drawing.rim ⊆ (A ∪ B) ∪ (L ∪ R)
  first : drawing.place (darts.rim 0) ∈ L
  last : drawing.place (darts.rim (Fin.last n)) ∈ R
  bottom : ∀ i : Fin n, drawing.place (darts.tail (.inl i)) ∈ A
  boundary : ∀ j, darts.mate j = j →
    drawing.place (darts.tail (.inr j)) ∈ B ∨
    (drawing.place (darts.tail (.inr j)) ∈ L ∧ drawing.place (darts.head (.inr j)) ∈ L) ∨
    (drawing.place (darts.tail (.inr j)) ∈ R ∧ drawing.place (darts.head (.inr j)) ∈ R)

structure TileCut {T : Type} (tile : T → Set MeshPlane) (D K L R : Set MeshPlane) where
  γ : ℝ → MeshPlane
  arc : IsPLHomeomorphOn γ (Icc 0 1) (γ '' Icc 0 1)
  cutL : γ 0 ∈ L
  cutR : γ 1 ∈ R
  skeleton : γ '' Icc 0 1 ⊆ K
  meet : (γ '' Icc 0 1) ∩ frontier D = {γ 0, γ 1}
  U : Set MeshPlane
  V : Set MeshPlane
  ballU : IsPLBall 2 U
  ballV : IsPLBall 2 V
  union_eq : U ∪ V = D
  meet_eq : U ∩ V = γ '' Icc 0 1
  rimU : frontier U = (U ∩ frontier D) ∪ γ '' Icc 0 1
  rimV : frontier V = (V ∩ frontier D) ∪ γ '' Icc 0 1
  oldRimU : IsPLBall 1 (U ∩ frontier D)
  oldRimV : IsPLBall 1 (V ∩ frontier D)
  sides : ∀ i, tile i ⊆ U ∨ tile i ⊆ V
  unique : ∀ i, ¬(tile i ⊆ U ∧ tile i ⊆ V)
  wholeU : U = ⋃ i : {i // tile i ⊆ U}, tile i.1
  wholeV : V = ⋃ j : {j // tile j ⊆ V}, tile j.1
  shared : γ '' Icc 0 1 = ⋃ i : {i // tile i ⊆ U}, ⋃ j : {j // tile j ⊆ V}, tile i.1 ∩ tile j.1

/-- All geometric objects for an insertion come from the uncut, oriented
fine polygon table and the old edges meeting its rim. -/
theorem produce_gate_split {V F J P S : Type} [Finite F] [Fintype J] {n : ℕ}
    (Z : GateFrame V F J P S n) :
    ∃ c : TileCut Z.drawing.cell Z.drawing.disk Z.drawing.skeleton Z.L Z.R,
      (∃ a, c.γ 0 = Z.drawing.place a) ∧ ∃ b, c.γ 1 = Z.drawing.place b := by
  classical
  let Y := Z.drawing
  have pathClosed (idx : Set S) (A : Set MeshPlane) (eqn : A = ⋃ i : idx, Z.oldEdge i.1) :
      ∀ p x, x ∈ Z.body p → x ∈ A → Z.support p x ⊆ A := by
    intro p x hp hx v hv
    obtain ⟨i, hix⟩ := mem_iUnion.mp (eqn.subset hx)
    exact eqn.symm.subset (mem_iUnion.mpr ⟨i, Z.inEdge p i.1 x hp hix hv⟩)
  obtain ⟨vtx, hs, ha, hb⟩ := supports_from_parents Z.body Z.support Y.cell Z.A Z.B
    Z.parent (pathClosed _ _ Z.Aeq) (pathClosed _ _ Z.Beq)
  obtain ⟨a, hal, b, hbr, γ, g, hγ, e0, e1, hk, hmeet, _, _⟩ :=
    exists_rectangle_from_tile_support Y vtx Z.A Z.B Z.L Z.R hs ha hb Z.separated Z.gates
      Z.left Z.right Z.border Z.first Z.last Z.bottom Z.boundary
  have front : Y.rim = frontier Y.disk :=
    Y.chart_rim.symm.trans (Y.chart_pl.image_stdSimplexBoundary_eq_frontier (n := 1))
  have cutFront := hmeet
  rw [front] at cutFront
  have f0 : γ 0 ∈ frontier Y.disk := front.subset (e0.symm ▸ Z.left hal)
  have f1 : γ 1 ∈ frontier Y.disk := front.subset (e1.symm ▸ Z.right hbr)
  have openCut : γ '' Ioo 0 1 ⊆ interior Y.disk := by
    rintro x ⟨t, ht, rfl⟩
    have hi : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2.le⟩
    have hc : γ t ∈ γ '' Icc 0 1 := ⟨t, hi, rfl⟩
    apply (mem_interior_iff_notMem_frontier (Y.skeleton_sub (hk hc))).mpr
    intro hf
    rcases cutFront.subset ⟨hc, hf⟩ with h | h
    · exact ht.1.ne' (hγ.bijOn.injOn hi (by norm_num) h)
    · exact ht.2.ne (hγ.bijOn.injOn hi (by norm_num) h)
  obtain ⟨U, W, hU, hW, hu, hm, ru, rw', ou, ow, sided, uniq, wu, ww, shared⟩ :=
    split_disk_into_whole_faces (show IsPLBall 2 Y.disk from ⟨Y.chart, Y.chart_pl⟩)
      hγ f0 f1 openCut hk Y.cell Z.faces Z.cover Z.outsideOpen
  exact ⟨⟨γ, hγ, e0.symm ▸ hal, e1.symm ▸ hbr, hk, cutFront, U, W,
      hU, hW, hu, hm, ru, rw', ou, ow, sided, uniq, wu, ww, shared⟩,
    ⟨a, e0⟩, b, e1⟩

/-- Extend a given rim map and an independently parametrized new crosscut
when their endpoint flags agree. The output preserves every rim parameter. -/
theorem insert_cut_relative_to_rim {D D' : Set MeshPlane} (hd : IsPLBall 2 D) (hd' : IsPLBall 2 D')
    {γ η : ℝ → MeshPlane} {A B : Set MeshPlane} (a : IsPLHomeomorphOn γ (Icc 0 1) A)
    (b : IsPLHomeomorphOn η (Icc 0 1) B) (ad : A ⊆ D) (bd : B ⊆ D')
    (ar : A ∩ frontier D = {γ 0, γ 1}) (br : B ∩ frontier D' = {η 0, η 1})
    {h : MeshPlane → MeshPlane} (hr : IsPLHomeomorphOn h (frontier D) (frontier D'))
    (e0 : h (γ 0) = η 0) (e1 : h (γ 1) = η 1) :
    ∃ G : MeshPlane → MeshPlane, IsPLHomeomorphOn G D D' ∧ EqOn G h (frontier D) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, G (γ t) = η t := by
  classical
  obtain ⟨q, hq⟩ := hd
  obtain ⟨q', hq'⟩ := hd'
  have rq := hq.image_stdSimplexBoundary_eq_frontier (n := 1)
  have rq' := hq'.image_stdSimplexBoundary_eq_frontier (n := 1)
  let k := η ∘ Function.invFunOn γ (Icc (0 : ℝ) 1)
  have hk : IsPLHomeomorphOn k A B := a.symm.trans b
  have kt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : k (γ t) = η t :=
    congrArg η (a.bijOn.invOn_invFunOn.1 ht)
  have agree : EqOn h k (frontier D ∩ A) := by
    rw [inter_comm, ar]
    rintro x (rfl | rfl)
    · exact e0.trans (kt (by norm_num)).symm
    · exact e1.trans (kt (by norm_num)).symm
  have onto : SurjOn h (frontier D ∩ A) (frontier D' ∩ B) := by
    rw [inter_comm (frontier D) A, ar, inter_comm (frontier D') B, br]
    rintro x (rfl | rfl)
    · exact ⟨γ 0, by simp, e0⟩
    · exact ⟨γ 1, by simp, e1⟩
  have rpoly : IsPolyhedron (frontier D) := rq ▸ hq.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have apoly := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn a).isPolyhedron
  obtain ⟨f, hf, hfr, hfa⟩ := exists_isPLHomeomorphOn_union rpoly apoly hr hk agree onto
  obtain ⟨G, hG, eq⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut hq rq hq' rq' a ad ar bd
    hf (hfr.image_eq.trans hr.image_eq) (hfa.image_eq.trans hk.image_eq)
  refine ⟨G, hG, fun x hx => (eq (Or.inl hx)).trans (hfr hx), ?_⟩
  intro t ht
  have hx := a.bijOn.mapsTo ht
  exact (eq (Or.inr hx)).trans ((hfa hx).trans (kt ht))

end RauzyN4.PlanarMesh
end OriginPlanarMeshAdvance
/- END PlanarMeshAdvance -/

/- BEGIN PlanarMeshGates -/
section OriginPlanarMeshGates

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

/-- Reserve actual, pairwise separated subedges in a single ordered list.
The points x are the literal vertices in an interval chart. -/
theorem reserve_gate_edges {n r : ℕ} (enough : 3 * r + 1 ≤ n)
    (x : Fin (n + 1) → ℝ) (order : StrictMono x) :
    ∃ g : Fin r → Fin n, (∀ i,
      x 0 < x (g i).castSucc ∧ x (g i).castSucc < x (g i).succ ∧ x (g i).succ < x (Fin.last n)) ∧
      ∀ i j, i < j → x (g i).succ < x (g j).castSucc := by
  let g (i : Fin r) : Fin n := ⟨3 * i.val + 1, by have := i.isLt; omega⟩
  refine ⟨g, ?_, ?_⟩
  · intro i
    have hi := i.isLt
    refine ⟨order ?_, order ?_, order ?_⟩
    · change 0 < 3 * i.val + 1
      omega
    · change 3 * i.val + 1 < 3 * i.val + 1 + 1
      omega
    · change 3 * i.val + 1 + 1 < n
      omega
  · intro i j hij
    apply order
    change 3 * i.val + 1 + 1 < 3 * j.val + 1
    have h : i.val < j.val := hij
    omega

private theorem move_one_parameter {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    ∃ f : ℝ → ℝ, IsPLHomeomorphOn f (Icc 0 1) (Icc 0 1) ∧ f 0 = 0 ∧ f 1 = 1 ∧ f u = v ∧
      (u = v → EqOn f id (Icc 0 1)) := by
  classical
  by_cases e : u = v
  · exact ⟨id, isPLHomeomorphOn_id_of_isHPolytope isHPolytope_Icc, rfl, rfl, e, fun _ _ _ => rfl⟩
  obtain ⟨l, hl, l0, lu⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints hu.1 hv.1
  obtain ⟨r, hr, ru, r1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints hu.2 hv.2
  have agree : EqOn l r (Icc 0 u ∩ Icc u 1) := by
    intro x hx
    have h : x = u := le_antisymm hx.1.2 hx.2.1
    subst x
    exact lu.trans ru.symm
  have both : SurjOn l (Icc 0 u ∩ Icc u 1) (Icc 0 v ∩ Icc v 1) := by
    intro y hy
    have hyv : y = v := le_antisymm hy.1.2 hy.2.1
    exact ⟨u, ⟨⟨hu.1.le, le_rfl⟩, ⟨le_rfl, hu.2.le⟩⟩, lu.trans hyv.symm⟩
  obtain ⟨f, hf, fl, fr⟩ := exists_isPLHomeomorphOn_union isHPolytope_Icc.isPolyhedron
    isHPolytope_Icc.isPolyhedron hl hr agree both
  rw [Icc_union_Icc_eq_Icc hu.1.le hu.2.le, Icc_union_Icc_eq_Icc hv.1.le hv.2.le] at hf
  exact ⟨f, hf, (fl ⟨le_rfl, hu.1.le⟩).trans l0, (fr ⟨hu.2.le, le_rfl⟩).trans r1,
    (fl ⟨hu.1.le, le_rfl⟩).trans lu, fun h => (e h).elim⟩

private def rechartSides {E V I C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {ends : I → Bool → V} {rim : C → I → Prop} (X : FaceDrawing E ends rim)
    (f : I → ℝ → ℝ) (hf : ∀ i, IsPLHomeomorphOn (f i) (Icc 0 1) (Icc 0 1))
    (fix : ∀ i b, f i (portParam b) = portParam b) : FaceDrawing E ends rim :=
  { X with
    arc := fun i => X.arc i ∘ f i
    arc_pl := fun i => (hf i).trans (X.arc_pl i)
    port := fun i b => (congrArg (X.arc i) (fix i b)).trans (X.port i b)
    edge_inter := by
      intro i j ne t ht u hu e
      obtain ⟨⟨b, eb⟩, ⟨c, ec⟩⟩ := X.edge_inter i j ne (f i t) ((hf i).bijOn.mapsTo ht)
        (f j u) ((hf j).bijOn.mapsTo hu) e
      have portIn (z : Bool) : portParam z ∈ Icc (0 : ℝ) 1 := by cases z <;> norm_num [portParam]
      exact ⟨⟨b, (hf i).bijOn.injOn ht (portIn b) (eb.trans (fix i b).symm)⟩,
        ⟨c, (hf j).bijOn.injOn hu (portIn c) (ec.trans (fix j c).symm)⟩⟩ }

/-- Move one new port per requested side; the two gates of a rectangular
grid cut are on different sides when the four chart corners are vertices.
All regions survive setwise. Every unrequested side stays fixed at every
parameter, and each old vertex retains its exact parameter. -/
theorem retime_ports_globally {E V I C : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite I] [Finite C]
    {ends : I → Bool → V} {rim : C → I → Prop} (X : FaceDrawing E ends rim)
    (used : ∀ i, ∃ c, rim c i) (u v : I → ℝ) (hu : ∀ i, u i ∈ Ioo (0 : ℝ) 1)
    (hv : ∀ i, v i ∈ Ioo (0 : ℝ) 1) :
    ∃ h : E → E, IsPLHomeomorphOn h (⋃ c, X.disk c) (⋃ c, X.disk c) ∧
      (∀ c, h '' X.disk c = X.disk c) ∧ (∀ i, h '' X.side i = X.side i) ∧
      (∀ i, h (X.arc i (u i)) = X.arc i (v i)) ∧
      (∀ i b, h (X.arc i (portParam b)) = X.arc i (portParam b)) ∧
      ∀ i, u i = v i → EqOn h id (X.side i) := by
  classical
  choose f hf z o uv same using fun i => move_one_parameter (hu i) (hv i)
  have fix (i : I) (b : Bool) : f i (portParam b) = portParam b := by
    cases b <;> first | exact z i | exact o i
  let Y := rechartSides X f hf fix
  obtain ⟨h, hh, hd, he⟩ := realize_finite_disk_drawing X Y used
  have val (i : I) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : h (X.arc i t) = X.arc i (f i t) := he i t ht
  have side (i : I) : h '' X.side i = X.side i := by
    calc
      h '' X.side i = (h ∘ X.arc i) '' Icc 0 1 := by rw [image_comp, (X.arc_pl i).image_eq]
      _ = (X.arc i ∘ f i) '' Icc 0 1 := (show EqOn (h ∘ X.arc i) (X.arc i ∘ f i) (Icc 0 1)
        from fun t ht => val i ht).image_eq
      _ = X.side i := ((hf i).trans (X.arc_pl i)).image_eq
  refine ⟨h, hh, hd, side, fun i => (val i ⟨(hu i).1.le, (hu i).2.le⟩).trans
    (congrArg (X.arc i) (uv i)), ?_, ?_⟩
  · intro i b
    have hb : portParam b ∈ Icc (0 : ℝ) 1 := by cases b <;> norm_num [portParam]
    exact (val i hb).trans (congrArg (X.arc i) (fix i b))
  · intro i e x hx
    obtain ⟨t, ht, rfl⟩ := (X.arc_pl i).bijOn.surjOn hx
    exact (val i ht).trans (congrArg (X.arc i) (same i e ht))

end RauzyN4.PlanarMesh
end OriginPlanarMeshGates
/- END PlanarMeshGates -/
