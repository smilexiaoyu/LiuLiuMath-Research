import RauzyN4.PlanarMeshFiniteRefinement
import RauzyN4.PlanarMeshSchedule
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Data.List.FinRange
import Mathlib.Topology.Order.IntermediateValue

/- BEGIN PlanarMeshInsertion -/
section OriginPlanarMeshInsertion

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

/-- A target stage uses single shared side parameters across arbitrarily
many old faces. The ambient patch need not itself be a surface. -/
structure MeshPatch (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  V : Type
  I : Type
  C : Type
  fI : Finite I
  fC : Finite C
  ends : I → Bool → V
  rims : C → I → Prop
  X : FaceDrawing E ends rims
  used : ∀ i, ∃ c, rims c i

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def MeshPatch.carrier (T : MeshPatch E) := ⋃ c, T.X.disk c
def MeshPatch.graph (T : MeshPatch E) := ⋃ i, T.X.side i
def MeshPatch.ports (T : MeshPatch E) : Set E := {x | ∃ i b, x = T.X.arc i (portParam b)}
def MeshPatch.rim (T : MeshPatch E) (c : T.C) := T.X.chart c '' stdSimplexBoundary 2

theorem MeshPatch.rim_disk (T : MeshPatch E) (c : T.C) : T.rim c ⊆ T.X.disk c := by
  rintro x ⟨p, hp, rfl⟩
  exact (T.X.chart_pl c).bijOn.mapsTo hp.1

theorem MeshPatch.rim_graph (T : MeshPatch E) (c : T.C) : T.rim c ⊆ T.graph := by
  rw [MeshPatch.rim, T.X.rim c]
  exact iUnion_subset fun i => subset_iUnion T.X.side i.1

theorem MeshPatch.graph_carrier (T : MeshPatch E) : T.graph ⊆ T.carrier := by
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  obtain ⟨c, hc⟩ := T.used i
  apply mem_iUnion.mpr
  refine ⟨c, T.rim_disk c ?_⟩
  rw [MeshPatch.rim, T.X.rim c]
  exact mem_iUnion.mpr ⟨⟨i, hc⟩, hi⟩

/-- Replace just one finite disk extension while keeping the common graph
map everywhere. The original map already preserves the named disk images. -/
private theorem replace_disk_map (T : MeshPatch E) (s : T.C) {h k : E → E}
    (hh : IsPLHomeomorphOn h T.carrier T.carrier) (hd : ∀ c, h '' T.X.disk c = T.X.disk c)
    (hk : IsPLHomeomorphOn k (T.X.disk s) (T.X.disk s)) (eq : EqOn k h (T.rim s)) :
    ∃ H : E → E, IsPLHomeomorphOn H T.carrier T.carrier ∧
      (∀ c, H '' T.X.disk c = T.X.disk c) ∧ EqOn H h T.graph ∧ EqOn H k (T.X.disk s) := by
  classical
  letI := T.fC
  let f (c : T.C) := if c = s then k else h
  have poly (c : T.C) : IsPolyhedron (T.X.disk c) :=
    (show IsPLBall 2 (T.X.disk c) from ⟨_, T.X.chart_pl c⟩).isPolyhedron
  have fpl (c : T.C) : IsPLHomeomorphOn (f c) (T.X.disk c) (T.X.disk c) := by
    by_cases e : c = s
    · subst c
      simpa [f] using hk
    · simpa only [f, if_neg e, hd c] using hh.restrict (poly c) (subset_iUnion T.X.disk c)
  have feq (c : T.C) : EqOn (f c) h (T.rim c) := by
    by_cases e : c = s
    · subst c
      simpa [f] using eq
    · simp [f, e, EqOn]
  have agree (c d : T.C) : EqOn (f c) (f d) (T.X.disk c ∩ T.X.disk d) := by
    intro x hx
    by_cases e : c = d
    · subst d
      rfl
    exact (feq c (T.X.disk_inter c d e hx)).trans
      (feq d (T.X.disk_inter d c (Ne.symm e) ⟨hx.2, hx.1⟩)).symm
  have inter (c d : T.C) : f c '' (T.X.disk c ∩ T.X.disk d) = T.X.disk c ∩ T.X.disk d := by
    by_cases e : c = d
    · subst d
      simpa using (fpl c).image_eq
    have same : EqOn (f c) h (T.X.disk c ∩ T.X.disk d) :=
      (feq c).mono (T.X.disk_inter c d e)
    rw [same.image_eq, hh.bijOn.injOn.image_inter (subset_iUnion T.X.disk c) (subset_iUnion T.X.disk d),
      hd c, hd d]
  obtain ⟨H, hp, loc⟩ := exists_isPLHomeomorphOn_iUnion poly fpl agree inter
  refine ⟨H, hp, fun c => (loc c).image_eq.trans (fpl c).image_eq, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨c, hc⟩ := T.used i
    have hr : x ∈ T.rim c := by
      rw [MeshPatch.rim, T.X.rim c]
      exact mem_iUnion.mpr ⟨⟨i, hc⟩, hi⟩
    exact (loc c (T.rim_disk c hr)).trans (feq c hr)
  · simpa [f] using loc s

/-- Two arcs in the same *embedded* disk, with possibly different middle
parameters. Construct the union map on the old rim and the new arc. -/
private theorem disk_map_with_curve {D R : Set E} {q : (Fin 3 → ℝ) → E}
    (hq : IsPLHomeomorphOn q (stdSimplex ℝ (Fin 3)) D) (rq : q '' stdSimplexBoundary 2 = R)
    {a b : ℝ → E} {A B : Set E} (ha : IsPLHomeomorphOn a (Icc 0 1) A)
    (hb : IsPLHomeomorphOn b (Icc 0 1) B) (ad : A ⊆ D) (bd : B ⊆ D)
    (ar : A ∩ R = {a 0, a 1}) (br : B ∩ R = {b 0, b 1})
    {h : E → E} (hr : IsPLHomeomorphOn h R R) (e0 : h (a 0) = b 0) (e1 : h (a 1) = b 1) :
    ∃ k : E → E, IsPLHomeomorphOn k D D ∧ EqOn k h R ∧ ∀ t ∈ Icc (0 : ℝ) 1, k (a t) = b t := by
  classical
  let f := b ∘ Function.invFunOn a (Icc (0 : ℝ) 1)
  have hf : IsPLHomeomorphOn f A B := ha.symm.trans hb
  have val {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : f (a t) = b t :=
    congrArg b (ha.bijOn.invOn_invFunOn.1 ht)
  have agree : EqOn h f (R ∩ A) := by
    rw [inter_comm, ar]
    rintro x (rfl | rfl)
    · exact e0.trans (val (by norm_num)).symm
    · exact e1.trans (val (by norm_num)).symm
  have both : SurjOn h (R ∩ A) (R ∩ B) := by
    rw [inter_comm R A, ar, inter_comm R B, br]
    rintro x (rfl | rfl)
    · exact ⟨a 0, by simp, e0⟩
    · exact ⟨a 1, by simp, e1⟩
  have rp : IsPolyhedron R := rq ▸ hq.isPLSphere_image_stdSimplexBoundary.isPolyhedron
  have ap := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn ha).isPolyhedron
  obtain ⟨z, hz, zr, za⟩ := exists_isPLHomeomorphOn_union rp ap hr hf agree both
  obtain ⟨k, hk, kz⟩ := exists_isPLHomeomorphOn_eqOn_disk_crosscut hq rq hq rq ha ad ar bd hz
    (zr.image_eq.trans hr.image_eq) (za.image_eq.trans hf.image_eq)
  exact ⟨k, hk, fun x hx => (kz (Or.inl hx)).trans (zr hx),
    fun t ht => (kz (Or.inr (ha.bijOn.mapsTo ht))).trans ((za (ha.bijOn.mapsTo ht)).trans (val ht))⟩

/-- Insert an actual fine-skeleton arc into the prescribed target position
by one global map, even on a patch with several faces incident to one side. -/
theorem insert_into_patch (T : MeshPatch E) (c : T.C) (i j : T.I)
    {a b : ℝ → E} {A B : Set E} (ha : IsPLHomeomorphOn a (Icc 0 1) A)
    (hb : IsPLHomeomorphOn b (Icc 0 1) B) (ad : A ⊆ T.X.disk c) (bd : B ⊆ T.X.disk c)
    (ar : A ∩ T.rim c = {a 0, a 1}) (br : B ∩ T.rim c = {b 0, b 1})
    (u v : T.I → ℝ) (hu : ∀ x, u x ∈ Ioo (0 : ℝ) 1) (hv : ∀ x, v x ∈ Ioo (0 : ℝ) 1)
    (a0 : a 0 = T.X.arc i (u i)) (a1 : a 1 = T.X.arc j (u j))
    (b0 : b 0 = T.X.arc i (v i)) (b1 : b 1 = T.X.arc j (v j)) :
    ∃ H : E → E, IsPLHomeomorphOn H T.carrier T.carrier ∧
      (∀ x, H '' T.X.disk x = T.X.disk x) ∧ (∀ x, H '' T.X.side x = T.X.side x) ∧
      EqOn H id T.ports ∧ (∀ t ∈ Icc (0 : ℝ) 1, H (a t) = b t) := by
  classical
  letI := T.fI
  letI := T.fC
  obtain ⟨h, hh, hd, hs, move, fix, _⟩ := retime_ports_globally T.X T.used u v hu hv
  have rpoly : IsPolyhedron (T.rim c) := by
    rw [MeshPatch.rim, T.X.rim c]
    exact IsPolyhedron.iUnion fun e =>
      ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (T.X.arc_pl e.1)).isPolyhedron
  have req : h '' T.rim c = T.rim c := by
    rw [MeshPatch.rim, T.X.rim c, image_iUnion]
    simp only [hs]
  have hr := hh.restrict rpoly ((T.rim_disk c).trans (subset_iUnion T.X.disk c))
  rw [req] at hr
  obtain ⟨k, hk, kr, ka⟩ := disk_map_with_curve (T.X.chart_pl c) rfl ha hb ad bd ar br hr
    ((congrArg h a0).trans ((move i).trans b0.symm)) ((congrArg h a1).trans ((move j).trans b1.symm))
  obtain ⟨H, hH, hD, hgraph, hcut⟩ := replace_disk_map T c hh hd hk kr
  refine ⟨H, hH, hD, fun e => (hgraph.mono (subset_iUnion T.X.side e)).image_eq.trans (hs e), ?_, ?_⟩
  · rintro x ⟨e, z, rfl⟩
    have hz : portParam z ∈ Icc (0 : ℝ) 1 := by cases z <;> norm_num [portParam]
    exact (hgraph (mem_iUnion.mpr ⟨e, (T.X.arc_pl e).bijOn.mapsTo hz⟩)).trans (fix e z)
  · exact fun t ht => (hcut (ad (ha.bijOn.mapsTo ht))).trans (ka t ht)

end RauzyN4.PlanarMesh

end OriginPlanarMeshInsertion
/- END PlanarMeshInsertion -/

/- BEGIN PlanarMeshIteration -/
section OriginPlanarMeshIteration

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Target-only data for one cut. Four marked vertices used as the
initial square corners ensure the two endpoint sides are distinct. -/
structure TargetCut (T : MeshPatch E) where
  c : T.C
  i : T.I
  j : T.I
  distinct : i ≠ j
  curve : ℝ → E
  arc : IsPLHomeomorphOn curve (Icc 0 1) (curve '' Icc 0 1)
  inside : curve '' Icc 0 1 ⊆ T.X.disk c
  boundary : (curve '' Icc 0 1) ∩ T.rim c = {curve 0, curve 1}
  p : ℝ
  q : ℝ
  pin : p ∈ Ioo (0 : ℝ) 1
  qin : q ∈ Ioo (0 : ℝ) 1
  first : curve 0 = T.X.arc i p
  last : curve 1 = T.X.arc j q

/-- The input read at one insertion is an *uncut* table. Its chart is
the old face chart into the current drawing. Only local gate positions,
old supports, vertices and skeleton incidences are required. -/
structure ReadCut {T : MeshPatch E} (b : TargetCut T) (H : E → E) (S Verts : Set E) where
  V : Type
  F : Type
  J : Type
  P : Type
  OldEdge : Type
  fF : Finite F
  fJ : Fintype J
  n : ℕ
  table : GateFrame V F J P OldEdge n
  embed : MeshPlane → E
  pl : IsPLHomeomorphOn embed table.drawing.disk (T.X.disk b.c)
  rim : embed '' table.drawing.rim = T.rim b.c
  skel : embed '' table.drawing.skeleton ⊆ H '' S
  vert : ∀ v, embed (table.drawing.place v) ∈ H '' Verts
  left : ∀ x ∈ table.L, ∃ t ∈ Ioo (0 : ℝ) 1, embed x = T.X.arc b.i t
  right : ∀ x ∈ table.R, ∃ t ∈ Ioo (0 : ℝ) 1, embed x = T.X.arc b.j t

theorem advance_patch_from_table {T : MeshPatch E} (b : TargetCut T) {H : E → E} {S Verts : Set E}
    (Z : ReadCut b H S Verts) :
    ∃ g : E → E, IsPLHomeomorphOn g T.carrier T.carrier ∧
      (∀ c, g '' T.X.disk c = T.X.disk c) ∧ (∀ i, g '' T.X.side i = T.X.side i) ∧
      EqOn g id T.ports ∧ b.curve '' Icc 0 1 ⊆ (g ∘ H) '' S ∧
      {b.curve 0, b.curve 1} ⊆ (g ∘ H) '' Verts := by
  classical
  letI := Z.fF
  letI := Z.fJ
  let Y := Z.table.drawing
  obtain ⟨cut, ⟨v0, ev0⟩, ⟨v1, ev1⟩⟩ := produce_gate_split Z.table
  let P := cut.γ '' Icc (0 : ℝ) 1
  let a := Z.embed ∘ cut.γ
  have pd : P ⊆ Y.disk := cut.skeleton.trans Y.skeleton_sub
  have rp : Y.rim = frontier Y.disk :=
    Y.chart_rim.symm.trans (Y.chart_pl.image_stdSimplexBoundary_eq_frontier (n := 1))
  have rd : Y.rim ⊆ Y.disk := by
    rw [← Y.chart_rim]
    rintro x ⟨p, hp, rfl⟩
    exact Y.chart_pl.bijOn.mapsTo hp.1
  have pp := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn cut.arc).isPolyhedron
  have ap : IsPLHomeomorphOn a (Icc 0 1) (Z.embed '' P) := cut.arc.trans (Z.pl.restrict pp pd)
  have am : (Z.embed '' P) ∩ T.rim b.c = {a 0, a 1} := by
    change (Z.embed '' P) ∩ T.rim b.c = {Z.embed (cut.γ 0), Z.embed (cut.γ 1)}
    rw [← Z.rim, ← Z.pl.bijOn.injOn.image_inter pd rd, rp, cut.meet, image_pair]
  obtain ⟨p, hp, e0⟩ := Z.left _ cut.cutL
  obtain ⟨q, hq, e1⟩ := Z.right _ cut.cutR
  let coord (p q : ℝ) (x : T.I) := if x = b.i then p else if x = b.j then q else 1 / 2
  have co (p q : ℝ) (hp : p ∈ Ioo (0 : ℝ) 1) (hq : q ∈ Ioo (0 : ℝ) 1) (i : T.I) :
      coord p q i ∈ Ioo (0 : ℝ) 1 := by
    dsimp [coord]
    split_ifs <;> first | exact hp | exact hq | norm_num
  obtain ⟨g, hg, hd, hs, hfix, draw⟩ := insert_into_patch T b.c b.i b.j ap b.arc
    (image_subset_iff.mpr fun _ hx => Z.pl.bijOn.mapsTo (pd hx)) b.inside am b.boundary
    (coord p q) (coord b.p b.q) (co _ _ hp hq) (co _ _ b.pin b.qin)
    (by simpa [a, coord] using e0) (by simpa [a, coord, Ne.symm b.distinct] using e1)
    (by simpa [coord] using b.first) (by simpa [coord, Ne.symm b.distinct] using b.last)
  have liftMem {t : ℝ} {U : Set E} (ht : t ∈ Icc (0 : ℝ) 1) (hx : a t ∈ H '' U) :
      b.curve t ∈ (g ∘ H) '' U := by
    obtain ⟨z, hz, ez⟩ := hx
    exact ⟨z, hz, (congrArg g ez).trans (draw t ht)⟩
  refine ⟨g, hg, hd, hs, hfix, ?_, ?_⟩
  · rintro x ⟨t, ht, rfl⟩
    exact liftMem ht (Z.skel ⟨cut.γ t, cut.skeleton ⟨t, ht, rfl⟩, rfl⟩)
  · rintro x (rfl | rfl)
    · apply liftMem (by norm_num : (0 : ℝ) ∈ Icc 0 1)
      simpa [a, ev0] using Z.vert v0
    · apply liftMem (by norm_num : (1 : ℝ) ∈ Icc 0 1)
      simpa [a, ev1] using Z.vert v1

/-- A protected old label is a union of current target cells. The
description is entirely on the specified target drawing. -/
def FromCells (T : MeshPatch E) (A : Set E) : Prop :=
  ∃ (cs : Set T.C) (es : Set T.I) (vs : Set E), vs ⊆ T.ports ∧
    A = ((⋃ c : cs, T.X.disk c.1) ∪ (⋃ i : es, T.X.side i.1)) ∪ vs

private theorem preserve_from_cells {T : MeshPatch E} {A : Set E} (old : FromCells T A)
    {g : E → E} (hd : ∀ c, g '' T.X.disk c = T.X.disk c)
    (hs : ∀ i, g '' T.X.side i = T.X.side i) (hp : EqOn g id T.ports) : g '' A = A := by
  obtain ⟨cs, es, vs, hv, rfl⟩ := old
  have gv : g '' vs = vs := (hp.mono hv).image_eq.trans (image_id vs)
  simp only [image_union, image_iUnion, hd, hs, gv]

/-- Execute every cut in a prescribed finite target schedule. The reader
only supplies the literal uncut polygon table expressed in the old chart.
It never supplies a path, a new region, a correction or a small fine face. -/
theorem realize_finite_cut_schedule (T : ℕ → MeshPatch E) (s j₀ : ℕ) (K : Set E)
    (C : ∀ m, m < s → TargetCut (T m)) (skel pts : ℕ → Set E)
    (skel_mono : Monotone skel) (pts_mono : Monotone pts)
    (carrier : ∀ m, (T m).carrier = K) (labels : Set (Set E))
    (old : ∀ m, m < s → ∀ A ∈ labels, FromCells (T m) A)
    (g0 : (T 0).graph ⊆ skel j₀) (v0 : (T 0).ports ⊆ pts j₀)
    (nextG : ∀ m (hm : m < s), (T (m + 1)).graph ⊆ (T m).graph ∪ (C m hm).curve '' Icc 0 1)
    (nextV : ∀ m (hm : m < s), (T (m + 1)).ports ⊆
      (T m).ports ∪ {(C m hm).curve 0, (C m hm).curve 1})
    (read : ∀ m (hm : m < s) (H : E → E), IsPLHomeomorphOn H K K → (∀ A ∈ labels, H '' A = A) →
      (T m).graph ⊆ H '' skel (j₀ + 36 * m) → (T m).ports ⊆ H '' pts (j₀ + 36 * m) →
      Nonempty (ReadCut (C m hm) H (skel (j₀ + 36 * (m + 1))) (pts (j₀ + 36 * (m + 1))))) :
    ∃ H : E → E, IsPLHomeomorphOn H K K ∧ (∀ A ∈ labels, H '' A = A) ∧
      (T s).graph ⊆ H '' skel (j₀ + 36 * s) ∧ (T s).ports ⊆ H '' pts (j₀ + 36 * s) := by
  classical
  have all (m : ℕ) (le : m ≤ s) : ∃ H : E → E, IsPLHomeomorphOn H K K ∧
      (∀ A ∈ labels, H '' A = A) ∧ (T m).graph ⊆ H '' skel (j₀ + 36 * m) ∧
      (T m).ports ⊆ H '' pts (j₀ + 36 * m) := by
    induction m with
    | zero =>
      letI := (T 0).fC
      have pk : IsPolyhedron K := by
        rw [← carrier 0]
        exact IsPolyhedron.iUnion fun c => (show IsPLBall 2 ((T 0).X.disk c) from
          ⟨_, (T 0).X.chart_pl c⟩).isPolyhedron
      exact ⟨id, pk.isPLHomeomorphOn_id, fun A _ => image_id A, by simpa using g0, by simpa using v0⟩
    | succ m ih =>
      have hm : m < s := by omega
      obtain ⟨H, hh, hOld, hG, hV⟩ := ih (by omega)
      obtain ⟨Z⟩ := read m hm H hh hOld hG hV
      obtain ⟨g, hg, gd, ge, gv, newG, newV⟩ := advance_patch_from_table (C m hm) Z
      rw [carrier m] at hg
      have fit : ∀ A ∈ labels, (g ∘ H) '' A = A := by
        intro A ha
        rw [image_comp, hOld A ha]
        exact preserve_from_cells (old m hm A ha) gd ge gv
      have inc : j₀ + 36 * m ≤ j₀ + 36 * (m + 1) := by omega
      have gg : g '' (T m).graph = (T m).graph := by
        simp only [MeshPatch.graph, image_iUnion, ge]
      refine ⟨g ∘ H, hh.trans hg, fit, ?_, ?_⟩
      · intro x hx
        rcases nextG m hm hx with prev | fresh
        · obtain ⟨y, hy, gy⟩ := gg.symm.subset prev
          obtain ⟨z, hz, ez⟩ := hG hy
          exact ⟨z, skel_mono inc hz, (congrArg g ez).trans gy⟩
        · exact newG fresh
      · intro x hx
        rcases nextV m hm hx with prev | fresh
        · obtain ⟨z, hz, ez⟩ := hV prev
          exact ⟨z, pts_mono inc hz, (congrArg g ez).trans (gv prev)⟩
        · exact newV fresh
  exact all s le_rfl

end RauzyN4.PlanarMesh

end OriginPlanarMeshIteration
/- END PlanarMeshIteration -/

/- BEGIN PlanarMeshEstimate -/
section OriginPlanarMeshEstimate

open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Nonemptiness and connectedness are on the relative open tile. Its
closure is the named whole closed face, including its boundary. -/
structure SurfaceLevels (E : Type) [TopologicalSpace E] where
  carrier : Set E
  skeleton : ℕ → Set E
  vertices : ℕ → Set E
  skel_mono : Monotone skeleton
  vert_mono : Monotone vertices
  skel_in : ∀ n, skeleton n ⊆ carrier
  face : ℕ → Type
  closedFace : ∀ n, face n → Set E
  openFace : ∀ n, face n → Set E
  closure_eq : ∀ n f, closure (openFace n f) = closedFace n f
  connected : ∀ n f, IsConnected (openFace n f)
  faces_in : ∀ n f, closedFace n f ⊆ carrier
  open_off : ∀ n f, Disjoint (openFace n f) (skeleton n)

private theorem choose_region (T : MeshPatch E) {Q : Set E} (con : IsConnected Q)
    (cover : Q ⊆ T.carrier) (off : Disjoint Q T.graph) : ∃ c, Q ⊆ T.X.disk c := by
  classical
  letI := T.fC
  obtain ⟨x, hx⟩ := con.nonempty
  obtain ⟨c, hxc⟩ := mem_iUnion.mp (cover hx)
  let other := ⋃ d : {d : T.C // d ≠ c}, T.X.disk d.1
  have closed (d : T.C) : IsClosed (T.X.disk d) :=
    (show IsPLBall 2 (T.X.disk d) from ⟨_, T.X.chart_pl d⟩).isPolyhedron.isClosed
  have span : Q ⊆ T.X.disk c ∪ other := by
    intro z hz
    obtain ⟨d, hd⟩ := mem_iUnion.mp (cover hz)
    by_cases e : d = c
    · exact Or.inl (e ▸ hd)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨d, e⟩, hd⟩)
  refine ⟨c, ?_⟩
  intro y hy
  by_contra hn
  have ho : y ∈ other := (span hy).resolve_left hn
  obtain ⟨z, hz, hc, hothers⟩ := isPreconnected_closed_iff.1 con.isPreconnected _ _ (closed c)
    (isClosed_iUnion_of_finite fun d : {d : T.C // d ≠ c} => closed d.1) span ⟨x, hx, hxc⟩ ⟨y, hy, ho⟩
  obtain ⟨d, hd⟩ := mem_iUnion.mp hothers
  exact disjoint_left.mp off hz (T.rim_graph c (T.X.disk_inter c d.1 (Ne.symm d.2) ⟨hc, hd⟩))

/-- The graph containment invariant suffices for *all later* closed
literal faces, even when the ambient patch has nonmanifold edges. -/
theorem later_face_in_one_region (A : SurfaceLevels E) (T : MeshPatch E) {N n : ℕ}
    (hn : N ≤ n) (f : A.face n) {H : E → E} (hH : IsPLHomeomorphOn H A.carrier T.carrier)
    (graph : T.graph ⊆ H '' A.skeleton N) : ∃ c, H '' A.closedFace n f ⊆ T.X.disk c := by
  let U := A.openFace n f
  have inK : U ⊆ A.carrier := subset_closure.trans ((A.closure_eq n f).subset.trans (A.faces_in n f))
  have cont := hH.isPiecewiseAffineOn.continuousOn
  have connected : IsConnected (H '' U) := (A.connected n f).image _ (cont.mono inK)
  have cover : H '' U ⊆ T.carrier := image_subset_iff.mpr fun _ hx => hH.bijOn.mapsTo (inK hx)
  have dis : Disjoint (H '' U) T.graph := by
    apply disjoint_left.mpr
    rintro y ⟨x, hx, rfl⟩ hy
    obtain ⟨z, hz, eq⟩ := graph hy
    have e : z = x := hH.bijOn.injOn (A.skel_in N hz) (inK hx) eq
    exact disjoint_left.mp (A.open_off n f) hx (e ▸ A.skel_mono hn hz)
  obtain ⟨c, sub⟩ := choose_region T connected cover dis
  have closed := (show IsPLBall 2 (T.X.disk c) from ⟨_, T.X.chart_pl c⟩).isPolyhedron.isClosed
  have src : closure U ⊆ A.carrier := (A.closure_eq n f).subset.trans (A.faces_in n f)
  refine ⟨c, ?_⟩
  rw [← A.closure_eq]
  exact (cont.mono src).image_closure.trans (closure_minimal sub closed)

/-- All geometric fields here describe the *target* stage sequence
chosen in the old charts. Source fine faces do not appear in this type. -/
structure CutPlan (A : SurfaceLevels E) where
  steps : ℕ
  stage : ℕ → MeshPatch E
  cut : ∀ m, m < steps → TargetCut (stage m)
  carrier : ∀ m, (stage m).carrier = A.carrier
  labels : Set (Set E)
  old : ∀ m, m < steps → ∀ B ∈ labels, FromCells (stage m) B
  nextGraph : ∀ m (hm : m < steps), (stage (m + 1)).graph ⊆
    (stage m).graph ∪ (cut m hm).curve '' Icc 0 1
  nextPorts : ∀ m (hm : m < steps), (stage (m + 1)).ports ⊆
    (stage m).ports ∪ {(cut m hm).curve 0, (cut m hm).curve 1}

/-- Finite shrinking producer in a transported metric. The only tower
access beyond the regular face data is an enumeration of the uncut
polygons and gate edges in the old chart. The estimate is on independently
chosen target grid regions. One H works for every later literal level. -/
theorem mesh_of_finite_cut_plan {M : Type*} [PseudoMetricSpace M]
    (A : SurfaceLevels E) (P : CutPlan A) (j₀ : ℕ) (u : E → M) {ε : ℝ} (ep : 0 < ε)
    (g0 : (P.stage 0).graph ⊆ A.skeleton j₀) (v0 : (P.stage 0).ports ⊆ A.vertices j₀)
    (read : ∀ m (hm : m < P.steps) (H : E → E), IsPLHomeomorphOn H A.carrier A.carrier →
      (∀ B ∈ P.labels, H '' B = B) → (P.stage m).graph ⊆ H '' A.skeleton (j₀ + 36 * m) →
      (P.stage m).ports ⊆ H '' A.vertices (j₀ + 36 * m) →
      Nonempty (ReadCut (P.cut m hm) H (A.skeleton (j₀ + 36 * (m + 1))) (A.vertices (j₀ + 36 * (m + 1))))) 
    (metric : ∀ c, ∀ x ∈ (P.stage P.steps).X.disk c, ∀ y ∈ (P.stage P.steps).X.disk c,
      dist (u x) (u y) ≤ ε / 2) :
    ∃ H : E → E, IsPLHomeomorphOn H A.carrier A.carrier ∧ (∀ B ∈ P.labels, H '' B = B) ∧
      ∀ n ≥ j₀ + 36 * P.steps, ∀ f : A.face n,
        (∃ c, H '' A.closedFace n f ⊆ (P.stage P.steps).X.disk c) ∧
        Metric.diam ((u ∘ H) '' A.closedFace n f) ≤ ε / 2 := by
  obtain ⟨H, hh, hlabels, graph, _⟩ := realize_finite_cut_schedule P.stage P.steps j₀ A.carrier
    P.cut A.skeleton A.vertices A.skel_mono A.vert_mono P.carrier P.labels P.old g0 v0
    P.nextGraph P.nextPorts read
  have last : IsPLHomeomorphOn H A.carrier (P.stage P.steps).carrier := by
    rw [P.carrier]
    exact hh
  refine ⟨H, hh, hlabels, ?_⟩
  intro n hn f
  obtain ⟨c, sub⟩ := later_face_in_one_region A (P.stage P.steps) hn f last graph
  refine ⟨⟨c, sub⟩, Metric.diam_le_of_forall_dist_le (by linarith) ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact metric c _ (sub ⟨x, hx, rfl⟩) _ (sub ⟨y, hy, rfl⟩)

end RauzyN4.PlanarMesh

end OriginPlanarMeshEstimate
/- END PlanarMeshEstimate -/

/- BEGIN PlanarMeshGrid -/
section OriginPlanarMeshGrid

open Set Metric

namespace RauzyN4.PlanarMesh

def squareDomain : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

def gridCutOrder (m : ℕ) : List (GridCuts m) :=
  ((List.finRange (m - 1)).map Sum.inl) ++
    (List.finRange m).flatMap (fun i => (List.finRange (m - 1)).map (fun j => Sum.inr (i, j)))

/-- Actual adjacent endpoints of one partition of an old square side,
including both corners. Coordinates are always in the prescribed windows. -/
structure AxisGrid (m : ℕ) where
  x : Fin (m + 1) → ℝ
  first : x 0 = 0
  last : x (Fin.last m) = 1
  strict : StrictMono x
  gap : ∀ i : Fin m, x i.succ - x i.castSucc < (3 / 2 : ℝ) / m

private theorem add_grid_ends {m : ℕ} (hm : 0 < m)
    (p : Fin (m - 1) → ℝ)
    (hp : ∀ i, p i ∈ Ioo ((((i.val + 1 : ℕ) : ℝ) - 1 / 4) / m)
      ((((i.val + 1 : ℕ) : ℝ) + 1 / 4) / m)) :
    ∃ A : AxisGrid m, ∀ i : Fin (m - 1), A.x ⟨i.val + 1, by have := i.isLt; omega⟩ = p i := by
  classical
  have dm : (0 : ℝ) < m := by exact_mod_cast hm
  let x (j : Fin (m + 1)) : ℝ :=
    if h : j.val = 0 then 0 else if e : j.val = m then 1 else
      p ⟨j.val - 1, by have := j.isLt; omega⟩
  have x0 : x 0 = 0 := by simp [x]
  have x1 : x (Fin.last m) = 1 := by simp [x, Nat.ne_of_gt hm]
  have mid (i : Fin (m - 1)) : x ⟨i.val + 1, by have := i.isLt; omega⟩ = p i := by
    have hne : i.val + 1 ≠ m := by have := i.isLt; omega
    simp [x, hne]
  have window (j : Fin (m + 1)) : x j ∈ Ioo (((j.val : ℝ) - 1 / 4) / m)
      (((j.val : ℝ) + 1 / 4) / m) := by
    by_cases h : j.val = 0
    · have ej : j = 0 := Fin.ext h
      rw [ej, x0]
      constructor
      · apply (div_lt_iff₀ dm).mpr
        norm_num
      · apply (lt_div_iff₀ dm).mpr
        norm_num
    by_cases e : j.val = m
    · have ej : j = Fin.last m := Fin.ext e
      rw [ej, x1]
      constructor
      · apply (div_lt_iff₀ dm).mpr
        simp
        <;> linarith
      · apply (lt_div_iff₀ dm).mpr
        simp
        <;> linarith
    let i : Fin (m - 1) := ⟨j.val - 1, by have := j.isLt; omega⟩
    have eq : i.val + 1 = j.val := by dsimp [i]; omega
    have v := hp i
    rw [eq] at v
    have midj : x j = p i := by
      dsimp only [x]
      rw [dif_neg h, dif_neg e]
    rw [midj]
    exact v
  have adj (i : Fin m) : x i.castSucc < x i.succ ∧ x i.succ - x i.castSucc < (3 / 2 : ℝ) / m := by
    apply consecutive_window_gap (k := (i.val : ℝ)) dm (window i.castSucc)
    simpa only [Fin.val_succ, Nat.cast_add, Nat.cast_one] using window i.succ
  exact ⟨⟨x, x0, x1, Fin.strictMono_iff_lt_succ.mpr (fun i => (adj i).1), fun i => (adj i).2⟩, mid⟩

structure SquareGrid (m : ℕ) where
  columns : AxisGrid m
  rows : Fin m → AxisGrid m

def SquareGrid.box {m : ℕ} (G : SquareGrid m) (i j : Fin m) : Set (ℝ × ℝ) :=
  Icc (G.columns.x i.castSucc) (G.columns.x i.succ) ×ˢ
    Icc ((G.rows i).x j.castSucc) ((G.rows i).x j.succ)

/-- Assemble the complete coordinate grid on one old chart from the
distinct, globally fresh cuts of the original trial-tested schedule. -/
theorem choose_square_grid (m : ℕ) (hm : 0 < m) (forbidden : Finset ℝ) :
    ∃ (G : SquareGrid m) (p : GridCuts m → ℝ), Function.Injective p ∧
      (∀ c, p c ∉ forbidden) ∧
      (∀ i : Fin (m - 1), G.columns.x ⟨i.val + 1, by have := i.isLt; omega⟩ = p (.inl i)) ∧
      ∀ i : Fin m, ∀ j : Fin (m - 1), (G.rows i).x ⟨j.val + 1, by have := j.isLt; omega⟩ =
        p (.inr (i, j)) := by
  obtain ⟨p, inj, hp⟩ := staggered_grid_parameters m hm forbidden
  obtain ⟨cols, eqc⟩ := add_grid_ends hm (fun i => p (.inl i)) (fun i => (hp (.inl i)).1)
  choose rows eqr using fun i : Fin m =>
    add_grid_ends hm (fun j => p (.inr (i, j))) (fun j => (hp (.inr (i, j))).1)
  exact ⟨⟨cols, rows⟩, p, inj, fun c => (hp c).2, eqc, eqr⟩

private theorem AxisGrid.locate {m : ℕ} (A : AxisGrid m) (hm : 0 < m) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ∃ i : Fin m, t ∈ Icc (A.x i.castSucc) (A.x i.succ) := by
  classical
  let below := (Finset.univ : Finset (Fin (m + 1))).filter (fun i => A.x i ≤ t)
  have start : (0 : Fin (m + 1)) ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.first ▸ ht.1⟩
  have nonempty : below.Nonempty := ⟨_, start⟩
  let k := below.max' nonempty
  have hk : k ∈ below := Finset.max'_mem _ _
  have hkt : A.x k ≤ t := (Finset.mem_filter.mp hk).2
  by_cases top : k = Fin.last m
  · let i : Fin m := ⟨m - 1, by omega⟩
    have hi : i.succ = Fin.last m := Fin.ext (by dsimp [i]; omega)
    have et : t = 1 := le_antisymm ht.2 (by simpa [top, A.last] using hkt)
    refine ⟨i, ?_, ?_⟩
    · exact (A.strict.monotone (Fin.le_last i.castSucc)).trans (by simpa [top] using hkt)
    · rw [hi, A.last, et]
  · have hklt : k.val < m := by
      by_contra! e
      exact top (Fin.ext (by have := k.isLt; change k.val = m; omega))
    let i : Fin m := ⟨k.val, hklt⟩
    have cast : i.castSucc = k := Fin.ext rfl
    refine ⟨i, cast ▸ hkt, ?_⟩
    by_contra! h
    have nxt : i.succ ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.le⟩
    have bad : i.succ ≤ k := Finset.le_max' _ _ nxt
    change k.val + 1 ≤ k.val at bad
    omega

theorem SquareGrid.cover {m : ℕ} (G : SquareGrid m) (hm : 0 < m) {z : ℝ × ℝ}
    (hz : z ∈ squareDomain) : ∃ i j, z ∈ G.box i j := by
  obtain ⟨i, hi⟩ := G.columns.locate hm hz.1
  obtain ⟨j, hj⟩ := (G.rows i).locate hm hz.2
  exact ⟨i, j, hi, hj⟩

theorem SquareGrid.box_bounds {m : ℕ} (G : SquareGrid m) (i j : Fin m) {x y : ℝ × ℝ}
    (hx : x ∈ G.box i j) (hy : y ∈ G.box i j) :
    x ∈ squareDomain ∧ y ∈ squareDomain ∧ dist x y < (3 / 2 : ℝ) / m := by
  have inUnit (A : AxisGrid m) (k : Fin m) {a : ℝ} (h : a ∈ Icc (A.x k.castSucc) (A.x k.succ)) :
      a ∈ Icc (0 : ℝ) 1 := by
    rw [← A.first, ← A.last]
    exact ⟨(A.strict.monotone (Fin.zero_le _)).trans h.1,
      h.2.trans (A.strict.monotone (Fin.le_last _))⟩
  have gap (A : AxisGrid m) (k : Fin m) {a b : ℝ}
      (ha : a ∈ Icc (A.x k.castSucc) (A.x k.succ)) (hb : b ∈ Icc (A.x k.castSucc) (A.x k.succ)) :
      dist a b < (3 / 2 : ℝ) / m := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [ha.1, ha.2, hb.1, hb.2, A.gap k]
  exact ⟨⟨inUnit _ _ hx.1, inUnit _ _ hx.2⟩, ⟨inUnit _ _ hy.1, inUnit _ _ hy.2⟩,
    (show dist x y < _ from max_lt (gap _ _ hx.1 hy.1) (gap _ _ hx.2 hy.2))⟩

/-- Choose the order before any source cut is made; only the finitely
many transported old square charts and the requested tolerance enter. -/
theorem choose_order_for_all_grid_boxes {F M : Type*} [Finite F] [PseudoMetricSpace M]
    (q : F → (ℝ × ℝ) → M) (cont : ∀ f, ContinuousOn (q f) squareDomain) {ε : ℝ} (ep : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ ∀ (G : SquareGrid m) (i j : Fin m) (f : F) (x y : ℝ × ℝ),
      x ∈ G.box i j → y ∈ G.box i j → dist (q f x) (q f y) < ε / 2 := by
  classical
  letI := Fintype.ofFinite F
  have compact : IsCompact squareDomain := isCompact_Icc.prod isCompact_Icc
  choose d pos small using fun f => Metric.uniformContinuousOn_iff.mp
    (compact.uniformContinuousOn_of_continuous (cont f)) (ε / 2) (by linarith)
  have common (s : Finset F) : ∃ z : ℝ, 0 < z ∧ ∀ f ∈ s, z ≤ d f := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, zero_lt_one, by simp⟩
    | insert f s _ ih =>
      obtain ⟨z, hz, hb⟩ := ih
      refine ⟨min (d f) z, lt_min (pos f) hz, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with e | old
      · subst j
        exact min_le_left _ _
      · exact (min_le_right _ _).trans (hb _ old)
  obtain ⟨z, hz, hzall⟩ := common Finset.univ
  obtain ⟨m, hm⟩ := exists_nat_gt (max 1 ((3 / 2 : ℝ) / z))
  have h1 : (1 : ℝ) < m := (le_max_left _ _).trans_lt hm
  have hn : 1 < m := by exact_mod_cast h1
  have dm : (0 : ℝ) < m := by linarith
  have hwidth : (3 / 2 : ℝ) / m < z := by
    apply (div_lt_iff₀ dm).mpr
    have h := (div_lt_iff₀ hz).mp ((le_max_right _ _).trans_lt hm)
    linarith [mul_comm (m : ℝ) z]
  refine ⟨m, by omega, ?_⟩
  intro G i j f x y hx hy
  obtain ⟨xq, yq, hd⟩ := G.box_bounds i j hx hy
  exact small f x xq y yq ((hd.trans hwidth).trans_le (hzall f (Finset.mem_univ _)))

end RauzyN4.PlanarMesh

end OriginPlanarMeshGrid
/- END PlanarMeshGrid -/

/- BEGIN PlanarMeshTarget -/
section OriginPlanarMeshTarget

open Set

namespace RauzyN4.PlanarMesh

/-- The parent, both child carriers and the complete common segment of
an actual axis-aligned cut in an old square chart. -/
inductive RectangleEdit : Set (ℝ × ℝ) → Set (ℝ × ℝ) → Set (ℝ × ℝ) → Set (ℝ × ℝ) → Prop
  | vertical (l a r b t : ℝ) (la : l < a) (ar : a < r) (bt : b < t) :
      RectangleEdit (Icc l r ×ˢ Icc b t) (Icc l a ×ˢ Icc b t)
        (Icc a r ×ˢ Icc b t) ({a} ×ˢ Icc b t)
  | horizontal (l r b a t : ℝ) (lr : l < r) (ba : b < a) (atop : a < t) :
      RectangleEdit (Icc l r ×ˢ Icc b t) (Icc l r ×ˢ Icc b a)
        (Icc l r ×ˢ Icc a t) (Icc l r ×ˢ {a})

theorem RectangleEdit.exact_sets {D U V P : Set (ℝ × ℝ)} (e : RectangleEdit D U V P) :
    U ∪ V = D ∧ U ∩ V = P := by
  cases e <;> constructor <;> ext z <;>
    simp only [mem_union, mem_inter_iff, mem_prod, mem_Icc, mem_singleton_iff] <;> grind

/-- A real schedule is a finite binary tree. A cut can be inserted only
on its current parent, and the recursive calls have precisely its computed
child rectangles as their domains. The count is the number of leaf boxes. -/
inductive SquareSlicing (m : ℕ) (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ) : Set (ℝ × ℝ) → ℕ → Prop
  | box (i j : ℕ) (hi : i < m) (hj : j < m) :
      SquareSlicing m x y (Icc (x i) (x (i+1)) ×ˢ Icc (y i j) (y i (j+1))) 1
  | split {D U V P : Set (ℝ × ℝ)} {a b : ℕ} (edit : RectangleEdit D U V P)
      (left : SquareSlicing m x y U a) (right : SquareSlicing m x y V b) :
      SquareSlicing m x y D (a + b)

theorem build_square_slicing {m : ℕ} (hm : 0 < m) (x : ℕ → ℝ) (y : ℕ → ℕ → ℝ)
    (x0 : x 0 = 0) (xm : x m = 1) (y0 : ∀ i, y i 0 = 0) (ym : ∀ i, y i m = 1)
    (xs : ∀ a b, a < b → b ≤ m → x a < x b)
    (ys : ∀ i a b, a < b → b ≤ m → y i a < y i b) :
    SquareSlicing m x y squareDomain (m*m) := by
  have rows (i : ℕ) (hi : i < m) (d j : ℕ) (endAt : j+d+1 = m) :
      SquareSlicing m x y (Icc (x i) (x (i+1)) ×ˢ Icc (y i j) 1) (d+1) := by
    induction d generalizing j with
    | zero =>
      have last : j+1 = m := by omega
      simpa only [last, ym, Nat.zero_add] using SquareSlicing.box (x := x) (y := y) i j hi (by omega : j < m)
    | succ d ih =>
      have mid : y i (j+1) < 1 := by rw [← ym i]; exact ys _ _ _ (by omega) le_rfl
      have edit := RectangleEdit.horizontal (x i) (x (i+1)) (y i j) (y i (j+1)) 1
        (xs _ _ (by omega) (by omega)) (ys _ _ _ (by omega) (by omega)) mid
      have left := SquareSlicing.box (x := x) (y := y) i j hi (by omega : j < m)
      have right := ih (j+1) (by omega)
      have count : 1 + (d+1) = (d+1)+1 := by omega
      simpa only [count] using SquareSlicing.split edit left right
  have strip (i : ℕ) (hi : i < m) :
      SquareSlicing m x y (Icc (x i) (x (i+1)) ×ˢ Icc (0 : ℝ) 1) m := by
    have count : m-1+1 = m := by omega
    simpa only [y0, count] using rows i hi (m-1) 0 (by omega)
  have cols (d i : ℕ) (endAt : i+d+1 = m) :
      SquareSlicing m x y (Icc (x i) 1 ×ˢ Icc (0 : ℝ) 1) ((d+1)*m) := by
    induction d generalizing i with
    | zero =>
      have last : i+1 = m := by omega
      simpa only [last, xm, Nat.zero_add, one_mul] using strip i (by omega)
    | succ d ih =>
      have mid : x (i+1) < 1 := by rw [← xm]; exact xs _ _ (by omega) le_rfl
      have edit := RectangleEdit.vertical (x i) (x (i+1)) 1 0 1 (xs _ _ (by omega) (by omega)) mid zero_lt_one
      have right := ih (i+1) (by omega)
      have count : m + (d+1)*m = ((d+1)+1)*m := by ring
      simpa only [count] using SquareSlicing.split edit (strip i (by omega)) right
  have count : m-1+1 = m := by omega
  simpa only [x0, count, squareDomain] using cols (m-1) 0 (by omega)

def AxisGrid.atNat {m : ℕ} (A : AxisGrid m) (i : ℕ) := A.x ⟨min i m, by omega⟩

theorem SquareGrid.slicing {m : ℕ} (G : SquareGrid m) (hm : 0 < m) :
    ∃ y : ℕ → ℕ → ℝ, (∀ i : Fin m, ∀ j, y i.val j = (G.rows i).atNat j) ∧
      SquareSlicing m G.columns.atNat y squareDomain (m*m) := by
  let idx (i : ℕ) : Fin m := ⟨min i (m-1), by omega⟩
  let y (i j : ℕ) := (G.rows (idx i)).atNat j
  have first (A : AxisGrid m) : A.atNat 0 = 0 := by simpa [AxisGrid.atNat] using A.first
  have last (A : AxisGrid m) : A.atNat m = 1 := by simpa [AxisGrid.atNat, Fin.last] using A.last
  have strict (A : AxisGrid m) (a b : ℕ) (hab : a < b) (hb : b ≤ m) : A.atNat a < A.atNat b := by
    apply A.strict
    change min a m < min b m
    simpa only [Nat.min_eq_left (hab.le.trans hb), Nat.min_eq_left hb] using hab
  refine ⟨y, ?_, build_square_slicing hm G.columns.atNat y (first _) (last _)
    (fun i => first (G.rows (idx i))) (fun i => last (G.rows (idx i))) (strict _)
    (fun i => strict (G.rows (idx i)))⟩
  intro i j
  have eq : idx i.val = i := Fin.ext (Nat.min_eq_left (by have := i.isLt; omega))
  simp [y, eq]

end RauzyN4.PlanarMesh

end OriginPlanarMeshTarget
/- END PlanarMeshTarget -/

/- BEGIN PlanarMeshTargetSchedule -/
section OriginPlanarMeshTargetSchedule

open Set

namespace RauzyN4.PlanarMesh

structure RectEditData where
  parent : Set (ℝ × ℝ)
  left : Set (ℝ × ℝ)
  right : Set (ℝ × ℝ)
  segment : Set (ℝ × ℝ)
  edit : RectangleEdit parent left right segment

/-- Execution on a forest of currently present rectangles. A primitive
operation consumes one parent and leaves its two actual child rectangles.
Composition and keeping untouched siblings are the only other rules. -/
inductive RectExecution : List (Set (ℝ × ℝ)) → List RectEditData → List (Set (ℝ × ℝ)) → Prop
  | empty (L) : RectExecution L [] L
  | single (e : RectEditData) : RectExecution [e.parent] [e] [e.left, e.right]
  | append {L A B c d} : RectExecution L c A → RectExecution A d B → RectExecution L (c ++ d) B
  | inside {L A c} (s t : List (Set (ℝ × ℝ))) :
      RectExecution L c A → RectExecution (s ++ L ++ t) c (s ++ A ++ t)

theorem SquareSlicing.to_execution {m : ℕ} {x : ℕ → ℝ} {y : ℕ → ℕ → ℝ}
    {D : Set (ℝ × ℝ)} {n : ℕ} (tree : SquareSlicing m x y D n) :
    ∃ (ops : List RectEditData) (leaves : List (Set (ℝ × ℝ))),
      RectExecution [D] ops leaves ∧ ops.length + 1 = n ∧ leaves.length = n ∧
      ∀ A ∈ leaves, ∃ i < m, ∃ j < m,
        A = Icc (x i) (x (i+1)) ×ˢ Icc (y i j) (y i (j+1)) := by
  induction tree with
  | box i j hi hj =>
    refine ⟨[], [_], .empty _, rfl, rfl, ?_⟩
    intro A h
    have eq := List.mem_singleton.mp h
    exact ⟨i, hi, j, hj, eq⟩
  | @split D U V P a b edit _ _ ihU ihV =>
    obtain ⟨opU, leafU, runU, lenU, countU, boxesU⟩ := ihU
    obtain ⟨opV, leafV, runV, lenV, countV, boxesV⟩ := ihV
    let new : RectEditData := ⟨D, U, V, P, edit⟩
    have first : RectExecution [D] [new] [U,V] := .single new
    have left : RectExecution [U,V] opU (leafU ++ [V]) := by
      simpa using RectExecution.inside [] [V] runU
    have right : RectExecution (leafU ++ [V]) opV (leafU ++ leafV) := by
      simpa using RectExecution.inside leafU [] runV
    refine ⟨([new] ++ opU) ++ opV, leafU ++ leafV, (first.append left).append right, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · simpa only [List.length_append, countU, countV]
    · intro A h
      exact (List.mem_append.mp h).elim (boxesU A) (boxesV A)

/-- For the finite metric grid one obtains an actual ordered list of
exactly m*m-1 geometric cuts, each on a currently present rectangle. -/
theorem SquareGrid.finite_edits {m : ℕ} (G : SquareGrid m) (hm : 0 < m) :
    ∃ (ops : List RectEditData) (leaves : List (Set (ℝ × ℝ))),
      RectExecution [squareDomain] ops leaves ∧ ops.length = m*m-1 ∧ leaves.length = m*m ∧
      ∀ A ∈ leaves, ∃ i j : Fin m, A = G.box i j := by
  obtain ⟨y, rows, slicing⟩ := G.slicing hm
  obtain ⟨ops, leaves, run, len, count, which⟩ := slicing.to_execution
  refine ⟨ops, leaves, run, by omega, count, ?_⟩
  intro A ha
  obtain ⟨i, hi, j, hj, eq⟩ := which A ha
  let ii : Fin m := ⟨i, hi⟩
  let jj : Fin m := ⟨j, hj⟩
  refine ⟨ii, jj, ?_⟩
  have hrow : ∀ k, y i k = (G.rows ii).atNat k := rows ii
  rw [eq, hrow, hrow]
  simp only [SquareGrid.box, AxisGrid.atNat, Nat.min_eq_left hi.le, Nat.min_eq_left hj.le,
    Nat.min_eq_left (show i+1 ≤ m by omega), Nat.min_eq_left (show j+1 ≤ m by omega)] <;> rfl

end RauzyN4.PlanarMesh

end OriginPlanarMeshTargetSchedule
/- END PlanarMeshTargetSchedule -/

/- BEGIN PlanarMeshTrace -/
section OriginPlanarMeshTrace

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Finite I]

structure LiteralEdgeGraph (E I : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  vertices : Set E
  finite_vertices : vertices.Finite
  edge : I → Set E
  arc : I → ℝ → E
  chart : ∀ i, IsPLHomeomorphOn (arc i) (Icc 0 1) (edge i)
  meet : ∀ i j, i ≠ j → edge i ∩ edge j ⊆ vertices
  endpoints : ∀ i, edge i ∩ vertices ⊆ {arc i 0, arc i 1}

private theorem connected_edge (G : LiteralEdgeGraph E I) {Q : Set E} (c : IsConnected Q)
    (cover : Q ⊆ ⋃ i, G.edge i) (off : Disjoint Q G.vertices) : ∃ i, Q ⊆ G.edge i := by
  classical
  obtain ⟨x, hx⟩ := c.nonempty
  obtain ⟨i, hi⟩ := mem_iUnion.mp (cover hx)
  have closed (j : I) := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (G.chart j)).isPolyhedron.isClosed
  let rest := ⋃ j : {j : I // j ≠ i}, G.edge j.1
  have both : Q ⊆ G.edge i ∪ rest := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.mp (cover hy)
    by_cases e : j = i
    · exact Or.inl (e ▸ hj)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨j, e⟩, hj⟩)
  refine ⟨i, ?_⟩
  intro y hy
  by_contra hn
  obtain ⟨z, hz, zi, zr⟩ := isPreconnected_closed_iff.1 c.isPreconnected _ _ (closed i)
    (isClosed_iUnion_of_finite fun j : {j : I // j ≠ i} => closed j.1) both
    ⟨x, hx, hi⟩ ⟨y, hy, (both hy).resolve_left hn⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp zr
  exact disjoint_left.mp off hz (G.meet i j.1 (Ne.symm j.2) ⟨zi, hj⟩)

/-- Between consecutive literal vertex parameters, the entire closed
subarc is exactly one actual literal edge, including both endpoints. -/
theorem trace_between_vertices (G : LiteralEdgeGraph E I) {γ : ℝ → E}
    (cont : ContinuousOn γ (Icc 0 1)) (inj : InjOn γ (Icc 0 1))
    (inG : γ '' Icc 0 1 ⊆ ⋃ i, G.edge i) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1)
    (va : γ a ∈ G.vertices) (vb : γ b ∈ G.vertices)
    (gap : ∀ t ∈ Ioo a b, γ t ∉ G.vertices) : ∃ i, γ '' Icc a b = G.edge i := by
  have u : Icc a b ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha hb
  have v : Ioo a b ⊆ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self.trans u
  have c : IsConnected (γ '' Ioo a b) := (isConnected_Ioo hab).image _ (cont.mono v)
  have off : Disjoint (γ '' Ioo a b) G.vertices := by
    apply disjoint_left.mpr
    rintro _ ⟨t, ht, rfl⟩
    exact gap t ht
  obtain ⟨i, sub⟩ := connected_edge G c ((image_mono v).trans inG) off
  have edgeClosed := ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (G.chart i)).isPolyhedron.isClosed
  have whole : γ '' Icc a b ⊆ G.edge i := by
    have cu : closure (Ioo a b) ⊆ Icc (0 : ℝ) 1 := by rw [closure_Ioo hab.ne]; exact u
    simpa only [closure_Ioo hab.ne] using (cont.mono cu).image_closure.trans (closure_minimal sub edgeClosed)
  have ina : γ a ∈ γ '' Icc a b := ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩
  have inb : γ b ∈ γ '' Icc a b := ⟨b, ⟨hab.le, le_rfl⟩, rfl⟩
  have ne : γ a ≠ γ b := fun e => hab.ne (inj (u ⟨le_rfl, hab.le⟩) (u ⟨hab.le, le_rfl⟩) e)
  have ends : G.arc i 0 ∈ γ '' Icc a b ∧ G.arc i 1 ∈ γ '' Icc a b := by
    rcases G.endpoints i ⟨whole ina, va⟩ with l | l <;>
      rcases G.endpoints i ⟨whole inb, vb⟩ with r | r
    · exact False.elim (ne (l.trans r.symm))
    · exact ⟨l ▸ ina, r ▸ inb⟩
    · exact ⟨r ▸ inb, l ▸ ina⟩
    · exact False.elim (ne (l.trans r.symm))
  let inv := Function.invFunOn (G.arc i) (Icc (0 : ℝ) 1)
  let W := inv '' (γ '' Icc a b)
  have cw : IsPreconnected W := (isPreconnected_Icc.image _ (cont.mono u)).image _
    ((G.chart i).symm.isPiecewiseAffineOn.continuousOn.mono whole)
  have h0 : (0 : ℝ) ∈ W := ⟨_, ends.1, (G.chart i).bijOn.invOn_invFunOn.1 (by norm_num)⟩
  have h1 : (1 : ℝ) ∈ W := ⟨_, ends.2, (G.chart i).bijOn.invOn_invFunOn.1 (by norm_num)⟩
  refine ⟨i, Subset.antisymm whole ?_⟩
  intro z hz
  obtain ⟨t, ht, et⟩ := (G.chart i).bijOn.surjOn hz
  obtain ⟨y, hy, ey⟩ := cw.Icc_subset h0 h1 ht
  have yy : G.arc i (inv y) = y := (G.chart i).bijOn.invOn_invFunOn.2 (whole hy)
  exact (yy.symm.trans ((congrArg (G.arc i) ey).trans et)) ▸ hy

/-- Choose a whole initial literal edge of any simple side of the
existing target drawing pulled back into the source skeleton. No
density of the vertices in the reference metric is used. -/
theorem first_edge_of_trace (G : LiteralEdgeGraph E I) {γ : ℝ → E}
    (cont : ContinuousOn γ (Icc 0 1)) (inj : InjOn γ (Icc 0 1))
    (inG : γ '' Icc 0 1 ⊆ ⋃ i, G.edge i)
    (v0 : γ 0 ∈ G.vertices) (v1 : γ 1 ∈ G.vertices) :
    ∃ (b : ℝ) (i : I), 0 < b ∧ b ≤ 1 ∧ γ '' Icc 0 b = G.edge i := by
  classical
  let hits := Icc (0 : ℝ) 1 ∩ γ ⁻¹' G.vertices
  have finite : hits.Finite := Finite.of_finite_image (G.finite_vertices.subset
    (image_subset_iff.mpr fun _ hx => hx.2)) (inj.mono inter_subset_left)
  let pos := finite.toFinset.filter fun t => 0 < t
  have one : (1 : ℝ) ∈ pos := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr ⟨by norm_num, v1⟩, zero_lt_one⟩
  let b := pos.min' ⟨1, one⟩
  have member : b ∈ pos := Finset.min'_mem _ _
  obtain ⟨bh, hb⟩ := Finset.mem_filter.mp member
  have bHits : b ∈ hits := finite.mem_toFinset.mp bh
  have gap (t : ℝ) (ht : t ∈ Ioo 0 b) : γ t ∉ G.vertices := by
    intro hv
    have tpos : t ∈ pos := Finset.mem_filter.mpr ⟨finite.mem_toFinset.mpr
      ⟨⟨ht.1.le, ht.2.le.trans bHits.1.2⟩, hv⟩, ht.1⟩
    exact (not_le_of_gt ht.2) (Finset.min'_le _ _ tpos)
  obtain ⟨i, eq⟩ := trace_between_vertices G cont inj inG le_rfl hb bHits.1.2 v0 bHits.2 gap
  exact ⟨b, i, hb, bHits.1.2, eq⟩

end RauzyN4.PlanarMesh

end OriginPlanarMeshTrace
/- END PlanarMeshTrace -/

/- BEGIN PlanarMeshReadRegion -/
section OriginPlanarMeshReadRegion

open Set
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

structure PolygonWords (V F I : Type) where
  size : F → ℕ
  start : WordDart size → V
  edge : WordDart size → I
  two : ∀ {a b c}, b ≠ a → c ≠ a → edge b = edge a → edge c = edge a → b = c
  opposed : ∀ {a b}, b ≠ a → edge b = edge a →
    start b = start (wordNext size a) ∧ start (wordNext size b) = start a

def wordInclusion {F : Type} (size : F → ℕ) (s : Set F) :
    WordDart (fun f : s => size f.1) ↪ WordDart size where
  toFun d := ⟨d.1.1, d.2⟩
  inj' := by
    rintro ⟨⟨f, hf⟩, i⟩ ⟨⟨g, hg⟩, j⟩ e
    cases e
    rfl

/-- Restrict the *actual* oriented polygons after one geometric split.
The new tile index can be the subtype appearing in TileCut.wholeU or
TileCut.wholeV. All internal mate incidence is recomputed on that subtype. -/
def PolygonWords.select {V F I : Type} (w : PolygonWords V F I) (s : Set F) :
    PolygonWords V s I where
  size f := w.size f.1
  start d := w.start (wordInclusion w.size s d)
  edge d := w.edge (wordInclusion w.size s d)
  two := by
    intro a b c ba ca eb ec
    exact (wordInclusion w.size s).injective
      (w.two (fun e => ba ((wordInclusion w.size s).injective e))
        (fun e => ca ((wordInclusion w.size s).injective e)) eb ec)
  opposed := by
    intro a b ne eq
    exact w.opposed (fun e => ne ((wordInclusion w.size s).injective e)) eq

/-- Compute the entire drawn dart table for a fresh region from its
oriented words, literal edge IDs and cyclically ordered bottom chain.
The boundary is identified by its full one-occurrence side list.
Internal-edge rim incidence is a conclusion of the graph intersections. -/
theorem drawing_from_region_words {V F I : Type} (w : PolygonWords V F I)
    (G : LiteralEdgeGraph MeshPlane I) (place : V → MeshPlane)
    (cell : F → Set MeshPlane) (D K : Set MeshPlane)
    (p : (Fin 3 → ℝ) → MeshPlane) (pl : IsPLHomeomorphOn p (stdSimplex ℝ (Fin 3)) D)
    (R : Set I) (rimeq : p '' stdSimplexBoundary 2 = ⋃ i : R, G.edge i.1)
    (single : ∀ i ∈ R, ∀ a b, w.edge a = i → w.edge b = i → a = b)
    (ksub : K ⊆ D) (vk : ∀ v, place v ∈ K)
    (ek : ∀ d, G.edge (w.edge d) ⊆ K) (ec : ∀ d, G.edge (w.edge d) ⊆ cell d.1)
    (tail : ∀ d, place (w.start d) ∈ G.edge (w.edge d))
    (head : ∀ d, place (w.start (wordNext w.size d)) ∈ G.edge (w.edge d))
    (ev : ∀ d, G.edge (w.edge d) ∩ G.vertices ⊆
      {place (w.start d), place (w.start (wordNext w.size d))})
    {n : ℕ} (bottom : Fin n → WordDart w.size) (bi : Function.Injective bottom)
    (onRim : ∀ i, w.edge (bottom i) ∈ R) (vv : Fin (n + 1) → V)
    (vstart : ∀ i, w.start (bottom i) = vv i.castSucc)
    (vend : ∀ i, w.start (wordNext w.size (bottom i)) = vv i.succ) :
    ∃ (tbl : DiskDarts V F (OtherDart bottom) n) (Y : DrawnDisk MeshPlane tbl)
      (key : (Fin n ⊕ OtherDart bottom) ≃ WordDart w.size),
      Y.disk = D ∧ Y.rim = p '' stdSimplexBoundary 2 ∧ Y.skeleton = K ∧
      Y.cell = cell ∧ Y.place = place ∧ tbl.rim = vv ∧
      (∀ i, key (.inl i) = bottom i) ∧ (∀ d, Y.side d = G.edge (w.edge (key d))) ∧
      (∀ d, tbl.tail d = w.start (key d)) ∧ (∀ d, tbl.head d = w.start (wordNext w.size (key d))) ∧
      (∀ j, tbl.mate j = j ↔ ∀ a, w.edge a = w.edge j.1 → a = j.1) := by
  classical
  obtain ⟨key, tbl, ki, kj, dt, dh, df, rim, mate, fixed⟩ :=
    make_disk_darts_from_face_words w.size w.start w.edge w.two w.opposed bottom bi
      (fun i d h => single _ (onRim i) d (bottom i) h rfl) vv vstart vend
  let Y : DrawnDisk MeshPlane tbl := {
    disk := D, rim := p '' stdSimplexBoundary 2, skeleton := K, chart := p,
    chart_pl := pl, chart_rim := rfl, place := place, cell := cell,
    side := fun d => G.edge (w.edge (key d)), vertex_mem := vk, skeleton_sub := ksub,
    side_poly := fun d => ((isPLBall_Icc zero_lt_one).of_isPLHomeomorphOn (G.chart _)).isPolyhedron,
    side_conn := by
      intro d
      rw [← (G.chart (w.edge (key d))).image_eq]
      exact isPreconnected_Icc.image _ (G.chart _).isPiecewiseAffineOn.continuousOn,
    tail_mem := by intro d; rw [dt]; exact tail _,
    head_mem := by intro d; rw [dh]; exact head _,
    side_sub := fun d => ek (key d),
    side_cell := by intro d; rw [df]; exact ec _,
    same_side := by intro j _; rw [kj, kj, mate],
    internal_rim := by
      intro j moved z hz hr
      change z ∈ G.edge (w.edge (key (.inr j))) at hz
      rw [kj] at hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (rimeq.subset hr)
      have ne : w.edge j.1 ≠ i.1 := by
        intro e
        apply moved ((fixed j).mpr ?_)
        intro a ha
        exact single _ i.2 a j.1 (ha.trans e) e
      have hzv := G.meet _ _ ne ⟨hz, hi⟩
      rw [dt, dh, kj]
      exact ev j.1 ⟨hz, hzv⟩ }
  exact ⟨tbl, Y, key, rfl, rfl, rfl, rfl, rfl, rim, ki, fun _ => rfl, dt, dh, fixed⟩

/-- The ordered genuine descendants of an old interval in its own chart. -/
structure EdgeChildren {E I : Type*} (oldArc : ℝ → E) (deep : I → Set E) where
  n : ℕ
  enough : 3 ≤ n
  x : Fin (n + 1) → ℝ
  first : x 0 = 0
  last : x (Fin.last n) = 1
  strict : StrictMono x
  index : Fin n → I
  read : ∀ i, deep (index i) = oldArc '' Icc (x i.castSucc) (x i.succ)

/-- Select a whole child edge inside the relative interior of a pulled
back auxiliary side. The child is taken from the genuine ordered list
of descendants of a whole old edge found by tracing the side itself. -/
theorem gate_on_traced_side {E I J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Finite I] (G : LiteralEdgeGraph E I) {γ : ℝ → E}
    (cont : ContinuousOn γ (Icc 0 1)) (inj : InjOn γ (Icc 0 1))
    (inG : γ '' Icc 0 1 ⊆ ⋃ i, G.edge i) (v0 : γ 0 ∈ G.vertices) (v1 : γ 1 ∈ G.vertices)
    (deep : J → Set E) (children : ∀ i, EdgeChildren (G.arc i) deep) :
    ∃ j, deep j ⊆ γ '' Ioo 0 1 := by
  obtain ⟨b, i, hb, hb1, trace⟩ := first_edge_of_trace G cont inj inG v0 v1
  let C := children i
  let k : Fin C.n := ⟨1, by have := C.enough; omega⟩
  have a : 0 < C.x k.castSucc := by
    rw [← C.first]
    exact C.strict (show (0 : Fin (C.n + 1)) < k.castSucc by change 0 < 1; decide)
  have z : C.x k.succ < 1 := by
    rw [← C.last]
    apply C.strict
    change 2 < C.n
    have := C.enough
    omega
  refine ⟨C.index k, ?_⟩
  rw [C.read]
  rintro x ⟨t, ht, rfl⟩
  have ht0 := a.trans_le ht.1
  have ht1 := ht.2.trans_lt z
  have hti : t ∈ Icc (0 : ℝ) 1 := ⟨ht0.le, ht1.le⟩
  have hi := (G.chart i).bijOn.mapsTo hti
  have hv : G.arc i t ∉ G.vertices := by
    intro h
    rcases G.endpoints i ⟨hi, h⟩ with h | h
    · exact ht0.ne' ((G.chart i).bijOn.injOn hti (by norm_num) h)
    · exact ht1.ne ((G.chart i).bijOn.injOn hti (by norm_num) h)
  obtain ⟨r, hr, er⟩ := trace.symm.subset hi
  have r0 : r ≠ 0 := by rintro rfl; exact hv (er ▸ v0)
  have r1 : r ≠ 1 := by rintro rfl; exact hv (er ▸ v1)
  exact ⟨r, ⟨lt_of_le_of_ne hr.1 (Ne.symm r0), lt_of_le_of_ne (hr.2.trans hb1) r1⟩, er⟩

end RauzyN4.PlanarMesh

end OriginPlanarMeshReadRegion
/- END PlanarMeshReadRegion -/

/- BEGIN PlanarMeshEdgeSplitting -/
section OriginPlanarMeshEdgeSplitting

open Set
open scoped BigOperators

namespace RauzyN4.PlanarMesh

/-- The nine-level support witness cannot cover two distinct old
zero-cells. The ambient parent can be chosen separately for each child. -/
theorem distinct_endpoints_separated {X : Type*} (v : X → Set X) {a b : X}
    (ab : a ≠ b) (a0 : v a = {a}) (b0 : v b = {b}) {B : Set X}
    (star : ∃ w, ∀ x ∈ B, w ∈ v x) : ¬(a ∈ B ∧ b ∈ B) := by
  rintro ⟨ha, hb⟩
  obtain ⟨w, hw⟩ := star
  have wa : w = a := Set.mem_singleton_iff.mp (a0.subset (hw a ha))
  have wb : w = b := Set.mem_singleton_iff.mp (b0.subset (hw b hb))
  exact ab (wa.symm.trans wb)

/-- Count the ordered *actual* edges. If the list has only one edge,
its own incident body would contain both of the old endpoint vertices. -/
theorem at_least_two_after_nine {X : Type*} (n : ℕ) (x : Fin (n+1) → X)
    (distinct : x 0 ≠ x (Fin.last n)) (body : Fin n → Set X)
    (left : ∀ i, x i.castSucc ∈ body i) (right : ∀ i, x i.succ ∈ body i)
    (sep : ∀ i, ¬(x 0 ∈ body i ∧ x (Fin.last n) ∈ body i)) : 2 ≤ n := by
  by_contra! h
  have cases' : n = 0 ∨ n = 1 := by omega
  rcases cases' with e | e
  · subst n
    exact distinct (congrArg x (Fin.ext rfl))
  · subst n
    exact sep 0 ⟨left 0, right 0⟩

/-- The ordered children of distinct consecutive parent subedges
concatenate, so their counts add. This yields the actual doubling rate. -/
theorem exponential_edge_count (N : ℕ → ℕ) (start : 1 ≤ N 0)
    (children : ∀ k, Fin (N k) → ℕ) (two : ∀ k i, 2 ≤ children k i)
    (count : ∀ k, N (k+1) = ∑ i, children k i) : ∀ k, 2^k ≤ N k := by
  intro k
  induction k with
  | zero => simpa using start
  | succ k ih =>
    have grow : N k * 2 ≤ ∑ i, children k i := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (N k))))
        (f := fun _ => (2 : ℕ)) (g := children k) (fun i _ => two k i)
      simpa using h
    rw [pow_succ, count]
    exact (Nat.mul_le_mul_right 2 ih).trans grow

end RauzyN4.PlanarMesh

end OriginPlanarMeshEdgeSplitting
/- END PlanarMeshEdgeSplitting -/

/- BEGIN PlanarMeshRealization -/
section OriginPlanarMeshRealization

open Set Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.PlanarMesh

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Fintype F]

/-- The target record only names old chart boxes, their common-edge
incidences, and the order of their geometric edits. It has no source
tile correspondence or resulting self-homeomorphism as a field. -/
structure ChartGridTarget (A : SurfaceLevels E) (q : F → (ℝ × ℝ) → E)
    (keptLabels : Set (Set E)) (m : ℕ) where
  plan : CutPlan A
  labels : plan.labels = keptLabels
  edits : plan.steps = Fintype.card F * (m*m - 1)
  grid : F → SquareGrid m
  box : ∀ c : (plan.stage plan.steps).C, ∃ (f : F) (i j : Fin m),
    (plan.stage plan.steps).X.disk c = q f '' (grid f).box i j

/-- One particular finite drawing for an arbitrary tolerance, common to
all future levels and all original labels. The target input presents the
explicit grids on the old patch. The source input reads uncut local
polygon tables at the literal levels; it is independent of any choice
of future crosscut or mesh-realizing map. -/
theorem finite_planar_realization {M : Type*} [PseudoMetricSpace M] (A : SurfaceLevels E)
    (q : F → (ℝ × ℝ) → E) (u : E → M) (cont : ∀ f, ContinuousOn (u ∘ q f) squareDomain)
    (keptLabels : Set (Set E)) (j₀ : ℕ)
    (target : ∀ m : ℕ, 2 ≤ m → ChartGridTarget A q keptLabels m)
    (start : ∀ m (hm : 2 ≤ m), ((target m hm).plan.stage 0).graph ⊆ A.skeleton j₀ ∧
      ((target m hm).plan.stage 0).ports ⊆ A.vertices j₀)
    (read : ∀ m (hm : 2 ≤ m), let P := (target m hm).plan;
      ∀ k (hk : k < P.steps) (H : E → E), IsPLHomeomorphOn H A.carrier A.carrier →
        (∀ B ∈ keptLabels, H '' B = B) → (P.stage k).graph ⊆ H '' A.skeleton (j₀ + 36*k) →
        (P.stage k).ports ⊆ H '' A.vertices (j₀ + 36*k) →
        Nonempty (ReadCut (P.cut k hk) H (A.skeleton (j₀ + 36*(k+1))) (A.vertices (j₀ + 36*(k+1)))))
    {ε : ℝ} (ep : 0 < ε) :
    ∃ m : ℕ, 2 ≤ m ∧ ∃ H : E → E, IsPLHomeomorphOn H A.carrier A.carrier ∧
      (∀ B ∈ keptLabels, H '' B = B) ∧
      ∀ n ≥ j₀ + 36 * (Fintype.card F * (m*m - 1)), ∀ f : A.face n,
        Metric.diam ((u ∘ H) '' A.closedFace n f) ≤ ε / 2 ∧
        Metric.diam ((u ∘ H) '' A.closedFace n f) < ε := by
  obtain ⟨m, hm, bound⟩ := choose_order_for_all_grid_boxes (fun f => u ∘ q f) cont ep
  let B := target m hm
  have metric (c : (B.plan.stage B.plan.steps).C) (x : E) (hx : x ∈ (B.plan.stage B.plan.steps).X.disk c)
      (y : E) (hy : y ∈ (B.plan.stage B.plan.steps).X.disk c) : dist (u x) (u y) ≤ ε/2 := by
    obtain ⟨f, i, j, box⟩ := B.box c
    obtain ⟨v, hv, rfl⟩ := box.subset hx
    obtain ⟨w, hw, rfl⟩ := box.subset hy
    exact (bound (B.grid f) i j f v w hv hw).le
  obtain ⟨H, hh, labels, later⟩ := mesh_of_finite_cut_plan A B.plan j₀ u ep
    (start m hm).1 (start m hm).2
    (fun k hk g hg keep graph ports => read m hm k hk g hg
      (fun p hp => keep p (B.labels.symm.subset hp)) graph ports) metric
  refine ⟨m, hm, H, hh, fun p hp => labels p (B.labels.symm.subset hp), ?_⟩
  intro n hn f
  have bound' := (later n (by simpa only [B.edits] using hn) f).2
  exact ⟨bound', bound'.trans_lt (by linarith)⟩

end RauzyN4.PlanarMesh

end OriginPlanarMeshRealization
/- END PlanarMeshRealization -/
