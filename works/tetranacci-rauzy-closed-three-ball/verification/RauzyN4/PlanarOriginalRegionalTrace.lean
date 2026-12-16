import RauzyN4.PlanarOriginalFixedReference
import Mathlib.Data.Finset.Sort

/-! Ordered complete global edges along an arbitrary current target
side, read after the inverse of the current common map. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalRegionalTrace
open PlanarMesh PlanarOriginalWallLevels PlanarOriginalWallRegions
open PlanarOriginalFixedReference R148ActualSphereCompactification
open BingPhysicalColouredTileTransport BingLiteralPLFrameRealization R148LiteralFrameRealization

set_option autoImplicit false

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem port_in (b : Bool) : portParam b ∈ Icc (0:ℝ) 1 := by cases b <;> norm_num [portParam]

private theorem endpoints_of_ports {P : ℝ → Prop}
    (h : ∀ b : Bool, P (portParam b)) : P 0 ∧ P 1 :=
  ⟨h false,h true⟩

def edgeGraph (T : MeshPatch E) : LiteralEdgeGraph E T.I := by
  letI := T.fI
  exact {
    edge := T.X.side, arc := T.X.arc, chart := T.X.arc_pl,
    vertices := T.ports,
    finite_vertices := (finite_range (fun q : T.I × Bool => T.X.arc q.1 (portParam q.2))).subset
      (fun _ ⟨i,b,eq⟩ => ⟨(i,b),eq.symm⟩),
    meet := by
      intro i j ne x hx
      obtain ⟨s,hs,es⟩ := (T.X.arc_pl i).bijOn.surjOn hx.1
      obtain ⟨t,ht,et⟩ := (T.X.arc_pl j).bijOn.surjOn hx.2
      obtain ⟨⟨b,eb⟩,_⟩ := T.X.edge_inter i j ne s hs t ht (es.trans et.symm)
      exact ⟨i,b,es.symm.trans (congrArg (T.X.arc i) eb)⟩,
    endpoints := by
      rintro i x ⟨hxi,j,b,rfl⟩
      obtain ⟨s,hs,es⟩ := (T.X.arc_pl i).bijOn.surjOn hxi
      have endpoint : ∃ a, s=portParam a := by
        by_cases e : i=j
        · subst j
          exact ⟨b,(T.X.arc_pl i).bijOn.injOn hs (port_in b) es⟩
        exact (T.X.edge_inter i j e s hs _ (port_in b) es).1
      obtain ⟨a,rfl⟩ := endpoint
      rw [←es]
      cases a <;> simp [portParam] }

/-- The knots are exactly the inverse images of the finite literal
vertex census; every consecutive interval has the full carrier of its edge. -/
structure SideWord {I : Type} (G : LiteralEdgeGraph E I) (γ : ℝ → E) where
  n : ℕ
  nonempty : 0 < n
  knot : Fin (n+1) → ℝ
  strict : StrictMono knot
  first : knot 0 = 0
  last : knot (Fin.last n) = 1
  allVertices : ∀ t ∈ Icc (0:ℝ) 1, γ t ∈ G.vertices ↔ ∃ i, knot i=t
  edge : Fin n → I
  whole : ∀ i, γ '' Icc (knot i.castSucc) (knot i.succ) = G.edge (edge i)
  noRepeat : Function.Injective edge

theorem trace_all {I : Type} [Finite I] (G : LiteralEdgeGraph E I) (γ : ℝ → E)
    (cont : ContinuousOn γ (Icc 0 1)) (inj : InjOn γ (Icc 0 1))
    (inG : γ '' Icc 0 1 ⊆ ⋃ i, G.edge i) (v0 : γ 0 ∈ G.vertices) (v1 : γ 1 ∈ G.vertices) :
    Nonempty (SideWord G γ) := by
  classical
  let hits := Icc (0:ℝ) 1 ∩ γ ⁻¹' G.vertices
  have fin : hits.Finite := Finite.of_finite_image (G.finite_vertices.subset
    (image_subset_iff.mpr fun _ h => h.2)) (inj.mono inter_subset_left)
  let s := fin.toFinset
  have z : (0:ℝ)∈s := fin.mem_toFinset.mpr ⟨by norm_num,v0⟩
  have o : (1:ℝ)∈s := fin.mem_toFinset.mpr ⟨by norm_num,v1⟩
  have count : 2 ≤ s.card := by
    have hsub : ({0,1} : Finset ℝ) ⊆ s := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact z
      · rcases Finset.mem_singleton.mp hx with rfl
        exact o
    simpa using Finset.card_le_card hsub
  let n := s.card-1
  have hn : s.card = n+1 := by dsimp [n]; omega
  let ord := s.orderIsoOfFin hn
  let t (i : Fin (n+1)) := (ord i).val
  have mono : StrictMono t := fun _ _ h => ord.strictMono h
  have hit (a : Fin (n+1)) : t a ∈ hits := fin.mem_toFinset.mp (ord a).property
  have onto (x : ℝ) (hx : x ∈ s) : ∃ i, t i=x := by
    obtain ⟨i,hi⟩ := ord.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  obtain ⟨i0,ei0⟩ := onto 0 z
  obtain ⟨i1,ei1⟩ := onto 1 o
  have first : t 0=0 := le_antisymm (ei0 ▸ mono.monotone (Fin.zero_le i0)) (hit 0).1.1
  have last : t (Fin.last n)=1 := le_antisymm (hit _).1.2 (ei1 ▸ mono.monotone (Fin.le_last i1))
  have read (a : Fin n) : ∃ i, γ '' Icc (t a.castSucc) (t a.succ) = G.edge i := by
    apply trace_between_vertices G cont inj inG (hit _).1.1 (mono (Fin.castSucc_lt_succ (i := a))) (hit _).1.2
      (hit _).2 (hit _).2
    intro x h hx
    have hxI : x ∈ Icc (0:ℝ) 1 :=
      ⟨(hit a.castSucc).1.1.trans h.1.le,h.2.le.trans (hit a.succ).1.2⟩
    obtain ⟨b,rfl⟩ := onto x (fin.mem_toFinset.mpr ⟨hxI,hx⟩)
    have h0 := mono.lt_iff_lt.mp h.1
    have h1 := mono.lt_iff_lt.mp h.2
    change a.val < b.val at h0
    change b.val < a.val+1 at h1
    omega
  choose e he using read
  have earlier (i j : Fin n) (lt : i<j) : e i ≠ e j := by
    intro same
    have separated : t i.succ ≤ t j.castSucc := mono.monotone
      (show i.succ ≤ j.castSucc from Nat.succ_le_of_lt lt)
    have image : γ (t i.castSucc) ∈ γ '' Icc (t j.castSucc) (t j.succ) := by
      rw [he j,←same,←he i]
      exact ⟨_,⟨le_rfl,(mono (Fin.castSucc_lt_succ (i := i))).le⟩,rfl⟩
    obtain ⟨x,hx,ex⟩ := image
    have eq := inj ⟨(hit j.castSucc).1.1.trans hx.1,hx.2.trans (hit j.succ).1.2⟩ (hit i.castSucc).1 ex
    exact (not_lt_of_ge (eq ▸ hx.1)) ((mono (Fin.castSucc_lt_succ (i := i))).trans_le separated)
  refine ⟨⟨n,by dsimp [n]; omega,t,mono,first,last,?_,e,he,?_⟩⟩
  · intro x hx
    exact ⟨fun h => onto x (fin.mem_toFinset.mpr ⟨hx,h⟩),fun ⟨i,ei⟩ => ei ▸ (hit i).2⟩
  · intro i j h
    rcases lt_trichotomy i j with lt | eq | gt
    · exact (earlier i j lt h).elim
    · exact eq
    · exact (earlier j i gt h.symm).elim

private theorem trace_patch_all (P : MeshPatch E) (γ : ℝ → E)
    (cont : ContinuousOn γ (Icc 0 1)) (inj : InjOn γ (Icc 0 1))
    (inG : γ '' Icc 0 1 ⊆ P.graph)
    (ends : γ 0 ∈ P.ports ∧ γ 1 ∈ P.ports) :
    Nonempty (SideWord (edgeGraph P) γ) := by
  letI := P.fI
  exact trace_all (edgeGraph P) γ cont inj inG ends.1 ends.2

def rawPatch (d n : ℕ) : MeshPatch E3 := by
  letI := finite_wall_faces g d n
  exact PlanarOriginalGlobalPatch.patch (fun w : WallFace g d n => w.val) Subtype.val_injective

def toRaw (d n : ℕ) : E3 ≃ₜ E3 := (position d).trans (coords g (d+8+n))

private theorem raw_mem (d n : ℕ) {x : E3} (hx : x ∈ (A d).carrier) :
    toRaw d n x ∈ (rawPatch d n).carrier := by
  obtain ⟨f,hf⟩ := mem_iUnion.mp ((wall_cover BingActualInitialPLRealization.ambientInitial_advances d n).symm.subset hx)
  exact mem_iUnion.mpr ⟨f,hf⟩

theorem raw_graph (d n : ℕ) {x : E3} (hx : x ∈ (A d).skeleton n) :
    toRaw d n x ∈ (rawPatch d n).graph := by
  obtain ⟨f,hat⟩ := mem_iUnion.mp (raw_mem d n hx.1)
  have eq : planeEuclideanHomeomorph.symm (toRaw d n x) =
      R148ActualStoppedHierarchy.level g (d+8+n) (position d x) :=
    planeEuclideanHomeomorph.symm_apply_apply _
  have low : toRaw d n x ∈ physicalSkeleton 3 2 := by
    change planeEuclideanHomeomorph.symm (toRaw d n x) ∈ R148LiteralFrameRealization.skeleton 3 2
    rw [eq]
    exact hx.2
  obtain ⟨e,he⟩ := mem_iUnion.mp ((PlanarOriginalGlobalPatch.rim_by_whole_edges f.val).subset ⟨low,hat⟩)
  exact mem_iUnion.mpr ⟨⟨e.val,⟨f,e.property⟩⟩,he⟩

theorem raw_ports (d n : ℕ) {x : E3} (hx : x ∈ (A d).vertices n) :
    toRaw d n x ∈ (rawPatch d n).ports := by
  have eq : planeEuclideanHomeomorph.symm (toRaw d n x) =
      R148ActualStoppedHierarchy.level g (d+8+n) (position d x) :=
    planeEuclideanHomeomorph.symm_apply_apply _
  have low : toRaw d n x ∈ physicalSkeleton 3 1 := by
    change planeEuclideanHomeomorph.symm (toRaw d n x) ∈ R148LiteralFrameRealization.skeleton 3 1
    rw [eq]
    exact hx.2
  have graph := raw_graph d n (x := x) ⟨hx.1,Nat.lt_trans hx.2 (by decide : 1<2)⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp graph
  have ends := (PlanarOriginalGlobalPatch.interval_data i.val).choose_spec.2
  rcases ends.subset ⟨low,hi⟩ with h | h
  · exact ⟨i,false,h⟩
  · exact ⟨i,true,h⟩

set_option maxRecDepth 4000 in
/-- The curve is prescribed by the actual target side, with the given
current H inverted only on the finite reference carrier. -/
theorem actual_side_word (d n : ℕ) (T : MeshPatch E3) (i : T.I) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (carrier : T.carrier = (A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton n) (ports : T.ports ⊆ H '' (A d).vertices n) :
    Nonempty (SideWord (edgeGraph (rawPatch d n))
      (toRaw d n ∘ Function.invFunOn H (A d).carrier ∘ T.X.arc i)) := by
  letI := (rawPatch d n).fI
  let a := T.X.arc i
  let inv := Function.invFunOn H (A d).carrier
  let q := toRaw d n
  have ha := T.X.arc_pl i
  have ig (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ T.graph := mem_iUnion.mpr ⟨i,ha.bijOn.mapsTo ht⟩
  have inside : MapsTo a (Icc 0 1) (A d).carrier := fun t ht => carrier.subset (T.graph_carrier (ig t ht))
  have pull {S : Set E3} (sk : S ⊆ (A d).carrier) {y : E3} (hy : y ∈ H '' S) : inv y ∈ S := by
    obtain ⟨x,hx,rfl⟩ := hy
    have undo : inv (H x) = x := home.bijOn.invOn_invFunOn.1 (sk hx)
    rw [undo]
    exact hx
  have pts : (A d).vertices n ⊆ (A d).carrier := fun _ h => h.1
  have vertex (b : Bool) : q (inv (a (portParam b))) ∈ (rawPatch d n).ports :=
    raw_ports d n (pull pts (ports ⟨i,b,rfl⟩))
  have endpoints := @endpoints_of_ports
    (fun t => q (inv (a t)) ∈ (rawPatch d n).ports) vertex
  apply trace_patch_all (rawPatch d n) (q ∘ inv ∘ a)
  · exact q.continuous.continuousOn.comp
      (home.symm.isPiecewiseAffineOn.continuousOn.comp ha.isPiecewiseAffineOn.continuousOn inside)
      (mapsTo_univ _ _)
  · exact q.injective.injOn.comp (home.symm.bijOn.injOn.comp ha.bijOn.injOn inside) (mapsTo_univ _ _)
  · rintro _ ⟨t,ht,rfl⟩
    exact raw_graph d n (pull ((A d).skel_in n) (graph (ig t ht)))
  · change q (inv (a 0)) ∈ (rawPatch d n).ports ∧
      q (inv (a 1)) ∈ (rawPatch d n).ports
    exact endpoints

end RauzyN4.PlanarOriginalRegionalTrace
