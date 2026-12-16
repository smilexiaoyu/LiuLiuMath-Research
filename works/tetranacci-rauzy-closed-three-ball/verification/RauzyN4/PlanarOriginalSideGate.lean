import RauzyN4.PlanarOriginalRegionalTrace
import RauzyN4.PlanarOriginalRegionalSupport

/-! Whole gates on both arbitrary restarted target sides. All coordinates
and all fine edge IDs are those of the fixed canonical wall tower. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalSideGate
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalWallRegions
open PlanarOriginalRegionalTrace PlanarOriginalRegionalSupport
open R148LiteralFrameRealization R148ActualStoppedHierarchy R148ActualSphereCompactification
open BingLiteralPLFrameRealization BingActualInitialPLRealization BingPhysicalColouredTileTransport
open R148AmbientMacroCover R148SteppedSurfaceProjection
set_option autoImplicit false
set_option maxHeartbeats 6000000

abbrev EdgeAt (d n : ℕ) := (rawPatch d n).I
def edgeRow (d n : ℕ) (i : EdgeAt d n) : Row 1 := i.val
def nameAt (d n : ℕ) (x : E3) := name 3 (R148ActualStoppedHierarchy.level g (d+8+n) (position d x))
def edgeSet (d n : ℕ) (i : EdgeAt d n) := position d ⁻¹' oldSet g (d+8+n) (edgeRow d n i).val

theorem mem_edgeSet (d n : ℕ) (i : EdgeAt d n) (x : E3) :
    toRaw d n x∈(rawPatch d n).X.side i ↔ x∈edgeSet d n i := by
  change ((edgeRow d n i).val ⊆ name 3 (planeEuclideanHomeomorph.symm (toRaw d n x))) ↔ _
  have eq : planeEuclideanHomeomorph.symm (toRaw d n x) =
      R148ActualStoppedHierarchy.level g (d+8+n) (position d x) := planeEuclideanHomeomorph.symm_apply_apply _
  rw [eq]
  rfl

theorem point_row (d n : ℕ) (x : E3) (hx : x∈(A d).vertices n) :
    oldSet g (d+8+n) (nameAt d n x)={position d x} := by
  let k := d+8+n
  have low : rank (nameAt d n x)<1 := hx.2
  let r : Row 0 := ⟨nameAt d n x,⟨_,rfl⟩,by omega⟩
  let h := (BingFrameGeometryFromIntrinsicCells.physicalRowHomeomorph 3 0 r).trans
    (sourceGeometry.chart 0 (by decide) r).symm
  have transfer (y : E3) (hy : y∈oldSet g k r.val) : coords g k y∈physicalCommon 3 r.val := by
    change r.val⊆name 3 (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph _))
    rw [Homeomorph.symm_apply_apply]
    exact hy
  have self : position d x∈oldSet g k r.val := fun _ h => h
  apply Subset.antisymm
  · intro y hy
    apply mem_singleton_iff.mpr
    apply (coords g k).injective
    exact congrArg Subtype.val (h.injective (Subsingleton.elim (h ⟨coords g k y,transfer y hy⟩)
      (h ⟨coords g k (position d x),transfer _ self⟩)))
  · exact singleton_subset_iff.mpr self

private theorem row_root (r : Row 1) : ∃ p∈r.val, ValidFacet p.1 p.2 := by
  obtain ⟨x,hx⟩ := r.property.1
  have cover : x∈⋃ p,body 3 p := by rw [iUnion_body]; trivial
  obtain ⟨p,hp⟩ := mem_iUnion.mp cover
  exact ⟨p,hx ▸ (show p∈name 3 x from hp),((mem_body_iff 3 p x).mp hp).1⟩

/-- An entire fine edge cannot contain two distinct nine-level-old vertices. -/
theorem edge_excludes (d n : ℕ) (i : EdgeAt d (n+9)) {x y : E3}
    (vx : x∈(A d).vertices n) (vy : y∈(A d).vertices n) (ne : x≠y) :
    x∈edgeSet d (n+9) i → y∉edgeSet d (n+9) i := by
  intro ex ey
  obtain ⟨p,hp,vp⟩ := row_root (edgeRow d (n+9) i)
  obtain ⟨v,hv⟩ := nine_canonical ambientInitial_advances (d+8+n) 0 p vp
  have contact (z : E3) (vz : z∈(A d).vertices n) (ez : z∈edgeSet d (n+9) i) :
      v=position d z := by
    have one := hv (nameAt d n z) ⟨position d z,ez p hp,fun _ h => h⟩
    exact mem_singleton_iff.mp ((point_row d n z vz).subset one)
  exact ne ((position d).injective ((contact x vx ex).symm.trans (contact y vy ey)))

private theorem port_back (d n : ℕ) (x : E3) (xc : x∈(A d).carrier)
    (raw : toRaw d n x∈(rawPatch d n).ports) : x∈(A d).vertices n := by
  letI := finite_wall_faces g d n
  let F (f : WallFace g d n) := f.val
  have low := PlanarOriginalGlobalPatch.patch_ports F Subtype.val_injective raw
  have eq : planeEuclideanHomeomorph.symm (toRaw d n x) =
      R148ActualStoppedHierarchy.level g (d+8+n) (position d x) := planeEuclideanHomeomorph.symm_apply_apply _
  change rank (name 3 (planeEuclideanHomeomorph.symm (toRaw d n x)))<1 at low
  rw [eq] at low
  exact ⟨xc,low⟩

structure Path (d n : ℕ) where
  u : ℝ → E3
  cont : ContinuousOn u (Icc 0 1)
  inj : InjOn u (Icc 0 1)
  graph : MapsTo u (Icc 0 1) ((A d).skeleton n)

def Path.raise {d n : ℕ} (C : Path d n) (k : ℕ) (h : n≤k) : Path d k :=
  ⟨C.u,C.cont,C.inj,fun _ ht => (A d).skel_mono h (C.graph ht)⟩

private theorem raw_data {d n : ℕ} (C : Path d n) :
    ContinuousOn (toRaw d n ∘ C.u) (Icc 0 1) ∧ InjOn (toRaw d n ∘ C.u) (Icc 0 1) ∧
    (toRaw d n ∘ C.u) '' Icc 0 1 ⊆ (rawPatch d n).graph := by
  refine ⟨(toRaw d n).continuous.comp_continuousOn C.cont,fun x hx y hy h => C.inj hx hy ((toRaw d n).injective h),?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact raw_graph d n (C.graph ht)

private theorem read_interval {d n : ℕ} (C : Path d n) (i : EdgeAt d n) (a b : ℝ)
    (read : (toRaw d n ∘ C.u) '' Icc a b=(rawPatch d n).X.side i) :
    C.u '' Icc a b=edgeSet d n i := by
  ext x
  rw [←mem_edgeSet,←read]
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨t,ht,rfl⟩
  · rintro ⟨t,ht,eq⟩
    exact ⟨t,ht,(toRaw d n).injective eq⟩

set_option maxRecDepth 4000 in
/-- Between any two distinct old vertices on the trace there must be a
new vertex in the open parameter interval nine steps later. -/
theorem midpoint {d n : ℕ} (C : Path d n) {a b : ℝ} (ha : 0≤a) (ab : a<b) (hb : b≤1)
    (va : C.u a∈(A d).vertices n) (vb : C.u b∈(A d).vertices n) :
    ∃ t∈Ioo a b, C.u t∈(A d).vertices (n+9) := by
  classical
  let m := n+9
  let P := C.raise m (by omega)
  letI := (rawPatch d m).fI
  let G := edgeGraph (rawPatch d m)
  obtain ⟨hc,hi,hg⟩ := raw_data P
  by_contra h
  obtain ⟨i,eq⟩ := trace_between_vertices G hc hi hg ha ab hb
    (raw_ports d m ((A d).vert_mono (by omega : n≤ m) va))
    (raw_ports d m ((A d).vert_mono (by omega : n≤ m) vb)) (by
      intro t ht v
      exact h ⟨t,ht,port_back d m (C.u t)
        ((A d).skel_in n (C.graph ⟨ha.trans ht.1.le,ht.2.le.trans hb⟩)) v⟩)
  have e := read_interval P i a b eq
  exact edge_excludes d n i va vb (fun q => ab.ne (C.inj ⟨ha,ab.le.trans hb⟩ ⟨ha.trans ab.le,hb⟩ q))
    (e.subset ⟨a,⟨le_rfl,ab.le⟩,rfl⟩) (e.subset ⟨b,⟨ab.le,le_rfl⟩,rfl⟩)

/-- First complete original edge starting at the specified knot and lying
entirely within the prescribed parameter interval. -/
theorem first_within {d n : ℕ} (C : Path d n) {a b : ℝ} (ha : 0≤a) (ab : a<b) (hb : b≤1)
    (va : C.u a∈(A d).vertices n) (vb : C.u b∈(A d).vertices n) :
    ∃ (t : ℝ) (i : EdgeAt d n), a<t ∧ t≤b ∧ C.u t∈(A d).vertices n ∧
      C.u '' Icc a t=edgeSet d n i := by
  classical
  letI := (rawPatch d n).fI
  let G := edgeGraph (rawPatch d n)
  let γ := toRaw d n ∘ C.u
  obtain ⟨hc,hi,hg⟩ := raw_data C
  let hits := Icc a b ∩ γ ⁻¹' G.vertices
  have fin : hits.Finite := Set.Finite.of_finite_image (G.finite_vertices.subset
    (image_subset_iff.mpr fun _ h => h.2)) (hi.mono (inter_subset_left.trans (Icc_subset_Icc ha hb)))
  let future := fin.toFinset.filter fun t => a<t
  have endIn : b∈future := Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr ⟨⟨ab.le,le_rfl⟩,raw_ports d n vb⟩,ab⟩
  let t := future.min' ⟨b,endIn⟩
  obtain ⟨mem,lt⟩ := Finset.mem_filter.mp (show t∈future from Finset.min'_mem _ _)
  have hit := fin.mem_toFinset.mp mem
  obtain ⟨i,eq⟩ := trace_between_vertices G hc hi hg ha lt (hit.1.2.trans hb) (raw_ports d n va) hit.2 (by
    intro u hu h
    have fu : u∈future := Finset.mem_filter.mpr ⟨fin.mem_toFinset.mpr ⟨⟨hu.1.le,hu.2.le.trans hit.1.2⟩,h⟩,hu.1⟩
    exact (not_le_of_gt hu.2) (Finset.min'_le _ _ fu))
  exact ⟨t,i,lt,hit.1.2,port_back d n _ ((A d).skel_in n (C.graph ⟨ha.trans lt.le,hit.1.2.trans hb⟩)) hit.2,
    read_interval C i a t eq⟩

set_option maxRecDepth 4000 in
private theorem body_avoids {d n : ℕ} (C : Path d n) (u v : ℝ) (u0 : 0<u) (v1 : v<1)
    (old : EdgeAt d (n+18)) (eo : C.u '' Icc u v = edgeSet d (n+18) old)
    {s : Addr} (vs : ValidFacet s.1 s.2) {a : ℝ}
    (here : position d (C.u a)∈cellAt g (d+8+(n+27)) s) (ha : a∈Icc u v)
    (z : ℝ) (outside : z=0 ∨ z=1) (vz : C.u z∈(A d).vertices (n+18)) :
    Disjoint (cellAt g (d+8+(n+27)) s) (oldSet g (d+8+(n+18)) (nameAt d (n+18) (C.u z))) := by
  obtain ⟨w,wit⟩ := nine_canonical ambientInitial_advances (d+8+(n+18)) 0 s vs
  have on := wit (edgeRow d (n+18) old).val ⟨position d (C.u a),here,eo.subset ⟨a,ha,rfl⟩⟩
  apply disjoint_left.mpr
  rintro x hx xr
  have atPoint := wit (nameAt d (n+18) (C.u z)) ⟨x,hx,xr⟩
  have value := mem_singleton_iff.mp ((point_row d (n+18) _ vz).subset atPoint)
  have used : C.u z∈edgeSet d (n+18) old := by
    change position d (C.u z) ∈ oldSet g (d+8+(n+18)) (edgeRow d (n+18) old).val
    rw [←value]
    exact on
  obtain ⟨t,ht,eq⟩ := eo.symm.subset used
  rcases outside with rfl | rfl
  · have e := C.inj ⟨u0.le.trans ht.1,ht.2.trans v1.le⟩ (by norm_num) eq
    linarith [ht.1]
  · have e := C.inj ⟨u0.le.trans ht.1,ht.2.trans v1.le⟩ (by norm_num) eq
    linarith [ht.2]

set_option maxRecDepth 4000 in
/-- A depth-27 gate on this trace is a whole absolute rank-one row, hence
a true edge of every eligible incident polygon. Every one of its incident
valid fine bodies misses both full old endpoint cells. -/
theorem path_gate {d n : ℕ} (C : Path d n) (v0 : C.u 0∈(A d).vertices n) (v1 : C.u 1∈(A d).vertices n) :
    ∃ (i : EdgeAt d (n+27)) (u t : ℝ), 0<u ∧ u<t ∧ t<1 ∧
      C.u '' Icc u t=edgeSet d (n+27) i ∧
      C.u u∈(A d).vertices (n+27) ∧ C.u t∈(A d).vertices (n+27) ∧
      ∀ s∈(edgeRow d (n+27) i).val, ∀ b : Bool,
        Disjoint (cellAt g (d+8+(n+27)) s)
          (oldSet g (d+8+n) (nameAt d n (C.u (portParam b)))) := by
  obtain ⟨h,hh,vh⟩ := midpoint C (by norm_num : (0:ℝ)≤0) zero_lt_one (by norm_num) v0 v1
  let P := C.raise (n+9) (by omega)
  obtain ⟨u,hu,vu⟩ := midpoint P (by norm_num : (0:ℝ)≤0) hh.1 hh.2.le
    ((A d).vert_mono (by omega : n≤n+9) v0) vh
  let Q := C.raise (n+18) (by omega)
  have hv := (A d).vert_mono (show n+9≤n+18 by omega) vh
  obtain ⟨v,e,uv,vh',vv,sub⟩ := first_within Q hu.1.le hu.2 hh.2.le vu hv
  let R := C.raise (n+27) (by omega)
  have next := (A d).vert_mono (show n+18≤n+27 by omega)
  obtain ⟨t,i,ut,tv,vt,eq⟩ := first_within R hu.1.le uv (vh'.trans hh.2.le) (next vu) (next vv)
  refine ⟨i,u,t,hu.1,ut,tv.trans_lt (vh'.trans_lt hh.2),eq,next vu,vt,?_⟩
  intro s hs b
  have root : position d (C.u u)∈cellAt g (d+8+(n+27)) s := (eq.subset ⟨u,⟨le_rfl,ut.le⟩,rfl⟩) s hs
  have valid := ((mem_body_iff 3 s _).mp root).1
  have endOld : C.u (portParam b)∈(A d).vertices n := by cases b <;> first | exact v0 | exact v1
  have endHere := (A d).vert_mono (show n≤n+18 by omega) endOld
  have avoid := body_avoids C u v hu.1 (vh'.trans_lt hh.2) e sub valid root ⟨le_rfl,uv.le⟩ (portParam b)
    (by cases b <;> simp [portParam]) endHere
  rwa [point_row d n _ endOld,←point_row d (n+18) _ endHere]

/-- On any target side for any one admissible prior H, the produced gate
is the precise image of a closed parameter interval strictly inside that
side; both new endpoint placements are true deep vertices. -/
theorem actual_side_gate (d n : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (car : T.carrier=(A d).carrier)
    (graph : T.graph ⊆ H '' (A d).skeleton n) (ports : T.ports ⊆ H '' (A d).vertices n) (i : T.I) :
    ∃ (e : EdgeAt d (n+27)) (u v : ℝ), 0<u ∧ u<v ∧ v<1 ∧
      H '' edgeSet d (n+27) e = T.X.arc i '' Icc u v ∧
      T.X.arc i u∈H '' (A d).vertices (n+27) ∧ T.X.arc i v∈H '' (A d).vertices (n+27) ∧
      ∀ s∈(edgeRow d (n+27) e).val, ∀ b : Bool,
        Disjoint (cellAt g (d+8+(n+27)) s)
          (oldSet g (d+8+n) (nameAt d n (Function.invFunOn H (A d).carrier
            (T.X.arc i (portParam b))))) := by
  let inv := Function.invFunOn H (A d).carrier
  let arc := T.X.arc i
  have gmem {t : ℝ} (h : t∈Icc (0:ℝ) 1) : arc t∈T.graph := mem_iUnion.mpr ⟨i,(T.X.arc_pl i).bijOn.mapsTo h⟩
  have lands : MapsTo arc (Icc 0 1) (A d).carrier := fun _ h => car.subset (T.graph_carrier (gmem h))
  have pull {S : Set E3} (s : S⊆(A d).carrier) {y : E3} (hy : y∈H '' S) : inv y∈S := by
    obtain ⟨x,hx,rfl⟩ := hy
    have undo : inv (H x) = x := home.bijOn.invOn_invFunOn.1 (s hx)
    rw [undo]
    exact hx
  let C : Path d n := {
    u := inv ∘ arc,
    cont := home.symm.isPiecewiseAffineOn.continuousOn.comp (T.X.arc_pl i).isPiecewiseAffineOn.continuousOn lands,
    inj := home.symm.bijOn.injOn.comp (T.X.arc_pl i).bijOn.injOn lands,
    graph := fun t h => pull ((A d).skel_in n) (graph (gmem h)) }
  have atPort (b : Bool) : C.u (portParam b)∈(A d).vertices n := pull (fun _ h => h.1) (ports ⟨i,b,rfl⟩)
  obtain ⟨e,u,v,hu,uv,hv,eq,vu,vv,all⟩ := path_gate C (atPort false) (atPort true)
  have undo {t : ℝ} (ht : t∈Icc (0:ℝ) 1) : H (C.u t) = arc t := home.bijOn.invOn_invFunOn.2 (lands ht)
  refine ⟨e,u,v,hu,uv,hv,?_,⟨_,vu,undo ⟨hu.le,uv.le.trans hv.le⟩⟩,⟨_,vv,undo ⟨hu.le.trans uv.le,hv.le⟩⟩,all⟩
  rw [←eq,←image_comp]
  exact (show EqOn (H ∘ C.u) arc (Icc u v) from fun _ h => undo ⟨hu.le.trans h.1,h.2.trans hv.le⟩).image_eq

end RauzyN4.PlanarOriginalSideGate
