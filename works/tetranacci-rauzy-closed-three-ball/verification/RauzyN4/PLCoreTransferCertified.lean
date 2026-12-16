import RauzyN4.GlobalCertified
import DifferentialGeometry.Topology.PiecewiseLinear.Exhaustion
import Mathlib.GroupTheory.Finiteness
import DifferentialGeometry.Topology.VanKampen.CoveredPath
import Mathlib.Topology.Piecewise
import DifferentialGeometry.Topology.SimplicialComplex.GeometricRealizationHomeomorphism
import DifferentialGeometry.Topology.SimplicialComplex.GeometricLink
import DifferentialGeometry.Topology.SimplicialComplex.GeometricCompactness
import DifferentialGeometry.Topology.Homology.EulerCharacteristic
import Mathlib.Analysis.Convex.Contractible
import DifferentialGeometry.Topology.PiecewiseLinear.SimplicialMap
import DifferentialGeometry.Topology.PiecewiseLinear.Subcomplex
import DifferentialGeometry.Topology.PiecewiseLinear.FrontierBoundary
import Mathlib.SetTheory.Cardinal.Order
import RauzyN4.R148TwoSidedM0
import RauzyN4.R148ActualSphereCompactification

section TransferUnit0

/-! Pinned upstream compact PL neighborhood proof, applied to ACTUAL
Rauzy open components and their previously proved safe cores. The ordinary
finite simplicial manifold is not identified with the fractal safe core. -/
noncomputable section
open Set Topology
namespace RauzyN4.OrdinaryPLCore
open DifferentialGeometry.Topology.PiecewiseLinear
open GlobalPairEmbedding GlobalSafeRemainder GlobalComponentSaturation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

section UpstreamReuse
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
open Classical in
theorem compact_PL_neighborhood {n : ℕ}
    (hdim : Module.finrank ℝ E = n + 1) {C U : Set E}
    (hC : IsCompact C) (hU : IsOpen U) (hCU : C ⊆ U) :
    ∃ N : Geometry.SimplicialComplex ℝ E, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary (n + 1) N ∧
      C ⊆ interior N.space ∧ N.space ⊆ U := by
  obtain ⟨T, hT, hTcard, hCT⟩ :=
    exists_affineIndependent_openSimplex_superset (n + 1) hdim hC.isBounded
  let K := simplexComplex T hT
  let _ : Finite K.faces := (simplexComplex_faces_finite T hT).to_subtype
  have hKspace : K.space = convexHull ℝ (T : Set E) :=
    simplexComplex_space T hT (Finset.card_pos.mp (by omega))
  have hKball : IsPLBall (n + 1) K.space := hKspace.symm ▸
    isPLBall_convexHull_of_affineIndependent T hT hTcard
  have hint : interior K.space = openSimplex T := by
    rw [hKspace, interior_convexHull_eq_openSimplex hT (by omega)]
  have hCK : C ⊆ interior K.space := hCT.trans hint.symm.subset
  obtain ⟨R, N, -, hRfin, hNR, hN, hNU, hnhds⟩ :=
    hKball.isCombinatorialManifoldWithBoundary.exists_isSubdivision_neighborhood
      hC (hCK.trans interior_subset) hU hCU
  refine ⟨N, hRfin.subset hNR, hN, ?_, hNU⟩
  intro x hx
  apply mem_interior_iff_mem_nhds.mpr
  have h := hnhds x hx
  rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp (hCK hx))] at h

end UpstreamReuse

def plCarrier (N : Geometry.SimplicialComplex ℝ R3Coordinates) : Set stablePlane :=
  stableChart.symm '' N.space

/-- Every compact subset of any original open domain has an ACTUAL ordinary
finite triangulated three-manifold neighborhood wholly inside that domain. -/
theorem actual_compact_PL_neighborhood (K Ω : Set stablePlane)
    (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsCompact (plCarrier N) ∧
      K ⊆ interior (plCarrier N) ∧ plCarrier N ⊆ Ω := by
  have hdim : Module.finrank ℝ R3Coordinates = 2 + 1 := by simp [R3Coordinates]
  obtain ⟨N,hNfin,hN,hKN,hNΩ⟩ := compact_PL_neighborhood hdim
    (hK.image stableChart.continuous) (stableChart.isOpenMap Ω hΩ) (Set.image_mono hKΩ)
  letI : Finite N.faces := hNfin.to_subtype
  have hc : IsCompact N.space := (isPolyhedron_space N).isCompact
  refine ⟨N,hNfin,hN,hc.image stableChart.symm.continuous,?_,?_⟩
  · intro x hx
    rw [plCarrier, ← stableChart.symm.image_interior]
    exact ⟨stableChart x,hKN (Set.mem_image_of_mem stableChart hx),stableChart.symm_apply_apply x⟩
  · rintro x ⟨y,hy,rfl⟩
    obtain ⟨z,hz,he⟩ := hNΩ hy
    rw [← he,stableChart.symm_apply_apply]
    exact hz

/-- Sandwich an actual safe stopping core between the prescribed compact set
and an ordinary PL manifold. This pays the PL-neighborhood existence input;
it makes NO assertion that deleting the PL manifold preserves finite generation. -/
theorem actual_component_safe_core_PL_sandwich
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (K : Set stablePlane) (hK : IsCompact K)
    (hKΩ : K ⊆ pathComponentIn (interior (carrier A)) x) :
    ∃ (r : ℕ) (N : Geometry.SimplicialComplex ℝ R3Coordinates),
      q ≤ r ∧ N.faces.Finite ∧ IsCombinatorialManifoldWithBoundary 3 N ∧
      IsCompact (safeCore (componentCells A x) r) ∧ IsCompact (plCarrier N) ∧
      K ⊆ interior (safeCore (componentCells A x) r) ∧
      safeCore (componentCells A x) r ⊆ interior (plCarrier N) ∧
      plCarrier N ⊆ pathComponentIn (interior (carrier A)) x ∧
      ∀ base : ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r),
        ∃ (n : ℕ) (loops : Fin n → Path base base),
          Function.Surjective
            (FreeGroup.lift
              (β := FundamentalGroup
                ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r) base)
              (fun j => (Path.Homotopic.Quotient.mk (loops j) :
                FundamentalGroup
                  ↥(pathComponentIn (interior (carrier A)) x \ safeCore (componentCells A x) r) base))) := by
  obtain ⟨r,hqr,hJ,hKJ,hJΩ,hFG⟩ :=
    actual_component_compact_core_with_fg_remainder q A hA x K hK hKΩ
  obtain ⟨N,hNfin,hN,hNc,hJN,hNΩ⟩ := actual_compact_PL_neighborhood
    (safeCore (componentCells A x) r) (pathComponentIn (interior (carrier A)) x)
    hJ (GlobalFiniteComponents.global_open_component_isOpen A x) hJΩ
  exact ⟨r,N,hqr,hNfin,hN,hJ,hNc,hKJ,hJN,hNΩ,hFG⟩

end RauzyN4.OrdinaryPLCore
end
end TransferUnit0


section TransferUnit1

/-! Reuse of the accepted finite-port path algebra with actual nontrivial
vertex groups. Finite generation is not replaced by simple connectedness. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.FinitePortFG
set_option backward.isDefEq.respectTransparency false
open R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option maxHeartbeats 5000000
variable {X : Type*} [TopologicalSpace X] {J : Type*}
variable {piece : J → Set X} [hPC : ∀ i, PathConnectedSpace ↥(piece i)]

private abbrev Whole (S : Set J) := ↥(⋃ b ∈ S, piece b)
private abbrev Member (S : Set J) := {b : J // b ∈ S}

private def center {S : Set J} (b : Member S) : ↥(piece b.val) := by
  letI : PathConnectedSpace ↥(piece b.val) :=
    hPC b.val
  exact Classical.choice (PathConnectedSpace.nonempty : Nonempty ↥(piece b.val))

private def cellInclusion {S : Set J} (b : Member S) :
    C(↥(piece b.val), Whole (piece := piece) S) := {
  toFun := fun x => ⟨x.val, mem_iUnion₂.mpr ⟨b.val, b.property, x.property⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

/- Only cells in the ACTUAL base path component are used. No connectedness
of the whole union or classifier for its components is a premise. -/
private abbrev Vertex {S : Set J} (base : Whole (piece := piece) S) :=
  {b : Member S // Joined base (cellInclusion b (center b))}

private def anchor {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base) :
    Path base (cellInclusion b.val (center b.val)) := b.property.somePath

private def cellSpoke {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) :
    Path (center b.val) (⟨x.val, hx⟩ : ↥(piece b.val.val)) := by
  letI : PathConnectedSpace ↥(piece b.val.val) :=
    hPC b.val.val
  exact PathConnectedSpace.somePath _ _

private def spoke {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) :
    Path (cellInclusion b.val (center b.val)) x :=
  (cellSpoke b x hx).map (cellInclusion b.val).continuous

private def travel {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base)
    (x : Whole (piece := piece) S) (hx : (x : X) ∈ piece b.val.val) : Path base x :=
  (anchor b).trans (spoke b x hx)

private abbrev Pair {S : Set J} {base : Whole (piece := piece) S} (b c : Vertex base) :=
  ↥(piece b.val.val ∩ piece c.val.val)

private abbrev Edge {S : Set J} (base : Whole (piece := piece) S) :=
  Σ b : Vertex base, Σ c : Vertex base, ZerothHomotopy (Pair b c)

private def pairRepresentative {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) (k : ZerothHomotopy (Pair b c)) : Pair b c :=
  componentRepresentative k

private def pairInclusion {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) : C(Pair b c, Whole (piece := piece) S) := {
  toFun := fun x => ⟨x.val,
    mem_iUnion₂.mpr ⟨b.val.val, b.val.property, x.property.1⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _ }

private def edgeLoop {S : Set J} {base : Whole (piece := piece) S} (e : Edge base) : Path base base :=
  let x := pairRepresentative e.1 e.2.1 e.2.2
  let xY := pairInclusion e.1 e.2.1 x
  (travel e.1 xY x.property.1).trans (travel e.2.1 xY x.property.2).symm

private abbrev BaseVertex {S : Set J} (base : Whole (piece := piece) S) :=
  {b : Vertex base // (base : X) ∈ piece b.val.val}

private abbrev Generator {S : Set J} (base : Whole (piece := piece) S) :=
  BaseVertex base ⊕ Edge base

private def generatorLoop {S : Set J} {base : Whole (piece := piece) S} :
    Generator base → Path base base
  | .inl b => travel b.val base b.property
  | .inr e => edgeLoop e

private theorem subgroup_trans_mem {X : Type*} [TopologicalSpace X] {base : X}
    (H : Subgroup (FundamentalGroup X base))
    {p q : FundamentalGroup X base} (hp : p ∈ H) (hq : q ∈ H) : p.trans q ∈ H :=
  H.mul_mem hq hp

private theorem quotient_reverse_trans {X : Type*} [TopologicalSpace X]
    {a b c : X} (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm := by
  obtain ⟨p, rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  obtain ⟨q, rfl⟩ := Path.Homotopic.Quotient.mk_surjective q
  rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
    Path.trans_symm]
  rfl

private theorem quotient_cancel_middle {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient b c) (r : Path.Homotopic.Quotient b d) :
    (p.trans q).trans (q.symm.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.trans q.symm).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

private theorem quotient_cancel_back {X : Type*} [TopologicalSpace X]
    {a b c d : X} (p : Path.Homotopic.Quotient a b)
    (q : Path.Homotopic.Quotient c b) (r : Path.Homotopic.Quotient b d) :
    (p.trans q.symm).trans (q.trans r) = p.trans r := by
  calc
    _ = p.trans ((q.symm.trans q).trans r) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = p.trans r := by
      rw [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]


private theorem qcancel {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient a c) :
    p.trans (p.symm.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]
private theorem qcancel' {Y : Type*} [TopologicalSpace Y] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (r : Path.Homotopic.Quotient b c) :
    p.symm.trans (p.trans r) = r := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

private theorem qsymm_symm {Y : Type*} [TopologicalSpace Y] {a b : Y}
    (p : Path.Homotopic.Quotient a b) : p.symm.symm = p := by
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective p
  rw [← Path.Homotopic.Quotient.mk_symm,← Path.Homotopic.Quotient.mk_symm,Path.symm_symm]

private def basedMap {S : Set J} {base : Whole (piece := piece) S} (b : Vertex base) :
    FundamentalGroup ↥(piece b.val.val) (center b.val) →*
      FundamentalGroup (Whole (piece := piece) S) base where
  toFun g := ((Path.Homotopic.Quotient.mk (anchor b)).trans
    (FundamentalGroup.map (cellInclusion b.val) (center b.val) g)).trans
      (Path.Homotopic.Quotient.mk (anchor b)).symm
  map_one' := by
    rw [map_one,FundamentalGroup.one_def,Path.Homotopic.Quotient.trans_refl,
      Path.Homotopic.Quotient.trans_symm]
    rfl
  map_mul' g h := by
    rw [map_mul]
    change ((Path.Homotopic.Quotient.mk (anchor b)).trans
      ((FundamentalGroup.map (cellInclusion b.val) (center b.val) h).trans
       (FundamentalGroup.map (cellInclusion b.val) (center b.val) g))).trans
        (Path.Homotopic.Quotient.mk (anchor b)).symm = _
    change _ = (((Path.Homotopic.Quotient.mk (anchor b)).trans
      (FundamentalGroup.map (cellInclusion b.val) (center b.val) h)).trans
        (Path.Homotopic.Quotient.mk (anchor b)).symm).trans
      (((Path.Homotopic.Quotient.mk (anchor b)).trans
      (FundamentalGroup.map (cellInclusion b.val) (center b.val) g)).trans
        (Path.Homotopic.Quotient.mk (anchor b)).symm)
    simp only [Path.Homotopic.Quotient.trans_assoc,qcancel']

private theorem basedMap_apply {S : Set J} {base : Whole (piece := piece) S}
    (b : Vertex base) (g : FundamentalGroup ↥(piece b.val.val) (center b.val)) :
    basedMap b g = ((Path.Homotopic.Quotient.mk (anchor b)).trans
      (Path.Homotopic.Quotient.map g (cellInclusion b.val))).trans (Path.Homotopic.Quotient.mk (anchor b)).symm := by
  rfl

private def graphGroup {S : Set J} {base : Whole (piece := piece) S} :
    Subgroup (FundamentalGroup (Whole (piece := piece) S) base) :=
  Subgroup.closure (Set.range (fun j : Generator base =>
    (Path.Homotopic.Quotient.mk (generatorLoop j) : FundamentalGroup _ base)))

private def generated {S : Set J} {base : Whole (piece := piece) S} :
    Subgroup (FundamentalGroup (Whole (piece := piece) S) base) :=
  graphGroup ⊔ ⨆ b : Vertex base, (basedMap b).range

private theorem generator_mem {S : Set J} {base : Whole (piece := piece) S} (j : Generator base) :
    Path.Homotopic.Quotient.mk (generatorLoop j) ∈ generated (base := base) :=
  (show graphGroup (base := base) ≤ generated (base := base) from le_sup_left)
    (Subgroup.subset_closure ⟨j,rfl⟩)

private theorem basedMap_mem {S : Set J} {base : Whole (piece := piece) S}
    (b : Vertex base) (g : FundamentalGroup ↥(piece b.val.val) (center b.val)) :
    basedMap b g ∈ generated (base := base) :=
  (show (⨆ c : Vertex base, (basedMap c).range) ≤ generated (base := base) from le_sup_right)
    ((le_iSup (fun c : Vertex base => (basedMap c).range) b) ⟨g,rfl⟩)
private def transition {S : Set J} {base : Whole (piece := piece) S} (b c : Vertex base)
    (x : Whole (piece := piece) S) (hb : (x : X) ∈ piece b.val.val)
    (hc : (x : X) ∈ piece c.val.val) : FundamentalGroup (Whole (piece := piece) S) base :=
  (Path.Homotopic.Quotient.mk (travel b x hb)).trans
    (Path.Homotopic.Quotient.mk (travel c x hc)).symm

private def normalized {S : Set J} {base : Whole (piece := piece) S}
    {x y : Whole (piece := piece) S} (b c : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val) (p : Path x y) :
    FundamentalGroup (Whole (piece := piece) S) base :=
  ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
    (Path.Homotopic.Quotient.mk p)).trans
      (Path.Homotopic.Quotient.mk (travel c y hy)).symm


/-- A within-piece path need not be unique up to homotopy. Its normalized
class is an actual image of the piece fundamental group. -/
private theorem own_cell_mem {S : Set J} {base : Whole (piece := piece) S}
    (b : Vertex base) {x y : Whole (piece := piece) S}
    (hx : (x : X) ∈ piece b.val.val) (hy : (y : X) ∈ piece b.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : X) ∈ piece b.val.val) :
    normalized b b hx hy p ∈ generated (base := base) := by
  let pc : Path (⟨x.val,hx⟩ : ↥(piece b.val.val)) ⟨y.val,hy⟩ := {
    toFun := fun t => ⟨(p t).val,hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : Whole (piece := piece) S => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : Whole (piece := piece) S => z.val) p.target) }
  let loop := ((cellSpoke b x hx).trans pc).trans (cellSpoke b y hy).symm
  have hpm : pc.map (cellInclusion b.val).continuous = p := by
    apply Path.ext
    funext t
    rfl
  have hloop : loop.map (cellInclusion b.val).continuous =
      ((spoke b x hx).trans p).trans (spoke b y hy).symm := by
    simp only [loop,Path.map_trans,Path.map_symm,hpm,spoke]
  have hm := basedMap_mem b (Path.Homotopic.Quotient.mk loop)
  rw [basedMap_apply] at hm
  change ((Path.Homotopic.Quotient.mk (anchor b)).trans
    (Path.Homotopic.Quotient.mk (loop.map (cellInclusion b.val).continuous))).trans
      (Path.Homotopic.Quotient.mk (anchor b)).symm ∈ generated at hm
  rw [hloop] at hm
  simpa only [normalized,travel,Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm,quotient_reverse_trans,
    Path.Homotopic.Quotient.trans_assoc] using hm

private theorem transition_mem {S : Set J} {base : Whole (piece := piece) S}
    (b c : Vertex base) (x : Whole (piece := piece) S)
    (hb : (x : X) ∈ piece b.val.val) (hc : (x : X) ∈ piece c.val.val) :
    transition b c x hb hc ∈ generated (base := base) := by
  let xc : Pair b c := ⟨x.val,hb,hc⟩
  let k : ZerothHomotopy (Pair b c) := ZerothHomotopy.mk xc
  let r : Pair b c := pairRepresentative b c k
  have hr : Joined r xc := (joined_to_componentRepresentative k xc rfl).symm
  let p : Path (pairInclusion b c r) x := hr.somePath.map (pairInclusion b c).continuous
  have hpb : ∀ t : I, (p t : X) ∈ piece b.val.val := fun t => (hr.somePath t).property.1
  have hpc : ∀ t : I, (p t : X) ∈ piece c.val.val := fun t => (hr.somePath t).property.2
  have hNb := own_cell_mem b r.property.1 hb p hpb
  have hNc := own_cell_mem c r.property.2 hc p hpc
  have hE := generator_mem (base := base) (.inr ⟨b,c,k⟩)
  have hm := subgroup_trans_mem (generated (base := base))
    (subgroup_trans_mem (generated (base := base))
      ((generated (base := base)).inv_mem hNb) hE) hNc
  have he : ((normalized b b r.property.1 hb p).symm.trans
      (Path.Homotopic.Quotient.mk (edgeLoop ⟨b,c,k⟩))).trans
      (normalized c c r.property.2 hc p) = transition b c x hb hc := by
    simp only [normalized,transition,edgeLoop,r,Path.Homotopic.Quotient.mk_trans,
      Path.Homotopic.Quotient.mk_symm,quotient_reverse_trans,
      qsymm_symm,Path.Homotopic.Quotient.trans_assoc,qcancel,qcancel']
  simpa only [FundamentalGroup.inv_def,generatorLoop,he] using hm

private theorem normalized_cell_mem {S : Set J} {base : Whole (piece := piece) S}
    {x y : Whole (piece := piece) S} (b c d : Vertex base)
    (hx : (x : X) ∈ piece b.val.val) (hy : (y : X) ∈ piece c.val.val)
    (px : (x : X) ∈ piece d.val.val) (py : (y : X) ∈ piece d.val.val)
    (p : Path x y) (hp : ∀ t : I, (p t : X) ∈ piece d.val.val) :
    normalized b c hx hy p ∈ generated (base := base) := by
  have hm := subgroup_trans_mem (generated (base := base))
    (subgroup_trans_mem (generated (base := base))
      (transition_mem b d x hx px) (own_cell_mem d px py p hp))
    (transition_mem d c y py hy)
  have he : ((transition b d x hx px).trans (normalized d d px py p)).trans
      (transition d c y py hy) = normalized b c hx hy p := by
    simp only [normalized,transition,Path.Homotopic.Quotient.trans_assoc,qcancel,qcancel']
  rwa [he] at hm
private theorem normalized_trans {S : Set J} {base : Whole (piece := piece) S}
    {x y z : Whole (piece := piece) S} (b c d : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val)
    (hz : (z : X) ∈ piece d.val.val)
    (p : Path x y) (q : Path y z) :
    normalized b d hx hz (p.trans q) =
      (normalized b c hx hy p).trans (normalized c d hy hz q) := by
  unfold normalized
  rw [Path.Homotopic.Quotient.mk_trans]
  symm
  calc
    _ = ((Path.Homotopic.Quotient.mk (travel b x hx)).trans
          (Path.Homotopic.Quotient.mk p)).trans
        ((Path.Homotopic.Quotient.mk (travel c y hy)).symm.trans
          ((Path.Homotopic.Quotient.mk (travel c y hy)).trans
            ((Path.Homotopic.Quotient.mk q).trans
              (Path.Homotopic.Quotient.mk (travel d z hz)).symm))) := by
      simp only [Path.Homotopic.Quotient.trans_assoc]
    _ = _ := by
      rw [← Path.Homotopic.Quotient.trans_assoc
          (Path.Homotopic.Quotient.mk (travel c y hy)).symm,
        Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
      simp only [Path.Homotopic.Quotient.trans_assoc]

private theorem normalized_concat_mem {S : Set J} {base : Whole (piece := piece) S} {n : ℕ}
    (v : Fin (n + 1) → Whole (piece := piece) S)
    (P : (j : Fin n) → Path (v j.castSucc) (v j.succ))
    (owners : Fin n → Vertex base)
    (hp : ∀ j, ∀ t : I, (P j t : X) ∈ piece (owners j).val.val)
    (b c : Vertex base)
    (hb : (v 0 : X) ∈ piece b.val.val)
    (hc : (v (Fin.last n) : X) ∈ piece c.val.val) :
    normalized b c hb hc (Path.concat v P) ∈ generated (base := base) := by
  induction n generalizing b c with
  | zero =>
      rw [Path.concat_zero]
      simp only [normalized, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.trans_refl]
      change transition b c (v 0) hb hc ∈ generated (base := base)
      exact transition_mem b c (v 0) hb hc
  | succ n ih =>
      let d : Vertex base := owners (Fin.last n)
      have hd : (v (Fin.last n).castSucc : X) ∈ piece d.val.val := by
        have h := hp (Fin.last n) 0
        rw [(P (Fin.last n)).source] at h
        exact h
      have hd' : (v (Fin.last n).succ : X) ∈ piece d.val.val := by
        have h := hp (Fin.last n) 1
        rw [(P (Fin.last n)).target] at h
        exact h
      rw [Path.concat_succ, normalized_trans b d c hb hd hc]
      apply subgroup_trans_mem
      · exact ih (v := v ∘ Fin.castSucc) (P := fun j => P j.castSucc)
          (owners := fun j => owners j.castSucc) (hp := fun j t => hp j.castSucc t)
          (b := b) (c := d) (hb := hb) (hc := hd)
      · exact normalized_cell_mem d c d hd hc hd hd' (P (Fin.last n))
          (hp (Fin.last n))

private def vertexOfPoint {S : Set J} {base x : Whole (piece := piece) S}
    (b : Member S) (hx : (x : X) ∈ piece b.val)
    (hj : Joined base x) : Vertex base := by
  letI : PathConnectedSpace ↥(piece b.val) :=
    hPC b.val
  let p : Path x (cellInclusion b (center b)) :=
    (PathConnectedSpace.somePath (⟨x.val, hx⟩ : ↥(piece b.val)) (center b)).map
      (cellInclusion b).continuous
  exact ⟨b, hj.trans ⟨p⟩⟩

private theorem normalized_pathCast {S : Set J} {base : Whole (piece := piece) S}
    {x y x' y' : Whole (piece := piece) S} (b c : Vertex base)
    (hx : (x : X) ∈ piece b.val.val)
    (hy : (y : X) ∈ piece c.val.val)
    (hx' : (x' : X) ∈ piece b.val.val)
    (hy' : (y' : X) ∈ piece c.val.val)
    (p : Path x y) (h0 : x' = x) (h1 : y' = y) :
    normalized b c hx' hy' (p.cast h0 h1) = normalized b c hx hy p := by
  subst x'
  subst y'
  rfl

private theorem segmented_loop_mem {S : Set J} {base : Whole (piece := piece) S}
    (p : Path base base) (n : ℕ) (s : Fin (n + 2) → I)
    (hs0 : s 0 = 0) (hs1 : s (Fin.last (n + 1)) = 1)
    (hsegments : ∀ j : Fin (n + 1), ∃ b ∈ S,
      ∀ t : I, (p.subpath (s j.castSucc) (s j.succ) t : X) ∈ piece b) :
    Path.Homotopic.Quotient.mk p ∈ generated (base := base) := by
  classical
  obtain ⟨b0, hb0, hbase0⟩ := mem_iUnion₂.mp base.property
  let v0 : Vertex base := vertexOfPoint ⟨b0, hb0⟩ hbase0 (Joined.refl base)
  let v : Fin (n + 2) → Whole (piece := piece) S := fun j => p (s j)
  let P : (j : Fin (n + 1)) → Path (v j.castSucc) (v j.succ) :=
    fun j => p.subpath (s j.castSucc) (s j.succ)
  have howners (j : Fin (n + 1)) :
      ∃ b : Vertex base, ∀ t : I, (P j t : X) ∈ piece b.val.val := by
    obtain ⟨b, hb, hP⟩ := hsegments j
    have hx : (v j.castSucc : X) ∈ piece b := by
      have ht := hP 0
      rw [(P j).source] at ht
      exact ht
    have hj : Joined base (v j.castSucc) :=
      ⟨(p.subpath 0 (s j.castSucc)).cast p.source.symm rfl⟩
    exact ⟨vertexOfPoint ⟨b, hb⟩ hx hj, hP⟩
  let owners (j : Fin (n + 1)) : Vertex base := Classical.choose (howners j)
  have hp (j : Fin (n + 1)) (t : I) :
      (P j t : X) ∈ piece (owners j).val.val :=
    Classical.choose_spec (howners j) t
  have h0 : base = v 0 := by
    change base = p (s 0)
    rw [hs0, p.source]
  have h1 : base = v (Fin.last (n + 1)) := by
    change base = p (s (Fin.last (n + 1)))
    rw [hs1, p.target]
  have hx : (v 0 : X) ∈ piece v0.val.val := by rw [← h0]; exact hbase0
  have hy : (v (Fin.last (n + 1)) : X) ∈ piece v0.val.val := by
    rw [← h1]
    exact hbase0
  let cat : Path (v 0) (v (Fin.last (n + 1))) := Path.concat v P
  let cat' : Path base base := cat.cast h0 h1
  have hn := normalized_concat_mem v P owners hp v0 v0 hx hy
  have hn' : normalized v0 v0 hbase0 hbase0 cat' ∈ generated (base := base) := by
    change normalized v0 v0 hbase0 hbase0 (cat.cast h0 h1) ∈ generated (base := base)
    rw [normalized_pathCast v0 v0 hx hy hbase0 hbase0 cat h0 h1]
    exact hn
  have htotal : (p.subpath (s 0) (s (Fin.last (n + 1)))).cast h0 h1 = p := by
    apply Path.ext
    funext t
    change p.subpath (s 0) (s (Fin.last (n + 1))) t = p t
    rw [hs0, hs1]
    exact congrArg (fun q : Path (p 0) (p 1) => q t) (Path.subpath_zero_one p)
  let Hcat : cat'.Homotopy p :=
    ((Path.Homotopy.concatSubpath p s).pathCast h0 h1).cast rfl htotal
  have hcat : Path.Homotopic.Quotient.mk cat' = Path.Homotopic.Quotient.mk p :=
    Path.Homotopic.Quotient.eq.mpr ⟨Hcat⟩
  have hnP : normalized v0 v0 hbase0 hbase0 p ∈ generated (base := base) := by
    unfold normalized at hn' ⊢
    rw [hcat] at hn'
    exact hn'
  let g : FundamentalGroup (Whole (piece := piece) S) base :=
    Path.Homotopic.Quotient.mk (travel v0 base hbase0)
  have hg : g ∈ generated (base := base) := generator_mem (.inl ⟨v0, hbase0⟩)
  have hm := subgroup_trans_mem (generated (base := base))
    (subgroup_trans_mem (generated (base := base))
      ((generated (base := base)).inv_mem hg) hnP) hg
  have he : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g =
      Path.Homotopic.Quotient.mk p := by
    unfold normalized
    change (g.symm.trans ((g.trans (Path.Homotopic.Quotient.mk p)).trans g.symm)).trans g = _
    calc
      _ = (g.symm.trans g).trans
            ((Path.Homotopic.Quotient.mk p).trans (g.symm.trans g)) := by
        simp only [Path.Homotopic.Quotient.trans_assoc]
      _ = _ := by
        rw [Path.Homotopic.Quotient.symm_trans,
          Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl]
  have hm' : (g.symm.trans (normalized v0 v0 hbase0 hbase0 p)).trans g ∈
      generated (base := base) := by
    simpa only [FundamentalGroup.inv_def] using hm
  rw [he] at hm'
  exact hm'



/-- Finite ports plus finitely generated PIECE groups replace simple connectedness.
The segmentation hypothesis is a real endpoint-fixed homotopy in the whole union. -/
theorem finite_port_group_fg [Finite J]
    [hPair : ∀ i j : J, Finite (ZerothHomotopy ↥(piece i ∩ piece j))]
    [hFG : ∀ i : J, ∀ x : ↥(piece i), Group.FG (FundamentalGroup ↥(piece i) x)]
    (S : Set J) (base : ↥(⋃ i ∈ S, piece i))
    (hseg : ∀ p : Path base base,
      ∃ q : Path base base, p.Homotopic q ∧
        ∃ n : ℕ, ∃ s : Fin (n + 2) → I,
          s 0 = 0 ∧ s (Fin.last (n + 1)) = 1 ∧
          ∀ j : Fin (n + 1), ∃ i ∈ S,
            ∀ t : I, (q.subpath (s j.castSucc) (s j.succ) t : X) ∈ piece i) :
    Group.FG (FundamentalGroup ↥(⋃ i ∈ S, piece i) base) := by
  classical
  have htop : generated (base := base) = ⊤ := by
    apply top_unique
    intro g _
    obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
    obtain ⟨q,hpq,n,s,hs0,hs1,hs⟩ := hseg p
    rw [Path.Homotopic.Quotient.eq.mpr hpq]
    exact segmented_loop_mem q n s hs0 hs1 hs
  letI : ∀ b c : Vertex base, Finite (ZerothHomotopy (Pair b c)) :=
    fun b c => hPair b.val.val c.val.val
  letI : Finite (Generator base) := inferInstance
  have hgraph : (graphGroup (base := base)).FG :=
    (Subgroup.fg_iff (graphGroup (base := base))).mpr ⟨_,rfl,Set.finite_range _⟩
  have hvertex (b : Vertex base) : (basedMap b).range.FG := by
    letI : Group.FG (FundamentalGroup ↥(piece b.val.val) (center b.val)) := hFG _ _
    letI : Group.FG (basedMap b).range :=
      Group.fg_of_surjective (basedMap b).rangeRestrict_surjective
    exact (Group.fg_iff_subgroup_fg _).mp inferInstance
  apply Group.fg_def.mpr
  rw [← htop]
  exact hgraph.sup (Subgroup.FG.iSup (fun b : Vertex base => (basedMap b).range) hvertex)

end RauzyN4.FinitePortFG
end
end TransferUnit1


section TransferUnit2

noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.OpenCoverFG
open DifferentialGeometry.Topology.VanKampen
open R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Finite path segmentation is derived from the ACTUAL open cover, not supplied
as a topological premise by the caller. The index type need not be finite here. -/
theorem open_cover_segmentation {X J : Type*} [TopologicalSpace X]
    (piece : J → Set X) (ho : ∀ j, IsOpen (piece j))
    {x y : X} (p : _root_.Path x y) (hc : ∀ t : I, ∃ j, p t ∈ piece j) :
    ∃ n : ℕ, ∃ s : Fin (n+2) → I,
      s 0 = 0 ∧ s (Fin.last (n+1)) = 1 ∧
      ∀ k : Fin (n+1), ∃ j, ∀ t : I, p.subpath (s k.castSucc) (s k.succ) t ∈ piece j := by
  let c : J → Set I := fun j => p ⁻¹' piece j
  have hcOpen : ∀ j, IsOpen (c j) := fun j => (ho j).preimage p.continuous
  have hcCover : (Set.univ : Set I) ⊆ ⋃ j, c j := by
    intro t _
    obtain ⟨j,hj⟩ := hc t
    exact Set.mem_iUnion.mpr ⟨j,hj⟩
  obtain ⟨δ,hδ,hball⟩ := lebesgue_number_lemma_of_metric isCompact_univ hcOpen hcCover
  obtain ⟨m,hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let n := m+1
  have hn : 0 < n := Nat.succ_pos m
  refine ⟨m,standardTime n,standardTime_zero n,standardTime_last hn,?_⟩
  intro k
  obtain ⟨j,hj⟩ := hball (standardTime n k.castSucc) (Set.mem_univ _)
  refine ⟨j,?_⟩
  intro t
  have hr : p.subpath (standardTime n k.castSucc) (standardTime n k.succ) t ∈
      p '' Set.Icc (standardTime n k.castSucc) (standardTime n k.succ) := by
    rw [← _root_.Path.range_subpath_of_le p _ _ (standardTime_castSucc_le_succ hn k)]
    exact ⟨t,rfl⟩
  obtain ⟨v,hv,he⟩ := hr
  rw [← he]
  apply hj
  change dist v (standardTime n k.castSucc) < δ
  rw [dist_comm]
  exact (DifferentialGeometry.Topology.VanKampen.Path.dist_standardTime_le hn k v hv).trans_lt
    (by simpa only [n,Nat.cast_add,Nat.cast_one] using hm)

/-- FG for every base component of a finite genuine open cover, even when
intersections are disconnected. Actual component quotients, not nerve counts. -/
theorem finite_connected_open_cover_fg {X J : Type*} [TopologicalSpace X] [Finite J]
    (piece : J → Set X) (ho : ∀ j, IsOpen (piece j))
    [hPC : ∀ j, PathConnectedSpace ↥(piece j)]
    [hPair : ∀ i j, Finite (ZerothHomotopy ↥(piece i ∩ piece j))]
    [hFG : ∀ j, ∀ x : ↥(piece j), Group.FG (FundamentalGroup ↥(piece j) x)]
    (base : ↥(⋃ j, piece j)) : Group.FG (FundamentalGroup ↥(⋃ j, piece j) base) := by
  have he : (⋃ j ∈ (Set.univ : Set J), piece j) = ⋃ j, piece j := by simp
  have hall : ∀ b : ↥(⋃ j ∈ (Set.univ : Set J), piece j),
      Group.FG (FundamentalGroup ↥(⋃ j ∈ (Set.univ : Set J), piece j) b) := by
    intro b
    apply FinitePortFG.finite_port_group_fg Set.univ b
    intro p
    let cover : J → Set ↥(⋃ j ∈ (Set.univ : Set J), piece j) :=
      fun j => Subtype.val ⁻¹' piece j
    obtain ⟨n,s,hs0,hs1,hs⟩ := open_cover_segmentation cover
      (fun j => (ho j).preimage continuous_subtype_val) p (fun t => by
        obtain ⟨j,_,hj⟩ := Set.mem_iUnion₂.mp (p t).property
        exact ⟨j,hj⟩)
    refine ⟨p,⟨_root_.Path.Homotopy.refl p⟩,n,s,hs0,hs1,?_⟩
    intro k
    obtain ⟨j,hj⟩ := hs k
    exact ⟨j,Set.mem_univ _,hj⟩
  rw [he] at hall
  exact hall base

/-- Component saturation gives INJECTIVITY on the true path-component quotient.
No false subgroup-of-FG principle is used. -/
theorem finite_components_of_saturated_subset {X : Type*} [TopologicalSpace X]
    (S T : Set X) (hST : S ⊆ T)
    (hsat : ∀ x ∈ S, pathComponentIn T x ⊆ S)
    [Finite (ZerothHomotopy ↥T)] : Finite (ZerothHomotopy ↥S) := by
  let inc : C(↥S,↥T) := ⟨fun x => ⟨x.val,hST x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let f : ZerothHomotopy ↥S → ZerothHomotopy ↥T :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc x))
      (fun {x y} p => Quotient.sound ⟨p.map inc.continuous⟩)
  apply Finite.of_injective f
  intro u v huv
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective u
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective v
  obtain ⟨p⟩ := (zerothHomotopy_mk_eq_iff_joined (inc x) (inc y)).mp huv
  have hp (t : I) : (p t).val ∈ S := by
    apply hsat x.val x.property
    apply (joinedIn_iff_joined (hST x.property) (p t).property).mpr
    exact ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  let q : _root_.Path x y := {
    toFun := fun t => ⟨(p t).val,hp t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.source)
    target' := Subtype.ext (congrArg (fun z : ↥T => z.val) p.target) }
  exact Quotient.sound ⟨q⟩

/-- An open path component is a retract of the locally path-connected ambient
space (constant off this clopen component). Therefore its pi1 is a quotient,
not an arbitrary subgroup, of the ambient based pi1. -/
theorem pathComponent_group_fg {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (a : X) [Group.FG (FundamentalGroup X a)] :
    Group.FG (FundamentalGroup ↥(pathComponent a) ⟨a,mem_pathComponent_self a⟩) := by
  classical
  let F : X → X := fun x => if x ∈ pathComponent a then x else a
  have hF : Continuous F := Continuous.if
    (fun x hx => by
      have he : frontier (pathComponent a) = ∅ :=
        IsClopen.frontier_eq ⟨IsClosed.pathComponent a,IsOpen.pathComponent a⟩
      change x ∈ frontier (pathComponent a) at hx
      rw [he] at hx
      exact hx.elim) continuous_id continuous_const
  have hm (x : X) : F x ∈ pathComponent a := by
    dsimp [F]
    split_ifs with hx
    · exact hx
    · exact mem_pathComponent_self a
  let r : C(X,↥(pathComponent a)) := ⟨fun x => ⟨F x,hm x⟩,hF.subtype_mk _⟩
  let aa : ↥(pathComponent a) := ⟨a,mem_pathComponent_self a⟩
  have hra : r a = aa := by
    apply Subtype.ext
    change (if a ∈ pathComponent a then a else a) = a
    simp only [ite_self]
  let f := FundamentalGroup.mapOfEq r hra
  apply Group.fg_of_surjective (f := f)
  intro g
  obtain ⟨p,rfl⟩ := _root_.Path.Homotopic.Quotient.mk_surjective g
  let q : _root_.Path a a := p.map continuous_subtype_val
  refine ⟨_root_.Path.Homotopic.Quotient.mk q,?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change _root_.Path.Homotopic.Quotient.mk
    ((q.map r.continuous).cast hra.symm hra.symm) = _
  apply congrArg _root_.Path.Homotopic.Quotient.mk
  apply _root_.Path.ext
  funext t
  apply Subtype.ext
  change F (p t).val = (p t).val
  simp only [F,if_pos (p t).property]

theorem finite_connected_open_cover_univ_fg {X J : Type*} [TopologicalSpace X] [Finite J]
    (piece : J → Set X) (ho : ∀ j, IsOpen (piece j)) (hcover : (⋃ j, piece j) = Set.univ)
    [hPC : ∀ j, PathConnectedSpace ↥(piece j)]
    [hPair : ∀ i j, Finite (ZerothHomotopy ↥(piece i ∩ piece j))]
    [hFG : ∀ j, ∀ x : ↥(piece j), Group.FG (FundamentalGroup ↥(piece j) x)]
    (x : X) : Group.FG (FundamentalGroup X x) := by
  let a : ↥(⋃ j, piece j) := ⟨x,hcover.symm ▸ Set.mem_univ x⟩
  let inc : C(↥(⋃ j, piece j),X) := ⟨Subtype.val,continuous_subtype_val⟩
  letI := finite_connected_open_cover_fg piece ho a
  apply Group.fg_of_surjective (f := FundamentalGroup.map inc a)
  intro g
  obtain ⟨p,rfl⟩ := _root_.Path.Homotopic.Quotient.mk_surjective g
  let q : _root_.Path a a := {
    toFun := fun t => ⟨p t,hcover.symm.subset (Set.mem_univ (p t))⟩
    continuous_toFun := p.continuous.subtype_mk _
    source' := Subtype.ext p.source
    target' := Subtype.ext p.target }
  refine ⟨_root_.Path.Homotopic.Quotient.mk q,?_⟩
  change _root_.Path.Homotopic.Quotient.mk (q.map continuous_subtype_val) = _
  apply congrArg _root_.Path.Homotopic.Quotient.mk
  apply _root_.Path.ext
  rfl

end RauzyN4.OpenCoverFG
end
end TransferUnit2


section TransferUnit3

noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.DisconnectedCoverFG
open OpenCoverFG R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Retraction yields a SURJECTIVE based group map. This is the legitimate
finite-generation transfer, unlike taking an arbitrary subgroup. -/
theorem fg_of_retraction {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (r : C(X,Y)) (i : C(Y,X)) (hri : Function.LeftInverse r i)
    (b : Y) [Group.FG (FundamentalGroup X (i b))] : Group.FG (FundamentalGroup Y b) := by
  apply Group.fg_of_surjective (f := FundamentalGroup.mapOfEq r (hri b))
  intro g
  obtain ⟨p,rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  refine ⟨Path.Homotopic.Quotient.mk (p.map i.continuous),?_⟩
  rw [FundamentalGroup.mapOfEq_apply]
  change Path.Homotopic.Quotient.mk
    (((p.map i.continuous).map r.continuous).cast (hri b).symm (hri b).symm) = _
  apply congrArg Path.Homotopic.Quotient.mk
  apply Path.ext
  funext t
  exact hri (p t)

theorem componentIn_group_fg {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U : Set X) (hU : IsOpen U) (a : X) (b : ↥(pathComponentIn U a))
    [Group.FG (FundamentalGroup ↥U ⟨b.val,pathComponentIn_subset b.property⟩)] :
    Group.FG (FundamentalGroup ↥(pathComponentIn U a) b) := by
  classical
  letI : LocallyPathConnectedSpace ↥U := hU.locallyPathConnectedSpace
  let S : Set X := pathComponentIn U a
  let Q : Set ↥U := Subtype.val ⁻¹' S
  let u : ↥U := ⟨b.val,pathComponentIn_subset b.property⟩
  have he : Q = pathComponent u := by
    ext y
    change y.val ∈ pathComponentIn U a ↔ Joined u y
    rw [← pathComponentIn_congr b.property]
    exact joinedIn_iff_joined u.property y.property
  have hQ : IsClopen Q := he ▸ ⟨IsClosed.pathComponent u,IsOpen.pathComponent u⟩
  let F : ↥U → X := fun x => if x ∈ Q then x.val else b.val
  have hF : Continuous F := Continuous.if
    (fun x hx => by change x ∈ frontier Q at hx; rw [hQ.frontier_eq] at hx; exact hx.elim)
    continuous_subtype_val continuous_const
  have hm (x : ↥U) : F x ∈ S := by
    dsimp [F]
    split_ifs with hx
    · exact hx
    · exact b.property
  let r : C(↥U,↥S) := ⟨fun x => ⟨F x,hm x⟩,hF.subtype_mk _⟩
  let inc : C(↥S,↥U) := ⟨fun x => ⟨x.val,pathComponentIn_subset x.property⟩,
    continuous_subtype_val.subtype_mk _⟩
  have hri : Function.LeftInverse r inc := by
    intro y
    apply Subtype.ext
    change (if inc y ∈ Q then y.val else b.val) = y.val
    exact if_pos y.property
  exact fg_of_retraction r inc hri b

private theorem finite_component_pair {X : Type*} [TopologicalSpace X]
    (U V : Set X) (a b : X) [Finite (ZerothHomotopy ↥(U ∩ V))] :
    Finite (ZerothHomotopy ↥(pathComponentIn U a ∩ pathComponentIn V b)) := by
  apply finite_components_of_saturated_subset _ (U ∩ V)
    (fun x hx => ⟨pathComponentIn_subset hx.1,pathComponentIn_subset hx.2⟩)
  intro x hx y hy
  exact ⟨hx.1.trans (hy.mono Set.inter_subset_left),hx.2.trans (hy.mono Set.inter_subset_right)⟩

/-- Finite disconnected open covers are sufficient; every component and
intersection is the actual topological quotient, not a user-provided graph. -/
theorem finite_open_cover_fg {X J : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] [Finite J]
    (U : J → Set X) (hU : ∀ j, IsOpen (U j)) (hcover : (⋃ j, U j) = Set.univ)
    [hComp : ∀ j, Finite (ZerothHomotopy ↥(U j))]
    [hPair : ∀ i j, Finite (ZerothHomotopy ↥(U i ∩ U j))]
    [hFG : ∀ j, ∀ x : ↥(U j), Group.FG (FundamentalGroup ↥(U j) x)]
    (base : X) : Group.FG (FundamentalGroup X base) := by
  let Index := Σ j : J, ZerothHomotopy ↥(U j)
  let rep (i : Index) : ↥(U i.1) := componentRepresentative i.2
  let piece (i : Index) : Set X := pathComponentIn (U i.1) (rep i).val
  have ho (i : Index) : IsOpen (piece i) := (hU i.1).pathComponentIn _
  letI (i : Index) : PathConnectedSpace ↥(piece i) :=
    isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_pathComponentIn (rep i).property)
  letI (i j : Index) : Finite (ZerothHomotopy ↥(piece i ∩ piece j)) :=
    finite_component_pair (U i.1) (U j.1) (rep i).val (rep j).val
  letI (i : Index) (x : ↥(piece i)) : Group.FG (FundamentalGroup ↥(piece i) x) :=
    componentIn_group_fg (U i.1) (hU i.1) (rep i).val x
  have hc : (⋃ i : Index, piece i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    have hx : x ∈ ⋃ j, U j := hcover.symm ▸ Set.mem_univ x
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hx
    let k := ZerothHomotopy.mk (⟨x,hj⟩ : ↥(U j))
    exact Set.mem_iUnion.mpr ⟨⟨j,k⟩,(joinedIn_to_componentRepresentative k x hj rfl).symm⟩
  exact finite_connected_open_cover_univ_fg piece ho hc base

theorem saturated_subset_group_fg {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (S T : Set X) (hT : IsOpen T) (hST : S ⊆ T)
    (hsat : ∀ x ∈ S, pathComponentIn T x ⊆ S)
    (b : ↥S) [Group.FG (FundamentalGroup ↥T ⟨b.val,hST b.property⟩)] :
    Group.FG (FundamentalGroup ↥S b) := by
  classical
  letI : LocallyPathConnectedSpace ↥T := hT.locallyPathConnectedSpace
  let Q : Set ↥T := Subtype.val ⁻¹' S
  have hQo : IsOpen Q := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset ((IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x))
    intro y hy
    exact hsat x.val hx ((joinedIn_iff_joined x.property y.property).mpr hy)
  have hQco : IsOpen Qᶜ := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    apply Filter.mem_of_superset ((IsOpen.pathComponent x).mem_nhds (mem_pathComponent_self x))
    intro y hy hyS
    exact hx (hsat y.val hyS ((joinedIn_iff_joined y.property x.property).mpr hy.symm))
  have hQ : IsClopen Q := ⟨by simpa only [compl_compl] using hQco.isClosed_compl,hQo⟩
  let F : ↥T → X := fun x => if x ∈ Q then x.val else b.val
  have hF : Continuous F := Continuous.if
    (fun x hx => by change x ∈ frontier Q at hx; rw [hQ.frontier_eq] at hx; exact hx.elim)
    continuous_subtype_val continuous_const
  have hm (x : ↥T) : F x ∈ S := by
    dsimp [F]
    split_ifs with hx
    · exact hx
    · exact b.property
  let r : C(↥T,↥S) := ⟨fun x => ⟨F x,hm x⟩,hF.subtype_mk _⟩
  let inc : C(↥S,↥T) := ⟨fun x => ⟨x.val,hST x.property⟩,continuous_subtype_val.subtype_mk _⟩
  have hri : Function.LeftInverse r inc := by
    intro y
    apply Subtype.ext
    exact if_pos y.property
  exact fg_of_retraction r inc hri b

end RauzyN4.DisconnectedCoverFG
end
end TransferUnit3



section ImportedGoodCover0

set_option autoImplicit false
noncomputable section
open CategoryTheory Simplicial Opposite

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (f : E → ℝ)

def vertexLabelSingularMap : orderedSimplicialSet K.toPreAbstractSimplicialComplex ⟶
    TopCat.toSSet.obj (TopCat.of (ULift.{u} ℝ)) where
  app n := ↾fun s ↦ (TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} ℝ)) n).symm
    ⟨fun x ↦ ULift.up (DifferentialGeometry.Simplex.vertexMap (f ∘ s.val.obj) x),
      continuous_uliftUp.comp (DifferentialGeometry.Simplex.vertexMap (f ∘ s.val.obj)).continuous⟩
  naturality {m n} φ := by
    ext s
    apply (TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} ℝ)) n).injective
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    exact (DifferentialGeometry.Simplex.vertexMap_map (f ∘ s.val.obj) φ.unop.toOrderHom x).symm

def realizationVertexFunction :
    C(SSet.toTop.obj (orderedSimplicialSet K.toPreAbstractSimplicialComplex), ℝ) where
  toFun x := ((sSetTopAdj.homEquiv _ _).symm (vertexLabelSingularMap K f) x).down
  continuous_toFun := continuous_uliftDown.comp
    ((sSetTopAdj.homEquiv _ _).symm (vertexLabelSingularMap K f)).hom.continuous


theorem realizationVertexFunction_unit_apply {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    realizationVertexFunction K f ((TopCat.toSSetObjEquiv _ n)
      ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s) t) =
        DifferentialGeometry.Simplex.vertexMap (f ∘ s.val.obj) t := by
  have hh : sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex) ≫
      TopCat.toSSet.map ((sSetTopAdj.homEquiv _ _).symm (vertexLabelSingularMap K f)) =
        vertexLabelSingularMap K f :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply (vertexLabelSingularMap K f)
  exact congrArg (fun g ↦ ((TopCat.toSSetObjEquiv (TopCat.of (ULift.{u} ℝ)) n)
    (g.app n s) t).down) hh

def vertexFunction [Finite K.faces] : C(K.space, ℝ) :=
  (realizationVertexFunction K f).comp
    ⟨(geometricRealizationHomeomorphism K).symm,
      (geometricRealizationHomeomorphism K).symm.continuous⟩

theorem vertexFunction_geometricSimplexMap [Finite K.faces] {n : SimplexCategoryᵒᵖ}
    (s : (orderedSimplicialSet K.toPreAbstractSimplicialComplex).obj n)
    (t : stdSimplex ℝ (Fin (n.unop.len + 1))) :
    vertexFunction K f (geometricSimplexMap K s t) =
      DifferentialGeometry.Simplex.vertexMap (f ∘ s.val.obj) t := by
  let y := (TopCat.toSSetObjEquiv _ n)
    ((sSetTopAdj.unit.app (orderedSimplicialSet K.toPreAbstractSimplicialComplex)).app n s) t
  have hg : geometricRealizationHomeomorphism K y = geometricSimplexMap K s t :=
    geometricRealizationMap_unit_apply K s t
  change realizationVertexFunction K f
    ((geometricRealizationHomeomorphism K).symm (geometricSimplexMap K s t)) = _
  rw [← hg, Homeomorph.symm_apply_apply]
  exact realizationVertexFunction_unit_apply K f s t

theorem vertexFunction_geometricFaceHomeomorphism [Finite K.faces] {s : Finset E}
    (hs : s ∈ K.faces) (x : stdSimplex ℝ s) :
    vertexFunction K f
      ⟨(geometricFaceHomeomorphism K hs x).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs x).prop⟩ =
      DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ f i.val) x := by
  let n := s.card - 1
  have hn : s.card = n + 1 :=
    (Nat.sub_add_cancel (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs))).symm
  let e := (s.orderIsoOfFin hn).toEquiv
  let t := (DifferentialGeometry.Simplex.reindexHomeomorph e).symm x
  let a := (orderedSimplexOfFace K.toPreAbstractSimplicialComplex s hs hn).val
  have hg : geometricSimplexMap K a t =
      ⟨(geometricFaceHomeomorphism K hs x).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs x).prop⟩ := by
    apply Subtype.ext
    have he := DifferentialGeometry.Simplex.vertexMap_reindex e (fun i : s ↦ (i : E)) t
    rw [show DifferentialGeometry.Simplex.reindexHomeomorph e t = x from
      (DifferentialGeometry.Simplex.reindexHomeomorph e).apply_symm_apply x] at he
    exact he.symm
  rw [← hg, vertexFunction_geometricSimplexMap]
  have he := DifferentialGeometry.Simplex.vertexMap_reindex e (fun i : s ↦ f i.val) t
  rw [show DifferentialGeometry.Simplex.reindexHomeomorph e t = x from
    (DifferentialGeometry.Simplex.reindexHomeomorph e).apply_symm_apply x] at he
  exact he.symm


theorem vertexFunction_vertex [Finite K.faces] {p : E} (hp : {p} ∈ K.faces)
    (x : K.space) (hx : x.val = p) : vertexFunction K f x = f p := by
  let a : stdSimplex ℝ ({p} : Finset E) :=
    stdSimplex.vertex ⟨p, Finset.mem_singleton_self p⟩
  have hd : (⟨p, Finset.mem_singleton_self p⟩ : ({p} : Finset E)) = default :=
    Subsingleton.elim _ _
  have he : (geometricFaceHomeomorphism K hp a : E) = p := by
    simp [geometricFaceHomeomorphism_apply, DifferentialGeometry.Simplex.vertexMap_apply, a,
      stdSimplex.vertex, Pi.single_apply, hd]
  have hg : (⟨(geometricFaceHomeomorphism K hp a).val,
      Geometry.SimplicialComplex.convexHull_subset_space hp
        (geometricFaceHomeomorphism K hp a).prop⟩ : K.space) = x :=
    Subtype.ext (he.trans hx.symm)
  have h := vertexFunction_geometricFaceHomeomorphism K f hp a
  rw [hg] at h
  simpa [DifferentialGeometry.Simplex.vertexMap_apply, a, stdSimplex.vertex, Pi.single_apply, hd] using h

private theorem vertexMap_combo {ι G : Type*} [Fintype ι]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (v : ι → G)
    (x y : stdSimplex ℝ ι) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    DifferentialGeometry.Simplex.vertexMap v
      ⟨a • x.val + b • y.val, (convex_stdSimplex ℝ ι) x.prop y.prop ha hb hab⟩ =
      a • DifferentialGeometry.Simplex.vertexMap v x + b • DifferentialGeometry.Simplex.vertexMap v y := by
  simp only [DifferentialGeometry.Simplex.vertexMap_apply, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, Finset.smul_sum]

theorem vertexFunction_combo [Finite K.faces] {s : Finset E} (hs : s ∈ K.faces)
    (x y : K.space) (hx : x.val ∈ convexHull ℝ (s : Set E))
    (hy : y.val ∈ convexHull ℝ (s : Set E)) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    vertexFunction K f
      ⟨a • x.val + b • y.val, Geometry.SimplicialComplex.convexHull_subset_space hs
        ((convex_convexHull ℝ (s : Set E)) hx hy ha hb hab)⟩ =
      a * vertexFunction K f x + b * vertexFunction K f y := by
  let qx := (geometricFaceHomeomorphism K hs).symm ⟨x.val, hx⟩
  let qy := (geometricFaceHomeomorphism K hs).symm ⟨y.val, hy⟩
  have he (z : K.space) (hz : z.val ∈ convexHull ℝ (s : Set E)) :
      DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E))
        ((geometricFaceHomeomorphism K hs).symm ⟨z.val, hz⟩) = z.val :=
    congrArg (fun z : convexHull ℝ (s : Set E) ↦ z.val)
      ((geometricFaceHomeomorphism K hs).apply_symm_apply ⟨z.val, hz⟩)
  have hf (z : K.space) (hz : z.val ∈ convexHull ℝ (s : Set E)) :
      vertexFunction K f z = DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ f i.val)
        ((geometricFaceHomeomorphism K hs).symm ⟨z.val, hz⟩) := by
    have h := vertexFunction_geometricFaceHomeomorphism K f hs
      ((geometricFaceHomeomorphism K hs).symm ⟨z.val, hz⟩)
    have hz' : (⟨(geometricFaceHomeomorphism K hs
        ((geometricFaceHomeomorphism K hs).symm ⟨z.val, hz⟩)).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs
            ((geometricFaceHomeomorphism K hs).symm ⟨z.val, hz⟩)).prop⟩ : K.space) = z :=
      Subtype.ext (he z hz)
    rwa [hz'] at h
  let q : stdSimplex ℝ s := ⟨a • qx.val + b • qy.val,
    (convex_stdSimplex ℝ s) qx.prop qy.prop ha hb hab⟩
  have hq : (geometricFaceHomeomorphism K hs q : E) = a • x.val + b • y.val := by
    change DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E)) q = _
    rw [vertexMap_combo _ qx qy ha hb hab, he, he]
  have h := vertexFunction_geometricFaceHomeomorphism K f hs q
  have hg : (⟨(geometricFaceHomeomorphism K hs q).val,
      Geometry.SimplicialComplex.convexHull_subset_space hs
        (geometricFaceHomeomorphism K hs q).prop⟩ : K.space) =
      ⟨a • x.val + b • y.val, Geometry.SimplicialComplex.convexHull_subset_space hs
        ((convex_convexHull ℝ (s : Set E)) hx hy ha hb hab)⟩ := Subtype.ext hq
  rw [hg, vertexMap_combo _ qx qy ha hb hab] at h
  simpa only [smul_eq_mul, hf x hx, hf y hy] using h

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover0

section ImportedGoodCover1

set_option autoImplicit false
noncomputable section
open Set Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (p : E)


def vertexOpenStar : Set E := K.space \ (geometricFaceCostar K {p}).space


def puncturedVertexOpenStar : Set E := vertexOpenStar K p \ {p}


theorem geometricLink_disjoint_vertexOpenStar :
    Disjoint (geometricLink K {p}).space (vertexOpenStar K p) := by
  rw [Set.disjoint_left]
  intro x hx hstar
  exact hstar.2 (geometricLink_singleton_space_subset_costar K p hx)


def vertexHeight [Finite K.faces] : C(K.space, ℝ) :=
  vertexFunction K (fun q ↦ if q = p then 1 else 0)

theorem vertexHeight_face_of_mem [Finite K.faces] {s : Finset E}
    (hs : s ∈ K.faces) (hp : p ∈ s) (x : stdSimplex ℝ s) :
    vertexHeight K p
      ⟨(geometricFaceHomeomorphism K hs x).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs x).prop⟩ = x.val ⟨p, hp⟩ := by
  rw [vertexHeight, vertexFunction_geometricFaceHomeomorphism]
  change (∑ i : s, x.val i • (if i.val = p then (1 : ℝ) else 0)) = _
  classical
  rw [Finset.sum_eq_single (⟨p, hp⟩ : s)]
  · simp
  · intro i _ hi
    have hne : i.val ≠ p := fun h ↦ hi (Subtype.ext h)
    simp only [hne, if_false, smul_zero]
  · simp


theorem vertexHeight_face_of_not_mem [Finite K.faces] {s : Finset E}
    (hs : s ∈ K.faces) (hp : p ∉ s) (x : stdSimplex ℝ s) :
    vertexHeight K p
      ⟨(geometricFaceHomeomorphism K hs x).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs x).prop⟩ = 0 := by
  rw [vertexHeight, vertexFunction_geometricFaceHomeomorphism]
  apply Finset.sum_eq_zero
  intro i _
  have hne : i.val ≠ p := fun h ↦ hp (h ▸ i.prop)
  change x.val i • (if i.val = p then (1 : ℝ) else 0) = 0
  simp only [hne, if_false, smul_zero]

omit [LinearOrder E] in
private theorem geometricFace_induction_on (x : K.space) (P : K.space → Prop)
    (h : ∀ (s : Finset E) (hs : s ∈ K.faces) (a : stdSimplex ℝ s),
      P ⟨(geometricFaceHomeomorphism K hs a).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs
          (geometricFaceHomeomorphism K hs a).prop⟩) : P x := by
  obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
  let a := (geometricFaceHomeomorphism K hs).symm ⟨x.val, hx⟩
  have he : (⟨(geometricFaceHomeomorphism K hs a).val,
      Geometry.SimplicialComplex.convexHull_subset_space hs
        (geometricFaceHomeomorphism K hs a).prop⟩ : K.space) = x :=
    Subtype.ext (congrArg (fun y : convexHull ℝ (s : Set E) ↦ y.val)
      ((geometricFaceHomeomorphism K hs).apply_symm_apply ⟨x.val, hx⟩))
  exact he ▸ h s hs a


theorem vertexHeight_mem_Icc [Finite K.faces] (x : K.space) :
    vertexHeight K p x ∈ Icc (0 : ℝ) 1 := by
  apply geometricFace_induction_on K x
    (fun x ↦ vertexHeight K p x ∈ Icc (0 : ℝ) 1)
  intro s hs a
  by_cases hp : p ∈ s
  · rw [vertexHeight_face_of_mem K p hs hp]
    exact ⟨a.prop.1 _, stdSimplex.le_one a _⟩
  · rw [vertexHeight_face_of_not_mem K p hs hp]
    exact ⟨le_rfl, zero_le_one⟩


theorem vertexHeight_eq_zero_iff [Finite K.faces] (x : K.space) :
    vertexHeight K p x = 0 ↔ x.val ∈ (geometricFaceCostar K {p}).space := by
  constructor
  · apply geometricFace_induction_on K x
      (fun x ↦ vertexHeight K p x = 0 → x.val ∈ (geometricFaceCostar K {p}).space)
    intro s hs a ha
    by_cases hp : p ∈ s
    · rw [vertexHeight_face_of_mem K p hs hp] at ha
      have hh : DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E)) a ∈
          convexHull ℝ (s.erase p : Set E) := by
        have he : (fun i : s ↦ (i : E)) '' {i | i.val ≠ p} = (s.erase p : Set E) := by
          ext y
          simp only [Set.mem_image, Set.mem_ofPred_eq, mem_coe, mem_erase]
          constructor
          · rintro ⟨i, hi, rfl⟩
            exact ⟨hi, i.prop⟩
          · rintro ⟨hy, hs⟩
            exact ⟨⟨y, hs⟩, hy, rfl⟩
        rw [← he, DifferentialGeometry.Simplex.vertexMap_mem_convexHull_image_iff (K.indep hs)]
        intro i hi
        have he : i = (⟨p, hp⟩ : s) := Subtype.ext (by simpa using hi)
        simpa only [he] using ha
      have hne : (s.erase p).Nonempty :=
        Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hh⟩)
      exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨s.erase p, ⟨K.down_closed hs (Finset.erase_subset _ _) hne,
          by simp only [Finset.singleton_subset_iff, Finset.notMem_erase, not_false_eq_true]⟩, hh⟩
    · exact Geometry.SimplicialComplex.mem_space_iff.mpr
        ⟨s, ⟨hs, by simpa only [Finset.singleton_subset_iff] using hp⟩,
          (geometricFaceHomeomorphism K hs a).prop⟩
  · intro hx
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    have hp : p ∉ s := by simpa only [Finset.singleton_subset_iff] using hs.2
    let a := (geometricFaceHomeomorphism K hs.1).symm ⟨x.val, hx⟩
    have he : (⟨(geometricFaceHomeomorphism K hs.1 a).val,
        Geometry.SimplicialComplex.convexHull_subset_space hs.1
          (geometricFaceHomeomorphism K hs.1 a).prop⟩ : K.space) = x :=
      Subtype.ext (congrArg (fun y : convexHull ℝ (s : Set E) ↦ y.val)
        ((geometricFaceHomeomorphism K hs.1).apply_symm_apply ⟨x.val, hx⟩))
    rw [← he]
    exact vertexHeight_face_of_not_mem K p hs.1 hp a


theorem vertexHeight_pos_iff [Finite K.faces] (x : K.space) :
    0 < vertexHeight K p x ↔ x.val ∈ vertexOpenStar K p := by
  change 0 < vertexHeight K p x ↔ x.val ∈ K.space ∧
    x.val ∉ (geometricFaceCostar K {p}).space
  rw [and_iff_right x.prop, ← vertexHeight_eq_zero_iff K p x]
  exact lt_iff_le_and_ne.trans
    ((and_iff_right (vertexHeight_mem_Icc K p x).1).trans (ne_comm))


theorem eq_vertex_of_vertexHeight_eq_one [Finite K.faces] (x : K.space)
    (hx : vertexHeight K p x = 1) : x.val = p := by
  revert hx
  apply geometricFace_induction_on K x
    (fun x ↦ vertexHeight K p x = 1 → x.val = p)
  intro s hs a ha
  by_cases hp : p ∈ s
  · rw [vertexHeight_face_of_mem K p hs hp] at ha
    let i : s := ⟨p, hp⟩
    have hsum : ∑ j ∈ Finset.univ.erase i, a.val j = 0 := by
      have he := Finset.sum_erase_add Finset.univ a.val (Finset.mem_univ i)
      rw [a.prop.2, show a.val i = 1 from ha] at he
      exact add_left_injective 1 (he.trans (zero_add 1).symm)
    have hz (j : s) (hj : j ≠ i) : a.val j = 0 := by
      apply le_antisymm _ (a.prop.1 j)
      have hj' : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩
      have hle := Finset.single_le_sum (fun j _ ↦ a.prop.1 j) hj'
      exact hle.trans hsum.le
    change DifferentialGeometry.Simplex.vertexMap (fun j : s ↦ (j : E)) a = p
    rw [DifferentialGeometry.Simplex.vertexMap_apply, Finset.sum_eq_single i]
    · change a.val i • p = p
      rw [show a.val i = 1 from ha, one_smul]
    · intro j _ hj
      rw [hz j hj, zero_smul]
    · simp
  · rw [vertexHeight_face_of_not_mem K p hs hp] at ha
    exact (zero_ne_one ha).elim


theorem vertexHeight_eq_one_iff [Finite K.faces] (hp : {p} ∈ K.faces) (x : K.space) :
    vertexHeight K p x = 1 ↔ x.val = p := by
  constructor
  · exact eq_vertex_of_vertexHeight_eq_one K p x
  · intro hx
    change vertexFunction K (fun q ↦ if q = p then 1 else 0) x = 1
    rw [vertexFunction_vertex K _ hp x hx, if_pos rfl]

theorem vertexHeight_mem_Ioo_iff [Finite K.faces] (hp : {p} ∈ K.faces) (x : K.space) :
    vertexHeight K p x ∈ Ioo (0 : ℝ) 1 ↔ x.val ∈ puncturedVertexOpenStar K p := by
  change (0 < vertexHeight K p x ∧ vertexHeight K p x < 1) ↔
    x.val ∈ vertexOpenStar K p ∧ x.val ∉ {p}
  rw [vertexHeight_pos_iff, Set.mem_singleton_iff,
    lt_iff_le_and_ne, and_iff_right (vertexHeight_mem_Icc K p x).2]
  exact and_congr Iff.rfl (not_congr (vertexHeight_eq_one_iff K p hp x))

private theorem normalize_vertexMap_mem_hull_erase {s : Finset E} (hp : p ∈ s)
    (a : stdSimplex ℝ s) (ha : a.val ⟨p, hp⟩ < 1) :
    (1 - a.val ⟨p, hp⟩)⁻¹ •
      (DifferentialGeometry.Simplex.vertexMap (fun i : s ↦ (i : E)) a - a.val ⟨p, hp⟩ • p) ∈
        convexHull ℝ (s.erase p : Set E) := by
  classical
  let i : s := ⟨p, hp⟩
  have hpos : 0 < 1 - a.val i := sub_pos.mpr ha
  have hsum : ∑ j ∈ Finset.univ.erase i, a.val j = 1 - a.val i := by
    have he := Finset.sum_erase_add Finset.univ a.val (Finset.mem_univ i)
    rw [a.prop.2] at he
    exact eq_sub_of_add_eq he
  have hweights : ∑ j ∈ Finset.univ.erase i, (1 - a.val i)⁻¹ * a.val j = 1 := by
    rw [← Finset.mul_sum, hsum, inv_mul_cancel₀ hpos.ne']
  have hv : ∑ j ∈ Finset.univ.erase i, a.val j • j.val =
      DifferentialGeometry.Simplex.vertexMap (fun j : s ↦ (j : E)) a - a.val i • p := by
    exact eq_sub_of_add_eq
      (Finset.sum_erase_add Finset.univ (fun j : s ↦ a.val j • j.val) (Finset.mem_univ i))
  have hh : (∑ j ∈ Finset.univ.erase i, ((1 - a.val i)⁻¹ * a.val j) • j.val) ∈
      convexHull ℝ (s.erase p : Set E) := by
    apply (convex_convexHull ℝ (s.erase p : Set E)).sum_mem
      (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hpos.le) (a.prop.1 j)) hweights
    intro j hj
    apply subset_convexHull
    have hji := (Finset.mem_erase.mp hj).1
    exact Finset.mem_erase.mpr ⟨fun h ↦ hji (Subtype.ext h), j.prop⟩
  simpa only [mul_smul, ← Finset.smul_sum, hv] using hh

theorem vertex_normalization_mem_link [Finite K.faces] (hp : {p} ∈ K.faces)
    (x : puncturedVertexOpenStar K p) :
    (1 - vertexHeight K p ⟨x.val, x.prop.1.1⟩)⁻¹ •
      (x.val - vertexHeight K p ⟨x.val, x.prop.1.1⟩ • p) ∈ (geometricLink K {p}).space := by
  have hx : vertexHeight K p ⟨x.val, x.prop.1.1⟩ ∈ Ioo (0 : ℝ) 1 :=
    (vertexHeight_mem_Ioo_iff K p hp _).mpr x.prop
  obtain ⟨s, hs, hxs⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop.1.1
  let a := (geometricFaceHomeomorphism K hs).symm ⟨x.val, hxs⟩
  have he : (geometricFaceHomeomorphism K hs a : E) = x.val :=
    congrArg (fun z : convexHull ℝ (s : Set E) ↦ z.val)
      ((geometricFaceHomeomorphism K hs).apply_symm_apply ⟨x.val, hxs⟩)
  have hg : (⟨(geometricFaceHomeomorphism K hs a).val,
      Geometry.SimplicialComplex.convexHull_subset_space hs
        (geometricFaceHomeomorphism K hs a).prop⟩ : K.space) =
      ⟨x.val, x.prop.1.1⟩ := Subtype.ext he
  have hps : p ∈ s := by
    by_contra h
    have hz := vertexHeight_face_of_not_mem K p hs h a
    rw [hg] at hz
    exact hx.1.ne' hz
  have hh := vertexHeight_face_of_mem K p hs hps a
  rw [hg] at hh
  have ha : a.val ⟨p, hps⟩ < 1 := hh ▸ hx.2
  have hn := normalize_vertexMap_mem_hull_erase p hps a ha
  change (1 - a.val ⟨p, hps⟩)⁻¹ •
    ((geometricFaceHomeomorphism K hs a : E) - a.val ⟨p, hps⟩ • p) ∈ _ at hn
  rw [he, ← hh] at hn
  have hne : (s.erase p).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hn⟩)
  apply Geometry.SimplicialComplex.mem_space_iff.mpr
  refine ⟨s.erase p, (mem_geometricLink_singleton K p _).mpr ⟨hne, Finset.notMem_erase _ _, ?_⟩, hn⟩
  simpa only [Finset.insert_erase hps] using hs

theorem vertex_cone_mem_space (y : (geometricLink K {p}).space) (t : Ioo (0 : ℝ) 1) :
    t.val • p + (1 - t.val) • y.val ∈ K.space := by
  obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp y.prop
  have hs' := (mem_geometricLink_singleton K p s).mp hs
  have hp : p ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hy' : y.val ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    convexHull_mono (show (s : Set E) ⊆ ↑(insert p s) from Finset.subset_insert _ _) hy
  exact Geometry.SimplicialComplex.convexHull_subset_space hs'.2.2
    ((convex_convexHull ℝ _) hp hy' t.prop.1.le (sub_nonneg.mpr t.prop.2.le)
      (add_sub_cancel _ _))


theorem vertexHeight_cone [Finite K.faces] (hp : {p} ∈ K.faces)
    (y : (geometricLink K {p}).space) (t : Ioo (0 : ℝ) 1) :
    vertexHeight K p ⟨t.val • p + (1 - t.val) • y.val, vertex_cone_mem_space K p y t⟩ = t.val := by
  obtain ⟨s, hs, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp y.prop
  have hs' := (mem_geometricLink_singleton K p s).mp hs
  have hps : p ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    subset_convexHull ℝ _ (by simp)
  have hys : y.val ∈ convexHull ℝ (↑(insert p s) : Set E) :=
    convexHull_mono (show (s : Set E) ⊆ ↑(insert p s) from Finset.subset_insert _ _) hy
  let xp : K.space := ⟨p, Geometry.SimplicialComplex.convexHull_subset_space hs'.2.2 hps⟩
  let yp : K.space := ⟨y.val, Geometry.SimplicialComplex.convexHull_subset_space hs'.2.2 hys⟩
  have hxp : vertexHeight K p xp = 1 := (vertexHeight_eq_one_iff K p hp xp).mpr rfl
  have hyp : vertexHeight K p yp = 0 :=
    (vertexHeight_eq_zero_iff K p yp).mpr (geometricLink_singleton_space_subset_costar K p y.prop)
  have h := vertexFunction_combo K (fun q ↦ if q = p then 1 else 0) hs'.2.2
    xp yp hps hys t.prop.1.le (sub_nonneg.mpr t.prop.2.le) (add_sub_cancel _ _)
  change vertexHeight K p ⟨t.val • p + (1 - t.val) • y.val, _⟩ =
    t.val * vertexHeight K p xp + (1 - t.val) * vertexHeight K p yp at h
  simpa only [hxp, hyp, mul_one, mul_zero, add_zero] using h


theorem vertex_cone_mem_puncturedStar [Finite K.faces] (hp : {p} ∈ K.faces)
    (y : (geometricLink K {p}).space) (t : Ioo (0 : ℝ) 1) :
    t.val • p + (1 - t.val) • y.val ∈ puncturedVertexOpenStar K p := by
  apply (vertexHeight_mem_Ioo_iff K p hp
    ⟨_, vertex_cone_mem_space K p y t⟩).mp
  rw [vertexHeight_cone K p hp]
  exact t.prop


def vertexStarCoordinates [Finite K.faces] (hp : {p} ∈ K.faces) :
    C(puncturedVertexOpenStar K p, (geometricLink K {p}).space × Ioo (0 : ℝ) 1) where
  toFun x :=
    (⟨(1 - vertexHeight K p ⟨x.val, x.prop.1.1⟩)⁻¹ •
        (x.val - vertexHeight K p ⟨x.val, x.prop.1.1⟩ • p),
      vertex_normalization_mem_link K p hp x⟩,
      ⟨vertexHeight K p ⟨x.val, x.prop.1.1⟩,
        (vertexHeight_mem_Ioo_iff K p hp _).mpr x.prop⟩)
  continuous_toFun := by
    have hc : Continuous (fun x : puncturedVertexOpenStar K p ↦
        (⟨x.val, x.prop.1.1⟩ : K.space)) := continuous_subtype_val.subtype_mk _
    have hh := (vertexHeight K p).continuous.comp hc
    have hi : Continuous (fun x : puncturedVertexOpenStar K p ↦
        (1 - vertexHeight K p ⟨x.val, x.prop.1.1⟩)⁻¹) :=
      (continuous_const.sub hh).inv₀ (fun x ↦
        (sub_pos.mpr ((vertexHeight_mem_Ioo_iff K p hp _).mpr x.prop).2).ne')
    exact ((hi.smul (continuous_subtype_val.sub (hh.smul continuous_const))).subtype_mk _).prodMk
      (hh.subtype_mk _)

def vertexStarCone [Finite K.faces] (hp : {p} ∈ K.faces) :
    C((geometricLink K {p}).space × Ioo (0 : ℝ) 1, puncturedVertexOpenStar K p) where
  toFun z := ⟨z.2.val • p + (1 - z.2.val) • z.1.val,
    vertex_cone_mem_puncturedStar K p hp z.1 z.2⟩
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_snd).smul continuous_const).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _


@[simp]
theorem vertexStarCoordinates_fst_val [Finite K.faces] (hp : {p} ∈ K.faces)
    (x : puncturedVertexOpenStar K p) :
    (vertexStarCoordinates K p hp x).1.val =
      (1 - vertexHeight K p ⟨x.val, x.prop.1.1⟩)⁻¹ •
        (x.val - vertexHeight K p ⟨x.val, x.prop.1.1⟩ • p) := rfl


@[simp]
theorem vertexStarCoordinates_snd_val [Finite K.faces] (hp : {p} ∈ K.faces)
    (x : puncturedVertexOpenStar K p) :
    (vertexStarCoordinates K p hp x).2.val = vertexHeight K p ⟨x.val, x.prop.1.1⟩ := rfl


@[simp]
theorem vertexStarCone_val [Finite K.faces] (hp : {p} ∈ K.faces)
    (z : (geometricLink K {p}).space × Ioo (0 : ℝ) 1) :
    (vertexStarCone K p hp z).val = z.2.val • p + (1 - z.2.val) • z.1.val := rfl


@[simp]
theorem vertexStarCone_coordinates [Finite K.faces] (hp : {p} ∈ K.faces)
    (x : puncturedVertexOpenStar K p) :
    vertexStarCone K p hp (vertexStarCoordinates K p hp x) = x := by
  apply Subtype.ext
  let h := vertexHeight K p ⟨x.val, x.prop.1.1⟩
  have hh : 1 - h ≠ 0 :=
    (sub_pos.mpr ((vertexHeight_mem_Ioo_iff K p hp _).mpr x.prop).2).ne'
  change h • p + (1 - h) • ((1 - h)⁻¹ • (x.val - h • p)) = x.val
  rw [smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]


@[simp]
theorem vertexStarCoordinates_cone [Finite K.faces] (hp : {p} ∈ K.faces)
    (z : (geometricLink K {p}).space × Ioo (0 : ℝ) 1) :
    vertexStarCoordinates K p hp (vertexStarCone K p hp z) = z := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 - vertexHeight K p ⟨z.2.val • p + (1 - z.2.val) • z.1.val, _⟩)⁻¹ •
      (z.2.val • p + (1 - z.2.val) • z.1.val -
        vertexHeight K p ⟨z.2.val • p + (1 - z.2.val) • z.1.val, _⟩ • p) = z.1.val
    rw [vertexHeight_cone K p hp, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr z.2.prop.2).ne', one_smul]
  · apply Subtype.ext
    exact vertexHeight_cone K p hp z.1 z.2

def puncturedVertexStarHomeomorphism [Finite K.faces] (hp : {p} ∈ K.faces) :
    puncturedVertexOpenStar K p ≃ₜ (geometricLink K {p}).space × Ioo (0 : ℝ) 1 where
  toFun := vertexStarCoordinates K p hp
  invFun := vertexStarCone K p hp
  left_inv := vertexStarCone_coordinates K p hp
  right_inv := vertexStarCoordinates_cone K p hp
  continuous_toFun := (vertexStarCoordinates K p hp).continuous
  continuous_invFun := (vertexStarCone K p hp).continuous


@[simp]
theorem puncturedVertexStarHomeomorphism_apply [Finite K.faces] (hp : {p} ∈ K.faces)
    (x : puncturedVertexOpenStar K p) :
    puncturedVertexStarHomeomorphism K p hp x = vertexStarCoordinates K p hp x := rfl


@[simp]
theorem puncturedVertexStarHomeomorphism_symm_apply [Finite K.faces] (hp : {p} ∈ K.faces)
    (z : (geometricLink K {p}).space × Ioo (0 : ℝ) 1) :
    (puncturedVertexStarHomeomorphism K p hp).symm z = vertexStarCone K p hp z := rfl


theorem isOpen_vertexOpenStar [Finite K.faces] :
    IsOpen ((Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p) := by
  have he : (Subtype.val : K.space → E) ⁻¹' vertexOpenStar K p =
      (vertexHeight K p) ⁻¹' Ioi (0 : ℝ) := by
    ext x
    exact (vertexHeight_pos_iff K p x).symm
  rw [he]
  exact isOpen_Ioi.preimage (vertexHeight K p).continuous


theorem isOpen_puncturedVertexOpenStar [Finite K.faces] :
    IsOpen ((Subtype.val : K.space → E) ⁻¹' puncturedVertexOpenStar K p) :=
  (isOpen_vertexOpenStar K p).inter
    ((isClosed_singleton.preimage continuous_subtype_val).isOpen_compl)

theorem isEmpty_puncturedVertexOpenStar_iff [Finite K.faces] (hp : {p} ∈ K.faces) :
    IsEmpty (puncturedVertexOpenStar K p) ↔ IsEmpty (geometricLink K {p}).space := by
  constructor
  · intro h
    exact ⟨fun y ↦ h.false (vertexStarCone K p hp (y, ⟨1 / 2, by constructor <;> norm_num⟩))⟩
  · intro h
    exact ⟨fun x ↦ h.false (vertexStarCoordinates K p hp x).1⟩

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover1

section ImportedGoodCover2

set_option autoImplicit false
noncomputable section
open Set Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (s : Finset E) (hs : s ∈ K.faces)


def geometricFaceBarycenter : K.space :=
  ⟨s.centroid ℝ id, Geometry.SimplicialComplex.convexHull_subset_space hs
    (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))⟩

omit [LinearOrder E] in
@[simp]
theorem geometricFaceBarycenter_val :
    (geometricFaceBarycenter K s hs).val = s.centroid ℝ id := rfl

omit [LinearOrder E] in
theorem geometricFaceHomeomorphism_barycenter [Nonempty s] :
    (geometricFaceHomeomorphism K hs stdSimplex.barycenter).val = s.centroid ℝ id := by
  rw [← Finset.centroid_univ ℝ s, Finset.centroid_def,
    Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ Finset.univ_nonempty)]
  simp only [geometricFaceHomeomorphism_apply, DifferentialGeometry.Simplex.vertexMap_apply,
    stdSimplex.barycenter_apply, Finset.centroidWeights_apply, Finset.card_univ]

omit [LinearOrder E] in
theorem geometricFaceBarycenter_mem_convexHull :
    (geometricFaceBarycenter K s hs).val ∈ convexHull ℝ (s : Set E) :=
  s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs)

theorem vertexHeight_geometricFaceBarycenter [Finite K.faces] (p : E) :
    vertexHeight K p (geometricFaceBarycenter K s hs) =
      if p ∈ s then (s.card : ℝ)⁻¹ else 0 := by
  let : Nonempty s := (K.nonempty_of_mem_faces hs).to_subtype
  have he : (⟨(geometricFaceHomeomorphism K hs stdSimplex.barycenter).val,
      Geometry.SimplicialComplex.convexHull_subset_space hs
        (geometricFaceHomeomorphism K hs stdSimplex.barycenter).prop⟩ : K.space) =
      geometricFaceBarycenter K s hs :=
    Subtype.ext (geometricFaceHomeomorphism_barycenter K s hs)
  rw [← he]
  by_cases hp : p ∈ s
  · rw [vertexHeight_face_of_mem K p hs hp, if_pos hp]
    simp only [stdSimplex.barycenter_apply, Fintype.card_coe]
  · rw [vertexHeight_face_of_not_mem K p hs hp, if_neg hp]

theorem vertexHeight_geometricFaceBarycenter_pos_iff [Finite K.faces] (p : E) :
    0 < vertexHeight K p (geometricFaceBarycenter K s hs) ↔ p ∈ s := by
  rw [vertexHeight_geometricFaceBarycenter]
  split_ifs with hp
  · exact iff_of_true (inv_pos.mpr (Nat.cast_pos.mpr
      (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)))) hp
  · exact iff_of_false (lt_irrefl 0) hp

omit [LinearOrder E] in
theorem geometricFaceBarycenter_not_mem_costar :
    (geometricFaceBarycenter K s hs).val ∉ (geometricFaceCostar K s).space := by
  let : Nonempty s := (K.nonempty_of_mem_faces hs).to_subtype
  intro h
  rw [geometricFaceBarycenter_val, ← geometricFaceHomeomorphism_barycenter K s hs] at h
  have hb := (vertexMap_mem_geometricFaceCostar_iff K hs stdSimplex.barycenter).mp h
  exact DifferentialGeometry.Simplex.boundary_ne_barycenter hb rfl

omit [LinearOrder E] in
theorem geometricFaceBarycenter_mem_face_iff (t : Finset E) (ht : t ∈ K.faces) :
    (geometricFaceBarycenter K s hs).val ∈ convexHull ℝ (t : Set E) ↔ s ⊆ t := by
  constructor
  · intro hx
    by_contra hst
    exact geometricFaceBarycenter_not_mem_costar K s hs
      (Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ⟨ht, hst⟩, hx⟩)
  · intro hst
    exact convexHull_mono (show (s : Set E) ⊆ t from hst)
      (geometricFaceBarycenter_mem_convexHull K s hs)

omit [LinearOrder E] in
theorem geometricFaceBarycenter_mem_subcomplex_iff (L : Geometry.SimplicialComplex ℝ E)
    (hLK : L ≤ K) :
    (geometricFaceBarycenter K s hs).val ∈ L.space ↔ s ∈ L.faces := by
  constructor
  · intro hx
    obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact L.down_closed ht ((geometricFaceBarycenter_mem_face_iff K s hs t (hLK ht)).mp hxt)
      (K.nonempty_of_mem_faces hs)
  · intro hsL
    exact Geometry.SimplicialComplex.convexHull_subset_space hsL
      (geometricFaceBarycenter_mem_convexHull K s hs)

omit [LinearOrder E] in
theorem geometricFaceBarycenter_eq_iff (t : Finset E) (ht : t ∈ K.faces) :
    geometricFaceBarycenter K s hs = geometricFaceBarycenter K t ht ↔ s = t := by
  constructor
  · intro he
    have hval := congrArg Subtype.val he
    apply Finset.Subset.antisymm
    · apply (geometricFaceBarycenter_mem_face_iff K s hs t ht).mp
      rw [hval]
      exact geometricFaceBarycenter_mem_convexHull K t ht
    · apply (geometricFaceBarycenter_mem_face_iff K t ht s hs).mp
      rw [← hval]
      exact geometricFaceBarycenter_mem_convexHull K s hs
  · rintro rfl
    rfl

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover2

section ImportedGoodCover3

set_option autoImplicit false
noncomputable section

namespace DifferentialGeometry.Topology.SimplicialComplex

variable {ι : Type*} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι) (s : Finset ι)


def faceShell : PreAbstractSimplicialComplex ι where
  faces := {t | t ∈ K ∧ t ∪ s ∈ K ∧ ¬s ⊆ t}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨(K.isRelLowerSet_faces ht.1).1, ?_⟩
    intro u hut hu
    refine ⟨(K.isRelLowerSet_faces ht.1).2 hut hu,
      (K.isRelLowerSet_faces ht.2.1).2 (Finset.union_subset_union hut (Finset.Subset.refl _))
        (hu.mono Finset.subset_union_left), ?_⟩
    exact fun hsu ↦ ht.2.2 (hsu.trans hut)


@[simp]
theorem mem_faceShell (t : Finset ι) :
    t ∈ faceShell K s ↔ t ∈ K ∧ t ∪ s ∈ K ∧ ¬s ⊆ t := Iff.rfl


theorem faceShell_le_costar : faceShell K s ≤ faceCostar K s :=
  fun _ ht ↦ ⟨ht.1, ht.2.2⟩


theorem faceShell_le : faceShell K s ≤ K := fun _ ht ↦ ht.1


instance finite_faceShell_faces [Finite K.faces] : Finite (faceShell K s).faces :=
  Set.Finite.to_subtype ((Set.toFinite K.faces).subset (faceShell_le K s))


theorem faceShell_singleton (p : ι) : faceShell K {p} = link K {p} := by
  apply PreAbstractSimplicialComplex.ext
  ext t
  change (t ∈ K ∧ t ∪ {p} ∈ K ∧ ¬{p} ⊆ t) ↔
    (t.Nonempty ∧ Disjoint {p} t ∧ {p} ∪ t ∈ K)
  simp only [Finset.singleton_subset_iff, Finset.disjoint_singleton_left]
  constructor
  · rintro ⟨ht, htp, hp⟩
    exact ⟨(K.isRelLowerSet_faces ht).1, hp, by simpa only [Finset.union_comm] using htp⟩
  · rintro ⟨ht, hp, hpt⟩
    exact ⟨(K.isRelLowerSet_faces hpt).2 Finset.subset_union_right ht,
      by simpa only [Finset.union_comm] using hpt, hp⟩

section Geometry

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  [DecidableEq E] (K : Geometry.SimplicialComplex 𝕜 E) (s : Finset E)


def geometricFaceShell : Geometry.SimplicialComplex 𝕜 E where
  toPreAbstractSimplicialComplex := faceShell K.toPreAbstractSimplicialComplex s
  indep ht := K.indep ht.1
  inter_subset_convexHull ht hu := K.inter_subset_convexHull ht.1 hu.1


@[simp]
theorem geometricFaceShell_toPreAbstractSimplicialComplex :
    (geometricFaceShell K s).toPreAbstractSimplicialComplex =
      faceShell K.toPreAbstractSimplicialComplex s := rfl


theorem geometricFaceShell_le : geometricFaceShell K s ≤ K := fun _ ht ↦ ht.1


theorem geometricFaceShell_le_costar : geometricFaceShell K s ≤ geometricFaceCostar K s :=
  fun _ ht ↦ ⟨ht.1, ht.2.2⟩


instance finite_geometricFaceShell_faces [Finite K.faces] : Finite (geometricFaceShell K s).faces :=
  inferInstanceAs (Finite (faceShell K.toPreAbstractSimplicialComplex s).faces)

theorem geometricFaceShell_singleton (p : E) : geometricFaceShell K {p} = geometricLink K {p} :=
  Geometry.SimplicialComplex.ext (congrArg PreAbstractSimplicialComplex.faces
    (faceShell_singleton K.toPreAbstractSimplicialComplex p))

end Geometry

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover3

section ImportedGoodCover4

set_option autoImplicit false
noncomputable section
open Set Finset

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) (s : Finset E)


def faceOpenStar : Set E := K.space \ (geometricFaceCostar K s).space


def puncturedFaceOpenStar : Set E := faceOpenStar K s \ {s.centroid ℝ id}

omit [LinearOrder E] in
@[simp]
theorem faceOpenStar_singleton (p : E) : faceOpenStar K {p} = vertexOpenStar K p := rfl

omit [LinearOrder E] in
@[simp]
theorem puncturedFaceOpenStar_singleton (p : E) :
    puncturedFaceOpenStar K {p} = puncturedVertexOpenStar K p := by
  simp only [puncturedFaceOpenStar, faceOpenStar_singleton, Finset.centroid_singleton,
    id_eq, puncturedVertexOpenStar]

omit [LinearOrder E] in
theorem mem_geometricFaceCostar_iff {x : E} :
    x ∈ (geometricFaceCostar K s).space ↔
      ∃ p ∈ s, x ∈ (geometricFaceCostar K {p}).space := by
  constructor
  · intro hx
    obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    obtain ⟨p, hp, hpt⟩ := Finset.not_subset.mp ht.2
    exact ⟨p, hp, Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t, ⟨ht.1, by simpa only [Finset.singleton_subset_iff] using hpt⟩, hx⟩⟩
  · rintro ⟨p, hp, hx⟩
    obtain ⟨t, ht, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx
    exact Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t, ⟨ht.1, fun hst ↦ ht.2 (by simpa only [Finset.singleton_subset_iff] using hst hp)⟩, hx⟩

theorem mem_faceOpenStar_iff [Finite K.faces] (x : K.space) :
    x.val ∈ faceOpenStar K s ↔ ∀ p ∈ s, 0 < vertexHeight K p x := by
  change (x.val ∈ K.space ∧ x.val ∉ (geometricFaceCostar K s).space) ↔ _
  rw [and_iff_right x.prop, mem_geometricFaceCostar_iff]
  simp only [not_exists, not_and]
  apply forall_congr'
  intro p
  apply forall_congr'
  intro hp
  rw [vertexHeight_pos_iff]
  exact (and_iff_right x.prop).symm

theorem subset_of_mem_faceOpenStar {x : E} (hx : x ∈ faceOpenStar K s)
    {t : Finset E} (ht : t ∈ K.faces) (hxt : x ∈ convexHull ℝ (t : Set E)) : s ⊆ t := by
  by_contra hst
  exact hx.2 (Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t, ⟨ht, hst⟩, hxt⟩)


theorem geometricFaceBarycenter_mem_faceOpenStar [Finite K.faces] (hs : s ∈ K.faces) :
    (geometricFaceBarycenter K s hs).val ∈ faceOpenStar K s := by
  rw [mem_faceOpenStar_iff]
  intro p hp
  exact (vertexHeight_geometricFaceBarycenter_pos_iff K s hs p).mpr hp

private theorem face_coordinates [Finite K.faces] {t : Finset E} (ht : t ∈ K.faces)
    (x : K.space) (hx : x.val ∈ convexHull ℝ (t : Set E)) :
    (∑ p ∈ t, vertexHeight K p x = 1) ∧
      (∑ p ∈ t, vertexHeight K p x • p = x.val) := by
  let a := (geometricFaceHomeomorphism K ht).symm ⟨x.val, hx⟩
  have he : (⟨(geometricFaceHomeomorphism K ht a).val,
      Geometry.SimplicialComplex.convexHull_subset_space ht
        (geometricFaceHomeomorphism K ht a).prop⟩ : K.space) = x :=
    Subtype.ext (congrArg (fun z : convexHull ℝ (t : Set E) ↦ z.val)
      ((geometricFaceHomeomorphism K ht).apply_symm_apply ⟨x.val, hx⟩))
  have hh (p : t) : vertexHeight K p.val x = a.val p := by
    rw [← he, vertexHeight_face_of_mem K p.val ht p.prop]
  constructor
  · rw [← Finset.sum_attach]
    change ∑ p : t, vertexHeight K p.val x = 1
    simp only [hh, a.prop.2]
  · rw [← Finset.sum_attach]
    change ∑ p : t, vertexHeight K p.val x • p.val = x.val
    simp only [hh]
    exact congrArg Subtype.val he

def faceHeight [Finite K.faces] (hs : s ∈ K.faces) : C(K.space, ℝ) where
  toFun x := (s.card : ℝ) * s.inf' (K.nonempty_of_mem_faces hs) (fun p ↦ vertexHeight K p x)
  continuous_toFun := continuous_const.mul
    (Continuous.finset_inf'_apply (K.nonempty_of_mem_faces hs) (fun p _ ↦
      (vertexHeight K p).continuous))

@[simp]
theorem faceHeight_singleton [Finite K.faces] (p : E) (hp : {p} ∈ K.faces) :
    faceHeight K {p} hp = vertexHeight K p := by
  ext x
  simp only [faceHeight, ContinuousMap.coe_mk, Finset.card_singleton, Nat.cast_one,
    Finset.inf'_singleton, one_mul]


theorem exists_faceHeight_coordinate [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    ∃ p ∈ s, faceHeight K s hs x = (s.card : ℝ) * vertexHeight K p x := by
  obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' (K.nonempty_of_mem_faces hs)
    (fun p ↦ vertexHeight K p x)
  exact ⟨p, hp, congrArg ((s.card : ℝ) * ·) he⟩


theorem faceHeight_nonneg [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    0 ≤ faceHeight K s hs x := by
  apply mul_nonneg (Nat.cast_nonneg _)
  exact Finset.le_inf' (K.nonempty_of_mem_faces hs) _
    (fun p _ ↦ (vertexHeight_mem_Icc K p x).1)


theorem faceHeight_pos_iff [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    0 < faceHeight K s hs x ↔ x.val ∈ faceOpenStar K s := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
    (K.nonempty_of_mem_faces hs))
  rw [faceHeight, ContinuousMap.coe_mk, mul_pos_iff_of_pos_left hc, mem_faceOpenStar_iff]
  constructor
  · intro h p hp
    exact h.trans_le (Finset.inf'_le _ hp)
  · intro h
    obtain ⟨p, hp, he⟩ := Finset.exists_mem_eq_inf' (K.nonempty_of_mem_faces hs)
      (fun p ↦ vertexHeight K p x)
    rw [he]
    exact h p hp


theorem faceHeight_le_one [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    faceHeight K s hs x ≤ 1 := by
  by_cases hpos : 0 < faceHeight K s hs x
  · obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
    have hst := subset_of_mem_faceOpenStar K s ((faceHeight_pos_iff K s hs x).mp hpos) ht hxt
    have hsum : (∑ _p ∈ s, s.inf' (K.nonempty_of_mem_faces hs)
        (fun p ↦ vertexHeight K p x)) ≤ ∑ p ∈ s, vertexHeight K p x :=
      Finset.sum_le_sum (fun p hp ↦ Finset.inf'_le (fun p ↦ vertexHeight K p x) hp)
    have hsum' : faceHeight K s hs x ≤ ∑ p ∈ s, vertexHeight K p x := by
      change (s.card : ℝ) * s.inf' (K.nonempty_of_mem_faces hs)
        (fun p ↦ vertexHeight K p x) ≤ _
      simpa only [Finset.sum_const, nsmul_eq_mul] using hsum
    exact hsum'.trans ((Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun p _ _ ↦ (vertexHeight_mem_Icc K p x).1)).trans_eq (face_coordinates K ht x hxt).1)
  · exact (le_of_not_gt hpos).trans zero_le_one


theorem eq_geometricFaceBarycenter_of_faceHeight_eq_one [Finite K.faces]
    (hs : s ∈ K.faces) (x : K.space) (hx : faceHeight K s hs x = 1) :
    x = geometricFaceBarycenter K s hs := by
  have hc : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
    (K.nonempty_of_mem_faces hs))
  let m := s.inf' (K.nonempty_of_mem_faces hs) (fun p ↦ vertexHeight K p x)
  change (s.card : ℝ) * m = 1 at hx
  have hm : m = (s.card : ℝ)⁻¹ := by
    apply mul_left_cancel₀ (ne_of_gt hc)
    exact hx.trans (mul_inv_cancel₀ (ne_of_gt hc)).symm
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp x.prop
  have hst := subset_of_mem_faceOpenStar K s
    ((faceHeight_pos_iff K s hs x).mp (show 0 < (s.card : ℝ) * m by rw [hx]; exact zero_lt_one)) ht hxt
  have hsumle : ∑ p ∈ s, vertexHeight K p x ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg hst
      (fun p _ _ ↦ (vertexHeight_mem_Icc K p x).1)).trans_eq (face_coordinates K ht x hxt).1
  have hsumge : 1 ≤ ∑ p ∈ s, vertexHeight K p x := by
    have h : (∑ _p ∈ s, m) ≤ ∑ p ∈ s, vertexHeight K p x :=
      Finset.sum_le_sum (fun p hp ↦ Finset.inf'_le (fun p ↦ vertexHeight K p x) hp)
    simpa only [Finset.sum_const, nsmul_eq_mul, show (s.card : ℝ) * m = 1 from hx] using h
  have hsumeq : ∑ p ∈ s, vertexHeight K p x = 1 := le_antisymm hsumle hsumge
  have hcoords (p : E) (hp : p ∈ s) : vertexHeight K p x = (s.card : ℝ)⁻¹ := by
    have heq : ∑ _p ∈ s, m = ∑ p ∈ s, vertexHeight K p x := by
      simpa only [Finset.sum_const, nsmul_eq_mul, hsumeq] using hx
    exact ((Finset.sum_eq_sum_iff_of_le (fun p (hp : p ∈ s) ↦
      Finset.inf'_le (fun p ↦ vertexHeight K p x) hp)).mp heq p hp).symm.trans hm
  have hzero (p : E) (hpt : p ∈ t) (hps : p ∉ s) : vertexHeight K p x = 0 := by
    have hpinsert : insert p s ⊆ t := Finset.insert_subset hpt hst
    have hle := (Finset.sum_le_sum_of_subset_of_nonneg hpinsert
      (fun p _ _ ↦ (vertexHeight_mem_Icc K p x).1)).trans_eq (face_coordinates K ht x hxt).1
    rw [Finset.sum_insert hps, hsumeq] at hle
    exact le_antisymm (by linarith) (vertexHeight_mem_Icc K p x).1
  apply Subtype.ext
  rw [← (face_coordinates K ht x hxt).2, geometricFaceBarycenter_val,
    Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
      (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s (K.nonempty_of_mem_faces hs)),
    ← Finset.sum_subset hst (fun p hpt hps ↦ by rw [hzero p hpt hps, zero_smul])]
  exact Finset.sum_congr rfl (fun p hp ↦ by rw [hcoords p hp]; rfl)


@[simp]
theorem faceHeight_geometricFaceBarycenter [Finite K.faces] (hs : s ∈ K.faces) :
    faceHeight K s hs (geometricFaceBarycenter K s hs) = 1 := by
  obtain ⟨p, hp, he⟩ := exists_faceHeight_coordinate K s hs (geometricFaceBarycenter K s hs)
  rw [he, vertexHeight_geometricFaceBarycenter, if_pos hp]
  exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr
    (K.nonempty_of_mem_faces hs)))


theorem faceHeight_eq_one_iff [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    faceHeight K s hs x = 1 ↔ x = geometricFaceBarycenter K s hs := by
  constructor
  · exact eq_geometricFaceBarycenter_of_faceHeight_eq_one K s hs x
  · rintro rfl
    exact faceHeight_geometricFaceBarycenter K s hs

theorem faceHeight_mem_Ioo_iff [Finite K.faces] (hs : s ∈ K.faces) (x : K.space) :
    faceHeight K s hs x ∈ Ioo (0 : ℝ) 1 ↔ x.val ∈ puncturedFaceOpenStar K s := by
  change (0 < faceHeight K s hs x ∧ faceHeight K s hs x < 1) ↔
    (x.val ∈ faceOpenStar K s ∧ x.val ≠ s.centroid ℝ id)
  rw [faceHeight_pos_iff]
  apply and_congr_right
  intro _
  rw [lt_iff_le_and_ne, and_iff_right (faceHeight_le_one K s hs x)]
  exact (not_congr (faceHeight_eq_one_iff K s hs x)).trans
    (not_congr (Subtype.ext_iff))

omit [LinearOrder E] in
private theorem sum_smul_centroid (hs : s ∈ K.faces) (m : ℝ) :
    ∑ p ∈ s, m • p = ((s.card : ℝ) * m) • s.centroid ℝ id := by
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr (K.nonempty_of_mem_faces hs))
  rw [Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ s (K.nonempty_of_mem_faces hs)),
    Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Finset.centroidWeights_apply, id_eq, smul_smul]
  congr 1
  field_simp

theorem face_normalization_mem_shell [Finite K.faces] (hs : s ∈ K.faces)
    (x : puncturedFaceOpenStar K s) :
    (1 - faceHeight K s hs ⟨x.val, x.prop.1.1⟩)⁻¹ •
      (x.val - faceHeight K s hs ⟨x.val, x.prop.1.1⟩ • s.centroid ℝ id) ∈
        (geometricFaceShell K s).space := by
  let z : K.space := ⟨x.val, x.prop.1.1⟩
  let m := s.inf' (K.nonempty_of_mem_faces hs) (fun p ↦ vertexHeight K p z)
  let h := faceHeight K s hs z
  have hI : h ∈ Ioo (0 : ℝ) 1 := (faceHeight_mem_Ioo_iff K s hs z).mpr x.prop
  have hd : 0 < 1 - h := sub_pos.mpr hI.2
  have hm : (s.card : ℝ) * m = h := rfl
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp z.prop
  have hst := subset_of_mem_faceOpenStar K s x.prop.1 ht hxt
  obtain ⟨p, hp, hpm⟩ := Finset.exists_mem_eq_inf' (K.nonempty_of_mem_faces hs)
    (fun p ↦ vertexHeight K p z)
  let w : E → ℝ := fun q ↦ (1 - h)⁻¹ * (vertexHeight K q z - if q ∈ s then m else 0)
  have hw0 (q : E) : 0 ≤ w q := by
    apply mul_nonneg (inv_nonneg.mpr hd.le)
    by_cases hqs : q ∈ s
    · rw [if_pos hqs]
      exact sub_nonneg.mpr (Finset.inf'_le (fun p ↦ vertexHeight K p z) hqs)
    · rw [if_neg hqs, sub_zero]
      exact (vertexHeight_mem_Icc K q z).1
  have hsum : ∑ q ∈ t, w q = 1 := by
    simp only [w, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hst, Finset.sum_const, nsmul_eq_mul,
      (face_coordinates K ht z hxt).1, hm]
    exact inv_mul_cancel₀ (ne_of_gt hd)
  have hwp : w p = 0 := by
    change (1 - h)⁻¹ * (vertexHeight K p z - if p ∈ s then m else 0) = 0
    rw [if_pos hp, show vertexHeight K p z = m from hpm.symm, sub_self, mul_zero]
  have hsumerase : ∑ q ∈ t.erase p, w q = 1 := by
    rw [Finset.sum_erase_eq_sub (hst hp), hsum, hwp, sub_zero]
  have hvec : ∑ q ∈ t, w q • q = (1 - h)⁻¹ • (z.val - h • s.centroid ℝ id) := by
    simp only [w, mul_smul, ← Finset.smul_sum, sub_smul, Finset.sum_sub_distrib,
      (face_coordinates K ht z hxt).2, ite_smul, zero_smul, Finset.sum_ite_mem,
      Finset.inter_eq_right.mpr hst, sum_smul_centroid K s hs m, hm]
  have hvecerase : ∑ q ∈ t.erase p, w q • q =
      (1 - h)⁻¹ • (z.val - h • s.centroid ℝ id) := by
    rw [Finset.sum_erase_eq_sub (hst hp), hvec, hwp, zero_smul, sub_zero]
  have hh : (1 - h)⁻¹ • (z.val - h • s.centroid ℝ id) ∈
      convexHull ℝ (t.erase p : Set E) := by
    apply Finset.mem_convexHull.mpr
    refine ⟨w, fun q _ ↦ hw0 q, hsumerase, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hsumerase]
    exact hvecerase
  have hne : (t.erase p).Nonempty :=
    Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_, hh⟩)
  have hunion : t.erase p ∪ s = t := by
    apply Finset.Subset.antisymm (Finset.union_subset (Finset.erase_subset _ _) hst)
    intro q hqt
    by_cases hqp : q = p
    · exact Finset.mem_union_right _ (hqp.symm ▸ hp)
    · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hqp, hqt⟩)
  exact Geometry.SimplicialComplex.mem_space_iff.mpr ⟨t.erase p,
    ⟨K.down_closed ht (Finset.erase_subset _ _) hne, hunion.symm ▸ ht,
      fun h ↦ Finset.notMem_erase p t (h hp)⟩, hh⟩

theorem face_cone_mem_space (hs : s ∈ K.faces)
    (y : (geometricFaceShell K s).space) (a : Ioo (0 : ℝ) 1) :
    a.val • s.centroid ℝ id + (1 - a.val) • y.val ∈ K.space := by
  obtain ⟨t, ht, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp y.prop
  have hb : s.centroid ℝ id ∈ convexHull ℝ (↑(t ∪ s) : Set E) :=
    convexHull_mono (show (s : Set E) ⊆ ↑(t ∪ s) from Finset.subset_union_right)
      (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))
  have hy' : y.val ∈ convexHull ℝ (↑(t ∪ s) : Set E) :=
    convexHull_mono (show (t : Set E) ⊆ ↑(t ∪ s) from Finset.subset_union_left) hy
  exact Geometry.SimplicialComplex.convexHull_subset_space ht.2.1
    ((convex_convexHull ℝ _) hb hy' a.prop.1.le (sub_nonneg.mpr a.prop.2.le)
      (add_sub_cancel _ _))

theorem faceHeight_cone [Finite K.faces] (hs : s ∈ K.faces)
    (y : (geometricFaceShell K s).space) (a : Ioo (0 : ℝ) 1) :
    faceHeight K s hs
      ⟨a.val • s.centroid ℝ id + (1 - a.val) • y.val, face_cone_mem_space K s hs y a⟩ = a.val := by
  obtain ⟨t, ht, hy⟩ := Geometry.SimplicialComplex.mem_space_iff.mp y.prop
  have hb : s.centroid ℝ id ∈ convexHull ℝ (↑(t ∪ s) : Set E) :=
    convexHull_mono (show (s : Set E) ⊆ ↑(t ∪ s) from Finset.subset_union_right)
      (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))
  have hy' : y.val ∈ convexHull ℝ (↑(t ∪ s) : Set E) :=
    convexHull_mono (show (t : Set E) ⊆ ↑(t ∪ s) from Finset.subset_union_left) hy
  let z : K.space := ⟨a.val • s.centroid ℝ id + (1 - a.val) • y.val,
    face_cone_mem_space K s hs y a⟩
  let yp : K.space := ⟨y.val, Geometry.SimplicialComplex.convexHull_subset_space ht.1 hy⟩
  have hcoord (q : E) (hq : q ∈ s) : vertexHeight K q z =
      a.val * (s.card : ℝ)⁻¹ + (1 - a.val) * vertexHeight K q yp := by
    have h := vertexFunction_combo K (fun p ↦ if p = q then 1 else 0) ht.2.1
      (geometricFaceBarycenter K s hs) yp hb hy' a.prop.1.le
      (sub_nonneg.mpr a.prop.2.le) (add_sub_cancel _ _)
    change vertexHeight K q z = a.val * vertexHeight K q (geometricFaceBarycenter K s hs) +
      (1 - a.val) * vertexHeight K q yp at h
    simpa only [vertexHeight_geometricFaceBarycenter, if_pos hq] using h
  let m := s.inf' (K.nonempty_of_mem_faces hs) (fun q ↦ vertexHeight K q z)
  have hmle : a.val * (s.card : ℝ)⁻¹ ≤ m := by
    apply Finset.le_inf'
    intro q hq
    rw [hcoord q hq]
    exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr a.prop.2.le)
      (vertexHeight_mem_Icc K q yp).1)
  obtain ⟨p, hp, hpt⟩ := Finset.not_subset.mp ht.2.2
  have hpzero : vertexHeight K p yp = 0 := (vertexHeight_eq_zero_iff K p yp).mpr
    (Geometry.SimplicialComplex.mem_space_iff.mpr
      ⟨t, ⟨ht.1, by simpa only [Finset.singleton_subset_iff] using hpt⟩, hy⟩)
  have hmge : m ≤ a.val * (s.card : ℝ)⁻¹ := by
    have h := Finset.inf'_le (fun q ↦ vertexHeight K q z) hp
    simpa only [hcoord p hp, hpzero, mul_zero, add_zero] using h
  change (s.card : ℝ) * m = a.val
  rw [le_antisymm hmge hmle]
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr
    (Finset.card_ne_zero.mpr (K.nonempty_of_mem_faces hs))
  field_simp


theorem face_cone_mem_puncturedStar [Finite K.faces] (hs : s ∈ K.faces)
    (y : (geometricFaceShell K s).space) (a : Ioo (0 : ℝ) 1) :
    a.val • s.centroid ℝ id + (1 - a.val) • y.val ∈ puncturedFaceOpenStar K s := by
  apply (faceHeight_mem_Ioo_iff K s hs ⟨_, face_cone_mem_space K s hs y a⟩).mp
  rw [faceHeight_cone K s hs]
  exact a.prop


def faceStarCoordinates [Finite K.faces] (hs : s ∈ K.faces) :
    C(puncturedFaceOpenStar K s, (geometricFaceShell K s).space × Ioo (0 : ℝ) 1) where
  toFun x :=
    (⟨(1 - faceHeight K s hs ⟨x.val, x.prop.1.1⟩)⁻¹ •
        (x.val - faceHeight K s hs ⟨x.val, x.prop.1.1⟩ • s.centroid ℝ id),
      face_normalization_mem_shell K s hs x⟩,
      ⟨faceHeight K s hs ⟨x.val, x.prop.1.1⟩,
        (faceHeight_mem_Ioo_iff K s hs _).mpr x.prop⟩)
  continuous_toFun := by
    have hc : Continuous (fun x : puncturedFaceOpenStar K s ↦
        (⟨x.val, x.prop.1.1⟩ : K.space)) := continuous_subtype_val.subtype_mk _
    have hh := (faceHeight K s hs).continuous.comp hc
    have hi : Continuous (fun x : puncturedFaceOpenStar K s ↦
        (1 - faceHeight K s hs ⟨x.val, x.prop.1.1⟩)⁻¹) :=
      (continuous_const.sub hh).inv₀ (fun x ↦
        (sub_pos.mpr ((faceHeight_mem_Ioo_iff K s hs _).mpr x.prop).2).ne')
    exact ((hi.smul (continuous_subtype_val.sub (hh.smul continuous_const))).subtype_mk _).prodMk
      (hh.subtype_mk _)


def faceStarCone [Finite K.faces] (hs : s ∈ K.faces) :
    C((geometricFaceShell K s).space × Ioo (0 : ℝ) 1, puncturedFaceOpenStar K s) where
  toFun z := ⟨z.2.val • s.centroid ℝ id + (1 - z.2.val) • z.1.val,
    face_cone_mem_puncturedStar K s hs z.1 z.2⟩
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_snd).smul continuous_const).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
        (continuous_subtype_val.comp continuous_fst))).subtype_mk _


@[simp]
theorem faceStarCoordinates_fst_val [Finite K.faces] (hs : s ∈ K.faces)
    (x : puncturedFaceOpenStar K s) :
    (faceStarCoordinates K s hs x).1.val =
      (1 - faceHeight K s hs ⟨x.val, x.prop.1.1⟩)⁻¹ •
        (x.val - faceHeight K s hs ⟨x.val, x.prop.1.1⟩ • s.centroid ℝ id) := rfl


@[simp]
theorem faceStarCoordinates_snd_val [Finite K.faces] (hs : s ∈ K.faces)
    (x : puncturedFaceOpenStar K s) :
    (faceStarCoordinates K s hs x).2.val = faceHeight K s hs ⟨x.val, x.prop.1.1⟩ := rfl


@[simp]
theorem faceStarCone_val [Finite K.faces] (hs : s ∈ K.faces)
    (z : (geometricFaceShell K s).space × Ioo (0 : ℝ) 1) :
    (faceStarCone K s hs z).val = z.2.val • s.centroid ℝ id + (1 - z.2.val) • z.1.val := rfl


@[simp]
theorem faceStarCone_coordinates [Finite K.faces] (hs : s ∈ K.faces)
    (x : puncturedFaceOpenStar K s) :
    faceStarCone K s hs (faceStarCoordinates K s hs x) = x := by
  apply Subtype.ext
  let h := faceHeight K s hs ⟨x.val, x.prop.1.1⟩
  have hh : 1 - h ≠ 0 :=
    (sub_pos.mpr ((faceHeight_mem_Ioo_iff K s hs _).mpr x.prop).2).ne'
  change h • s.centroid ℝ id +
    (1 - h) • ((1 - h)⁻¹ • (x.val - h • s.centroid ℝ id)) = x.val
  rw [smul_smul, mul_inv_cancel₀ hh, one_smul, add_sub_cancel]


@[simp]
theorem faceStarCoordinates_cone [Finite K.faces] (hs : s ∈ K.faces)
    (z : (geometricFaceShell K s).space × Ioo (0 : ℝ) 1) :
    faceStarCoordinates K s hs (faceStarCone K s hs z) = z := by
  apply Prod.ext
  · apply Subtype.ext
    change (1 - faceHeight K s hs
      ⟨z.2.val • s.centroid ℝ id + (1 - z.2.val) • z.1.val, _⟩)⁻¹ •
      (z.2.val • s.centroid ℝ id + (1 - z.2.val) • z.1.val -
        faceHeight K s hs ⟨z.2.val • s.centroid ℝ id + (1 - z.2.val) • z.1.val, _⟩ •
          s.centroid ℝ id) = z.1.val
    rw [faceHeight_cone K s hs, add_sub_cancel_left, smul_smul,
      inv_mul_cancel₀ (sub_pos.mpr z.2.prop.2).ne', one_smul]
  · apply Subtype.ext
    exact faceHeight_cone K s hs z.1 z.2

def puncturedFaceStarHomeomorphism [Finite K.faces] (hs : s ∈ K.faces) :
    puncturedFaceOpenStar K s ≃ₜ (geometricFaceShell K s).space × Ioo (0 : ℝ) 1 where
  toFun := faceStarCoordinates K s hs
  invFun := faceStarCone K s hs
  left_inv := faceStarCone_coordinates K s hs
  right_inv := faceStarCoordinates_cone K s hs
  continuous_toFun := (faceStarCoordinates K s hs).continuous
  continuous_invFun := (faceStarCone K s hs).continuous


@[simp]
theorem puncturedFaceStarHomeomorphism_apply [Finite K.faces] (hs : s ∈ K.faces)
    (x : puncturedFaceOpenStar K s) :
    puncturedFaceStarHomeomorphism K s hs x = faceStarCoordinates K s hs x := rfl


@[simp]
theorem puncturedFaceStarHomeomorphism_symm_apply [Finite K.faces] (hs : s ∈ K.faces)
    (z : (geometricFaceShell K s).space × Ioo (0 : ℝ) 1) :
    (puncturedFaceStarHomeomorphism K s hs).symm z = faceStarCone K s hs z := rfl


theorem geometricFaceShell_disjoint_faceOpenStar :
    Disjoint (geometricFaceShell K s).space (faceOpenStar K s) := by
  rw [Set.disjoint_left]
  intro x hx hstar
  exact hstar.2 (geometricSpace_mono (geometricFaceShell_le_costar K s) hx)

omit [LinearOrder E] in
theorem isOpen_faceOpenStar [Finite K.faces] :
    IsOpen (Subtype.val ⁻¹' faceOpenStar K s : Set K.space) := by
  change IsOpen (Subtype.val ⁻¹' (K.space \ (geometricFaceCostar K s).space))
  have he : (Subtype.val ⁻¹' (K.space \ (geometricFaceCostar K s).space) : Set K.space) =
      (Subtype.val ⁻¹' (geometricFaceCostar K s).space)ᶜ := by
    ext x
    exact and_iff_right x.prop
  rw [he]
  exact ((isCompact_geometricSpace (geometricFaceCostar K s)).isClosed.preimage
    continuous_subtype_val).isOpen_compl

omit [LinearOrder E] in
theorem isOpen_puncturedFaceOpenStar [Finite K.faces] :
    IsOpen (Subtype.val ⁻¹' puncturedFaceOpenStar K s : Set K.space) :=
  (isOpen_faceOpenStar K s).inter
    ((isClosed_singleton.preimage continuous_subtype_val).isOpen_compl)

theorem isEmpty_puncturedFaceOpenStar_iff [Finite K.faces] (hs : s ∈ K.faces) :
    IsEmpty (puncturedFaceOpenStar K s) ↔ IsEmpty (geometricFaceShell K s).space := by
  constructor
  · intro h
    exact ⟨fun y ↦ h.false (faceStarCone K s hs (y, ⟨1 / 2, by constructor <;> norm_num⟩))⟩
  · intro h
    exact ⟨fun x ↦ h.false (faceStarCoordinates K s hs x).1⟩

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover4

section ImportedGoodCover5

set_option autoImplicit false
noncomputable section
open Set

namespace DifferentialGeometry.Topology.SimplicialComplex

universe u
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]
  (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces] (s : Finset E) (hs : s ∈ K.faces)

include hs


theorem starConvex_faceOpenStar : StarConvex ℝ (s.centroid ℝ id) (faceOpenStar K s) := by
  intro x hx a b ha hb hab
  obtain ⟨t, ht, hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
  have hst := subset_of_mem_faceOpenStar K s hx ht hxt
  have hbt : s.centroid ℝ id ∈ convexHull ℝ (t : Set E) :=
    convexHull_mono (show (s : Set E) ⊆ t from hst)
      (s.centroid_mem_convexHull (K.nonempty_of_mem_faces hs))
  let xx : K.space := ⟨x, hx.1⟩
  have hc : a • s.centroid ℝ id + b • x ∈ K.space :=
    Geometry.SimplicialComplex.convexHull_subset_space ht
      ((convex_convexHull ℝ (t : Set E)) hbt hxt ha hb hab)
  apply (mem_faceOpenStar_iff K s ⟨_, hc⟩).mpr
  intro p hp
  have hxpos := (mem_faceOpenStar_iff K s xx).mp hx p hp
  have hbpos : 0 < (s.card : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr
    (Finset.card_pos.mpr (K.nonempty_of_mem_faces hs)))
  have hv := vertexFunction_combo K (fun q ↦ if q = p then 1 else 0)
    ht (geometricFaceBarycenter K s hs) xx hbt hxt ha hb hab
  change vertexHeight K p ⟨a • s.centroid ℝ id + b • x, _⟩ =
    a * vertexHeight K p (geometricFaceBarycenter K s hs) + b * vertexHeight K p xx at hv
  rw [vertexHeight_geometricFaceBarycenter, if_pos hp] at hv
  rw [hv]
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by simpa only [hb0, add_zero] using hab
    simpa only [hb0, ha1, one_mul, zero_mul, add_zero] using hbpos
  · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hbpos.le)
      (mul_pos (lt_of_le_of_ne hb (Ne.symm hb0)) hxpos)


def faceOpenStarContraction :
    ContinuousMap.Homotopy (ContinuousMap.id (faceOpenStar K s))
      (ContinuousMap.const (faceOpenStar K s)
        ⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩) where
  toFun z := ⟨z.1.val • s.centroid ℝ id + (1 - z.1.val) • z.2.val,
    starConvex_faceOpenStar K s hs z.2.prop z.1.prop.1
      (sub_nonneg.mpr z.1.prop.2) (add_sub_cancel _ _)⟩
  continuous_toFun :=
    (((continuous_subtype_val.comp continuous_fst).smul continuous_const).add
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp continuous_snd))).subtype_mk _
  map_zero_left x := by
    apply Subtype.ext
    simp
  map_one_left x := by
    apply Subtype.ext
    simp


@[simp]
theorem faceOpenStarContraction_apply (a : unitInterval) (x : faceOpenStar K s) :
    (faceOpenStarContraction K s hs (a, x)).val =
      a.val • s.centroid ℝ id + (1 - a.val) • x.val := rfl


theorem contractibleSpace_faceOpenStar : ContractibleSpace (faceOpenStar K s) :=
  (starConvex_faceOpenStar K s hs).contractibleSpace
    ⟨s.centroid ℝ id, geometricFaceBarycenter_mem_faceOpenStar K s hs⟩


theorem finiteHomologyType_faceOpenStar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.finiteHomologyType k (TopCat.of (faceOpenStar K s)) := by
  let := contractibleSpace_faceOpenStar K s hs
  exact DifferentialGeometry.Homology.finiteHomologyType_of_contractible k


theorem eulerChar_faceOpenStar (k : Type u) [Field k] :
    DifferentialGeometry.Homology.eulerChar k (TopCat.of (faceOpenStar K s)) = 1 := by
  let := contractibleSpace_faceOpenStar K s hs
  exact DifferentialGeometry.Homology.eulerChar_of_contractible k

end DifferentialGeometry.Topology.SimplicialComplex
end
end ImportedGoodCover5

section TransferUnit5

/-! A finite subcomplex complement has a finite good cover by full face stars.
This proves actual nonabelian pi1 finite generation, not merely finite homology. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.PolyhedralShellFG
open DifferentialGeometry.Topology.SimplicialComplex
open DifferentialGeometry.Topology.PiecewiseLinear
open OpenCoverFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [LinearOrder E]

private theorem star_union (K : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (s t : Finset E) : faceOpenStar K (s ∪ t) = faceOpenStar K s ∩ faceOpenStar K t := by
  ext x
  constructor
  · intro hx
    have h := (mem_faceOpenStar_iff K (s∪t) ⟨x,hx.1⟩).mp hx
    exact ⟨(mem_faceOpenStar_iff K s ⟨x,hx.1⟩).mpr (fun p hp => h p (Finset.mem_union_left _ hp)),
      (mem_faceOpenStar_iff K t ⟨x,hx.1⟩).mpr (fun p hp => h p (Finset.mem_union_right _ hp))⟩
  · intro hx
    apply (mem_faceOpenStar_iff K (s∪t) ⟨x,hx.1.1⟩).mpr
    intro p hp
    rcases Finset.mem_union.mp hp with hp | hp
    · exact (mem_faceOpenStar_iff K s ⟨x,hx.1.1⟩).mp hx.1 p hp
    · exact (mem_faceOpenStar_iff K t ⟨x,hx.2.1⟩).mp hx.2 p hp

private theorem star_avoids_subcomplex (K D : Geometry.SimplicialComplex ℝ E)
    (hDK : D.faces ⊆ K.faces) (s : Finset E) (hs : s ∈ K.faces) (hns : s ∉ D.faces) :
    faceOpenStar K s ⊆ K.space \ D.space := by
  intro x hx
  refine ⟨hx.1,?_⟩
  intro hxD
  obtain ⟨t,ht,hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hxD
  have hst := subset_of_mem_faceOpenStar K s hx (hDK ht) hxt
  exact hns (D.down_closed ht hst (K.nonempty_of_mem_faces hs))

private theorem own_face_star (K : Geometry.SimplicialComplex ℝ E) (x : E) (hx : x ∈ K.space) :
    x ∈ faceOpenStar K (carrierFace K x) := by
  refine ⟨hx,?_⟩
  intro hcostar
  obtain ⟨t,ht,hxt⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hcostar
  exact ht.2 (carrierFace_subset hx ht.1 hxt)

/-- No PL manifold premise is needed: any finite geometric complex minus any
finite subcomplex has finitely generated based fundamental groups. -/
theorem finite_subcomplex_complement_pi1_fg
    (K D : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hDK : D.faces ⊆ K.faces) (base : ↥(K.space \ D.space)) :
    Group.FG (FundamentalGroup ↥(K.space \ D.space) base) := by
  classical
  let X := ↥(K.space \ D.space)
  let J := {s : Finset E // s ∈ K.faces ∧ s ∉ D.faces}
  letI : Finite J := (Set.toFinite K.faces |>.subset (fun _ hs => hs.1)).to_subtype
  let piece : J → Set X := fun s => Subtype.val ⁻¹' faceOpenStar K s.val
  let inc : C(X,K.space) := ⟨fun x => ⟨x.val,x.property.1⟩,continuous_subtype_val.subtype_mk _⟩
  have hopen (s : J) : IsOpen (piece s) :=
    (isOpen_faceOpenStar K s.val).preimage inc.continuous
  let e (s : J) : ↥(piece s) ≃ₜ ↥(faceOpenStar K s.val) := {
    toFun := fun x => ⟨x.val.val,x.property⟩
    invFun := fun x => ⟨⟨x.val,star_avoids_subcomplex K D hDK s.val s.property.1 s.property.2 x.property⟩,x.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  letI (s : J) : SimplyConnectedSpace ↥(piece s) := by
    letI := contractibleSpace_faceOpenStar K s.val s.property.1
    exact (e s).toHomotopyEquiv.simplyConnectedSpace
  letI (s : J) : PathConnectedSpace ↥(piece s) := inferInstance
  letI (s : J) (x : ↥(piece s)) : Group.FG (FundamentalGroup ↥(piece s) x) := by
    letI : Subsingleton (FundamentalGroup ↥(piece s) x) := inferInstance
    infer_instance
  letI (s t : J) : Finite (ZerothHomotopy ↥(piece s ∩ piece t)) := by
    by_cases hn : (piece s ∩ piece t).Nonempty
    · obtain ⟨x,hxs,hxt⟩ := hn
      have hx : x.val ∈ faceOpenStar K (s.val∪t.val) :=
        (star_union K s.val t.val).symm ▸ ⟨hxs,hxt⟩
      obtain ⟨v,hv,hxv⟩ := Geometry.SimplicialComplex.mem_space_iff.mp hx.1
      have hst := subset_of_mem_faceOpenStar K (s.val∪t.val) hx hv hxv
      have hface : s.val∪t.val ∈ K.faces := K.down_closed hv hst
        ((K.nonempty_of_mem_faces s.property.1).mono Finset.subset_union_left)
      have hnot : s.val∪t.val ∉ D.faces := by
        intro hd
        exact s.property.2 (D.down_closed hd Finset.subset_union_left
          (K.nonempty_of_mem_faces s.property.1))
      let u : J := ⟨s.val∪t.val,hface,hnot⟩
      have heq : piece s ∩ piece t = piece u := by
        ext z
        exact Set.ext_iff.mp (star_union K s.val t.val).symm z.val
      rw [heq]
      infer_instance
    · have he : piece s ∩ piece t = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
      rw [he]
      letI : IsEmpty ↥(∅ : Set X) := inferInstance
      exact Finite.of_surjective ZerothHomotopy.mk ZerothHomotopy.mk_surjective
  have hcover : (⋃ s : J, piece s) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    let s := carrierFace K x.val
    have hs : s ∈ K.faces := carrierFace_mem x.property.1
    have hns : s ∉ D.faces := by
      intro hd
      exact x.property.2 (Geometry.SimplicialComplex.convexHull_subset_space hd
        (mem_convexHull_carrierFace x.property.1))
    exact Set.mem_iUnion.mpr ⟨⟨s,hs,hns⟩,own_face_star K x.val x.property.1⟩
  exact finite_connected_open_cover_univ_fg piece hopen hcover base
private theorem finite_union_components
    {X : Type*} [TopologicalSpace X] {ι : Type*} [Finite ι]
    (C : ι → Set X) (U : Set X)
    (hfinite : ∀ i, Finite (ZerothHomotopy ↥(C i)))
    (hcover : U = ⋃ i, C i) : Finite (ZerothHomotopy ↥U) := by
  classical
  have hsub (i : ι) : C i ⊆ U :=
    fun _ hx => hcover.symm.subset (mem_iUnion.mpr ⟨i, hx⟩)
  let inc (i : ι) : ↥(C i) → ↥U := fun x => ⟨x.val, hsub i x.property⟩
  have hinc (i : ι) : Continuous (inc i) := continuous_subtype_val.subtype_mk _
  let f (i : ι) : ZerothHomotopy ↥(C i) → ZerothHomotopy ↥U :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc i x))
      (fun {x y} p => Quotient.sound ⟨p.map (hinc i)⟩)
  let g : (Σ i, ZerothHomotopy ↥(C i)) → ZerothHomotopy ↥U :=
    fun z => f z.1 z.2
  have hg : Function.Surjective g := by
    intro c
    obtain ⟨x, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.subset x.property)
    exact ⟨⟨i, ZerothHomotopy.mk ⟨x.val, hi⟩⟩, rfl⟩
  letI : ∀ i, Finite (ZerothHomotopy ↥(C i)) := hfinite
  exact Finite.of_surjective g hg


theorem finite_subcomplex_complement_components
    (K D : Geometry.SimplicialComplex ℝ E) [Finite K.faces]
    (hDK : D.faces ⊆ K.faces) : Finite (ZerothHomotopy ↥(K.space \ D.space)) := by
  classical
  let J := {s : Finset E // s ∈ K.faces ∧ s ∉ D.faces}
  letI : Finite J := (Set.toFinite K.faces |>.subset (fun _ hs => hs.1)).to_subtype
  let piece : J → Set E := fun s => faceOpenStar K s.val
  have hf (s : J) : Finite (ZerothHomotopy ↥(piece s)) := by
    letI := contractibleSpace_faceOpenStar K s.val s.property.1
    infer_instance
  have hc : K.space \ D.space = ⋃ s : J, piece s := by
    ext x
    constructor
    · intro hx
      let s := carrierFace K x
      have hs : s ∈ K.faces := carrierFace_mem hx.1
      have hn : s ∉ D.faces := fun hd => hx.2
        (Geometry.SimplicialComplex.convexHull_subset_space hd (mem_convexHull_carrierFace hx.1))
      exact Set.mem_iUnion.mpr ⟨⟨s,hs,hn⟩,own_face_star K x hx.1⟩
    · intro hx
      obtain ⟨s,hs⟩ := Set.mem_iUnion.mp hx
      exact star_avoids_subcomplex K D hDK s.val s.property.1 s.property.2 hs
  exact finite_union_components piece _ hf hc

end RauzyN4.PolyhedralShellFG
end
end TransferUnit5


section TransferUnit6

noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.PolyhedralDomains
open DifferentialGeometry.Topology.PiecewiseLinear PolyhedralShellFG DisconnectedCoverFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Actual polyhedral differences, no caller finite-CW model or pi1 premise. -/
theorem polyhedron_sdiff_pi1_fg (P Q : Set E) (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) (x : ↥(P \ Q)) :
    Group.FG (FundamentalGroup ↥(P \ Q) x) := by
  classical
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  obtain ⟨K,hKfin,hK⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  obtain ⟨R,hR,hRfin,hQspace⟩ := exists_isSubdivision_restrict_space K hQ (hQP.trans hK.symm.subset)
  letI : Finite R.faces := hRfin.to_subtype
  have hall := finite_subcomplex_complement_pi1_fg R (restrict R Q) (restrict_faces_subset R Q)
  rw [hR.space_eq,hK,hQspace] at hall
  exact hall x

theorem polyhedron_sdiff_components_finite (P Q : Set E) (hP : IsPolyhedron P)
    (hQ : IsPolyhedron Q) (hQP : Q ⊆ P) : Finite (ZerothHomotopy ↥(P \ Q)) := by
  classical
  letI : LinearOrder E := linearOrderOfSTO WellOrderingRel
  obtain ⟨K,hKfin,hK⟩ := hP.exists_simplicialComplex
  letI : Finite K.faces := hKfin.to_subtype
  obtain ⟨R,hR,hRfin,hQspace⟩ := exists_isSubdivision_restrict_space K hQ (hQP.trans hK.symm.subset)
  letI : Finite R.faces := hRfin.to_subtype
  have hf := finite_subcomplex_complement_components R (restrict R Q) (restrict_faces_subset R Q)
  rw [hR.space_eq,hK,hQspace] at hf
  exact hf

/-- The open shell is a finite-polyhedron difference after deleting the ordinary
outer frontier as well as the inner polyhedron. No collar theorem is assumed. -/
theorem ordinary_open_shell_finite
    {n : ℕ} (hdim : Module.finrank ℝ E = n+1)
    (N : Geometry.SimplicialComplex ℝ E) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary (n+1) N)
    (K : Set E) (hK : IsPolyhedron K) (hKN : K ⊆ N.space) :
    Finite (ZerothHomotopy ↥(interior N.space \ K)) ∧
      ∀ x : ↥(interior N.space \ K), Group.FG (FundamentalGroup ↥(interior N.space \ K) x) := by
  classical
  have hfr : IsPolyhedron (frontier N.space) := by
    rw [frontier_space_eq_boundaryComplex_space_of_finrank hdim N hN]
    letI : Finite (boundaryComplex (n+1) N).faces := (boundaryComplex_faces_finite (n+1) N).to_subtype
    exact isPolyhedron_space _
  let Q : Set E := K ∪ frontier N.space
  have hQ : IsPolyhedron Q := hK.union hfr
  have hQN : Q ⊆ N.space := Set.union_subset hKN (isPolyhedron_space N).isClosed.frontier_subset
  have he : interior N.space \ K = N.space \ Q := by
    rw [← self_sdiff_frontier]
    ext x
    simp only [Q,Set.mem_sdiff,Set.mem_union]
    tauto
  have hf := polyhedron_sdiff_components_finite N.space Q (isPolyhedron_space N) hQ hQN
  have hg := polyhedron_sdiff_pi1_fg N.space Q (isPolyhedron_space N) hQ hQN
  rw [← he] at hf hg
  exact ⟨hf,hg⟩

private theorem finite_zeroth_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy X)] : Finite (ZerothHomotopy Y) := by
  let f : ZerothHomotopy X → ZerothHomotopy Y := ZerothHomotopy.lift
    (fun x => ZerothHomotopy.mk (e x)) (fun {x y} p => Quotient.sound ⟨p.map e.continuous⟩)
  apply Finite.of_surjective f
  intro z
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective z
  exact ⟨ZerothHomotopy.mk (e.symm y),by change ZerothHomotopy.mk (e (e.symm y)) = _; rw [e.apply_symm_apply]⟩

/-- Ordinary shell results in the unchanged stablePlane topology. -/
theorem actual_PL_open_shell_finite
    (N : Geometry.SimplicialComplex ℝ R3Coordinates) [Finite N.faces]
    (hN : IsCombinatorialManifoldWithBoundary 3 N)
    (K : Set stablePlane) (hK : IsPolyhedron (stableChart '' K))
    (hKN : K ⊆ OrdinaryPLCore.plCarrier N) :
    Finite (ZerothHomotopy ↥(interior (OrdinaryPLCore.plCarrier N) \ K)) ∧
      ∀ x : ↥(interior (OrdinaryPLCore.plCarrier N) \ K),
        Group.FG (FundamentalGroup ↥(interior (OrdinaryPLCore.plCarrier N) \ K) x) := by
  have hKsub : stableChart '' K ⊆ N.space := by
    rintro y ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := hKN hx
    have hh := congrArg stableChart he
    rw [stableChart.apply_symm_apply] at hh
    rwa [← hh]
  have hdim : Module.finrank ℝ R3Coordinates = 2+1 := by simp [R3Coordinates]
  obtain ⟨hf,hg⟩ := ordinary_open_shell_finite hdim N hN (stableChart '' K) hK hKsub
  have he : stableChart '' (interior (OrdinaryPLCore.plCarrier N) \ K) =
      interior N.space \ (stableChart '' K) := by
    rw [Set.image_sdiff stableChart.injective,stableChart.image_interior]
    have hNimage : stableChart '' OrdinaryPLCore.plCarrier N = N.space := by
      ext y
      constructor
      · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
        simpa only [stableChart.apply_symm_apply] using hz
      · intro hy
        exact ⟨stableChart.symm y,⟨y,hy,rfl⟩,stableChart.apply_symm_apply y⟩
    rw [hNimage]
  let e := (stableChart.image _).trans (Homeomorph.setCongr he)
  letI := hf
  refine ⟨finite_zeroth_homeomorph e.symm,?_⟩
  intro x
  letI := hg (e x)
  let rr : C(↥(interior N.space \ (stableChart '' K)),
      ↥(interior (OrdinaryPLCore.plCarrier N) \ K)) := ⟨e.symm,e.symm.continuous⟩
  let ii : C(↥(interior (OrdinaryPLCore.plCarrier N) \ K),
      ↥(interior N.space \ (stableChart '' K))) := ⟨e,e.continuous⟩
  exact fg_of_retraction rr ii (fun y => e.symm_apply_apply y) x

end RauzyN4.PolyhedralDomains
end
end TransferUnit6


section TransferUnit7

/-! A second ordinary closed buffer replaces the collar component count.
A path component confined to a closed subset of an open set is clopen in
the ambient space, hence cannot contain a point with an escaping path. -/
noncomputable section
open Set Topology
open scoped Classical unitInterval
namespace RauzyN4.EscapingComponents
open OpenCoverFG DisconnectedCoverFG R148ActualFinitePairPathComponents
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- Escape from an open set crosses its shell BEFORE leaving. The conclusion
uses the actual path component, with no selected first-exit parameter. -/
theorem escape_meets_shell {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (O Q : Set X) (hO : IsOpen O) (hQ : IsClosed Q) (hQO : Q ⊆ O)
    (a b : X) (ha : a ∈ O) (hb : b ∉ O) (hab : Joined a b) :
    ∃ z ∈ O \ Q, JoinedIn O a z := by
  classical
  by_contra hn
  have hHQ : pathComponentIn O a ⊆ Q := by
    intro x hx
    by_contra hxQ
    exact hn ⟨x,⟨pathComponentIn_subset hx,hxQ⟩,hx⟩
  letI : LocallyPathConnectedSpace ↥O := hO.locallyPathConnectedSpace
  let aa : ↥O := ⟨a,ha⟩
  obtain ⟨F,hF,hpre⟩ := Topology.IsInducing.subtypeVal.isClosed_iff.mp
    (IsClosed.pathComponent aa)
  have he : pathComponentIn O a = Q ∩ F := by
    ext x
    constructor
    · intro hx
      refine ⟨hHQ hx,?_⟩
      let xx : ↥O := ⟨x,pathComponentIn_subset hx⟩
      have hj : xx ∈ pathComponent aa := (joinedIn_iff_joined ha xx.property).mp hx
      have hm : xx ∈ Subtype.val ⁻¹' F := hpre.symm ▸ hj
      exact hm
    · intro hx
      let xx : ↥O := ⟨x,hQO hx.1⟩
      have hj : xx ∈ pathComponent aa := hpre ▸ (show xx ∈ Subtype.val ⁻¹' F from hx.2)
      exact (joinedIn_iff_joined ha xx.property).mpr hj
  have hc : IsClopen (pathComponentIn O a) :=
    ⟨he.symm ▸ hQ.inter hF,hO.pathComponentIn a⟩
  have hbH : b ∈ pathComponentIn O a :=
    hc.connectedComponent_subset (mem_pathComponentIn_self ha)
      (pathComponent_subset_component a hab)
  exact hb (pathComponentIn_subset hbH)

def escaping {X : Type*} [TopologicalSpace X] (M O : Set X) : Set X :=
  {x | ∃ y, y ∈ M ∧ y ∉ O ∧ JoinedIn M x y}

theorem escaping_subset {X : Type*} [TopologicalSpace X] (M O : Set X) : escaping M O ⊆ M := by
  rintro x ⟨y,hy,hyo,hxy⟩
  exact hxy.source_mem

theorem escaping_saturated {X : Type*} [TopologicalSpace X] (M O : Set X)
    (x : X) (hx : x ∈ escaping M O) : pathComponentIn M x ⊆ escaping M O := by
  obtain ⟨y,hy,hyo,hxy⟩ := hx
  intro z hxz
  exact ⟨y,hy,hyo,hxz.symm.trans hxy⟩

theorem escaping_isOpen {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (M O : Set X) (hM : IsOpen M) : IsOpen (escaping M O) := by
  have he : escaping M O = ⋃ y ∈ M \ O, pathComponentIn M y := by
    ext x
    constructor
    · rintro ⟨y,hy,hyo,hxy⟩
      exact Set.mem_iUnion₂.mpr ⟨y,⟨hy,hyo⟩,hxy.symm⟩
    · intro hx
      obtain ⟨y,hy,hyx⟩ := Set.mem_iUnion₂.mp hx
      exact ⟨y,hy.1,hy.2,hyx.symm⟩
  rw [he]
  exact isOpen_iUnion (fun y => isOpen_iUnion (fun _ => hM.pathComponentIn y))

/-- Only the finitely many components of the ORDINARY shell must be counted.
An arbitrary actual remainder can have complicated internal geometry. -/
theorem escaping_overlap_components_finite {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (M O Q : Set X) (hM : IsOpen M) (hO : IsOpen O)
    (hQ : IsClosed Q) (hQO : Q ⊆ O) (hVM : O \ Q ⊆ M)
    [Finite (ZerothHomotopy ↥(O \ Q))] :
    Finite (ZerothHomotopy ↥(escaping M O ∩ O)) := by
  let E := escaping M O
  let V := O \ Q
  let D := E ∩ V
  let T := E ∩ O
  have hDV : D ⊆ V := Set.inter_subset_right
  have hsat : ∀ x ∈ D, pathComponentIn V x ⊆ D := by
    intro x hx y hxy
    exact ⟨escaping_saturated M O x hx.1 (hxy.mono hVM),pathComponentIn_subset hxy⟩
  letI : Finite (ZerothHomotopy ↥D) := finite_components_of_saturated_subset D V hDV hsat
  have hDT : D ⊆ T := fun x hx => ⟨hx.1,hx.2.1⟩
  let inc : C(↥D,↥T) := ⟨fun x => ⟨x.val,hDT x.property⟩,continuous_subtype_val.subtype_mk _⟩
  let f : ZerothHomotopy ↥D → ZerothHomotopy ↥T := ZerothHomotopy.lift
    (fun x => ZerothHomotopy.mk (inc x)) (fun {x y} p => Quotient.sound ⟨p.map inc.continuous⟩)
  apply Finite.of_surjective f
  intro k
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
  obtain ⟨y,hy,hyo,hxy⟩ := x.property.1
  letI : LocallyPathConnectedSpace ↥M := hM.locallyPathConnectedSpace
  let a : ↥M := ⟨x.val,hxy.source_mem⟩
  let b : ↥M := ⟨y,hy⟩
  let OM : Set ↥M := Subtype.val ⁻¹' O
  let QM : Set ↥M := Subtype.val ⁻¹' Q
  obtain ⟨z,hz,haz⟩ := escape_meets_shell OM QM
    (hO.preimage continuous_subtype_val) (hQ.preimage continuous_subtype_val)
    (Set.preimage_mono hQO) a b x.property.2 hyo
    ((joinedIn_iff_joined a.property b.property).mp hxy)
  have hzE : z.val ∈ E := escaping_saturated M O x.val x.property.1
    ((joinedIn_iff_joined a.property z.property).mpr haz.joined)
  let zD : ↥D := ⟨z.val,hzE,hz.1,hz.2⟩
  let p := haz.somePath
  have hpE (t : I) : (p t).val ∈ E := by
    apply escaping_saturated M O x.val x.property.1
    apply (joinedIn_iff_joined a.property (p t).property).mpr
    exact ⟨(p.subpath 0 t).cast p.source.symm rfl⟩
  let pT : Path x (inc zD) := {
    toFun := fun t => ⟨(p t).val,hpE t,haz.somePath_mem t⟩
    continuous_toFun := (continuous_subtype_val.comp p.continuous).subtype_mk _
    source' := Subtype.ext (congrArg (fun w : ↥M => w.val) p.source)
    target' := Subtype.ext (congrArg (fun w : ↥M => w.val) p.target) }
  exact ⟨ZerothHomotopy.mk zD,Quotient.sound ⟨pT.symm⟩⟩

end RauzyN4.EscapingComponents
end
end TransferUnit7


section TransferUnit8

noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.TwoOpenPiecesFG
open OpenCoverFG DisconnectedCoverFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private def retainedHomeomorph {X : Type*} [TopologicalSpace X]
    (S W : Set X) (hSW : S ⊆ W) : ↥(Subtype.val ⁻¹' S : Set ↥W) ≃ₜ ↥S where
  toFun x := ⟨x.val.val,x.property⟩
  invFun x := ⟨⟨x.val,hSW x.property⟩,x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem finite_pi0_transfer {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) [Finite (ZerothHomotopy Y)] : Finite (ZerothHomotopy X) := by
  let f : ZerothHomotopy Y → ZerothHomotopy X := ZerothHomotopy.lift
    (fun y => ZerothHomotopy.mk (e.symm y)) (fun {y z} p => Quotient.sound ⟨p.map e.symm.continuous⟩)
  apply Finite.of_surjective f
  intro k
  obtain ⟨x,rfl⟩ := ZerothHomotopy.mk_surjective k
  exact ⟨ZerothHomotopy.mk (e x),by change ZerothHomotopy.mk (e.symm (e x)) = _; rw [e.symm_apply_apply]⟩

/-- The actual van Kampen finite-generation consequence for possibly disconnected
open sets and intersections. All topological components are counted literally. -/
theorem two_open_sets_fg {X : Type*} [TopologicalSpace X] [LocallyPathConnectedSpace X]
    (U V : Set X) (hU : IsOpen U) (hV : IsOpen V)
    [Finite (ZerothHomotopy ↥U)] [Finite (ZerothHomotopy ↥V)]
    [Finite (ZerothHomotopy ↥(U ∩ V))]
    [hFU : ∀ x : ↥U, Group.FG (FundamentalGroup ↥U x)]
    [hFV : ∀ x : ↥V, Group.FG (FundamentalGroup ↥V x)]
    (base : ↥(U ∪ V)) : Group.FG (FundamentalGroup ↥(U ∪ V) base) := by
  let W := U ∪ V
  letI : LocallyPathConnectedSpace ↥W := (hU.union hV).locallyPathConnectedSpace
  let carrier : Bool → Set X := fun b => if b then U else V
  have hc (b : Bool) : carrier b ⊆ W := by
    cases b
    · exact Set.subset_union_right
    · exact Set.subset_union_left
  let piece : Bool → Set ↥W := fun b => Subtype.val ⁻¹' carrier b
  let e (b : Bool) := retainedHomeomorph (carrier b) W (hc b)
  have ho (b : Bool) : IsOpen (piece b) := by
    cases b
    · exact hV.preimage continuous_subtype_val
    · exact hU.preimage continuous_subtype_val
  letI (b : Bool) : Finite (ZerothHomotopy ↥(carrier b)) := by
    cases b
    · change Finite (ZerothHomotopy ↥V); infer_instance
    · change Finite (ZerothHomotopy ↥U); infer_instance
  letI (b : Bool) : Finite (ZerothHomotopy ↥(piece b)) := by
    cases b
    · exact finite_pi0_transfer (e false)
    · exact finite_pi0_transfer (e true)
  letI (b : Bool) (x : ↥(piece b)) : Group.FG (FundamentalGroup ↥(piece b) x) := by
    have hi : Group.FG (FundamentalGroup ↥(carrier b) (e b x)) := by
      cases b
      · exact hFV _
      · exact hFU _
    letI := hi
    let rr : C(↥(carrier b),↥(piece b)) := ⟨(e b).symm,(e b).symm.continuous⟩
    let ii : C(↥(piece b),↥(carrier b)) := ⟨e b,(e b).continuous⟩
    exact fg_of_retraction rr ii (fun y => (e b).symm_apply_apply y) x
  letI (a b : Bool) : Finite (ZerothHomotopy ↥(piece a ∩ piece b)) := by
    have hpair : Finite (ZerothHomotopy ↥(carrier a ∩ carrier b)) := by
      cases a <;> cases b
      · change Finite (ZerothHomotopy ↥(V ∩ V))
        rw [Set.inter_self]; infer_instance
      · change Finite (ZerothHomotopy ↥(V ∩ U))
        rw [Set.inter_comm]; infer_instance
      · change Finite (ZerothHomotopy ↥(U ∩ V))
        infer_instance
      · change Finite (ZerothHomotopy ↥(U ∩ U))
        rw [Set.inter_self]; infer_instance
    letI := hpair
    have he : piece a ∩ piece b = (Subtype.val ⁻¹' (carrier a ∩ carrier b) : Set ↥W) := rfl
    rw [he]
    exact finite_pi0_transfer (retainedHomeomorph _ W (Set.inter_subset_left.trans (hc a)))
  have hcover : (⋃ b : Bool, piece b) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    rcases x.property with hx | hx
    · exact Set.mem_iUnion.mpr ⟨true,hx⟩
    · exact Set.mem_iUnion.mpr ⟨false,hx⟩
  exact finite_open_cover_fg piece ho hcover base

end RauzyN4.TwoOpenPiecesFG
end
end TransferUnit8


section TransferUnit9

/-! Compact-core transfer using a SECOND closed buffer, not a collar model.
The shell finiteness hypotheses below are paid by finite polyhedral good covers
in the actual Rauzy consumer. No PL core is identified with a stopping core. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.CompactCoreTransfer
open OpenCoverFG DisconnectedCoverFG EscapingComponents TwoOpenPiecesFG
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

/-- General transfer theorem. The final space is Ω minus the PRESCRIBED K,
not Ω minus the convenient cofinal core C. -/
theorem double_buffer_core_transfer {X : Type*} [TopologicalSpace X]
    [LocallyPathConnectedSpace X] (Ω K C Q L : Set X)
    (hΩ : IsOpen Ω) (hK : IsClosed K) (hC : IsClosed C) (hQ : IsClosed Q)
    (hKC : K ⊆ C) (hCQ : C ⊆ Q) (hQL : Q ⊆ interior L) (hLΩ : L ⊆ Ω)
    [Finite (ZerothHomotopy ↥(Ω \ C))]
    [Finite (ZerothHomotopy ↥(interior L \ K))]
    [Finite (ZerothHomotopy ↥(interior L \ Q))]
    [hMFG : ∀ x : ↥(Ω \ C), Group.FG (FundamentalGroup ↥(Ω \ C) x)]
    [hUFG : ∀ x : ↥(interior L \ K), Group.FG (FundamentalGroup ↥(interior L \ K) x)]
    (base : ↥(Ω \ K)) : Group.FG (FundamentalGroup ↥(Ω \ K) base) := by
  let M := Ω \ C
  let O := interior L
  let U := O \ K
  let E := escaping M O
  have hM : IsOpen M := hΩ.sdiff hC
  have hE : IsOpen E := escaping_isOpen M O hM
  have hU : IsOpen U := isOpen_interior.sdiff hK
  have hVM : O \ Q ⊆ M := by
    intro x hx
    exact ⟨hLΩ (interior_subset hx.1),fun hxC => hx.2 (hCQ hxC)⟩
  letI : Finite (ZerothHomotopy ↥E) := finite_components_of_saturated_subset E M
    (escaping_subset M O) (escaping_saturated M O)
  letI (x : ↥E) : Group.FG (FundamentalGroup ↥E x) :=
    saturated_subset_group_fg E M hM (escaping_subset M O) (escaping_saturated M O) x
  have hUE : U ∩ E = E ∩ O := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.2,hx.1.1⟩
    · intro hx
      refine ⟨⟨hx.2,?_⟩,hx.1⟩
      exact fun hxK => (escaping_subset M O hx.1).2 (hKC hxK)
  letI : Finite (ZerothHomotopy ↥(U ∩ E)) := by
    rw [hUE]
    exact escaping_overlap_components_finite M O Q hM isOpen_interior hQ hQL hVM
  have hcover : U ∪ E = Ω \ K := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hLΩ (interior_subset hx.1),hx.2⟩
      · have h := escaping_subset M O hx
        exact ⟨h.1,fun hxK => h.2 (hKC hxK)⟩
    · intro hx
      by_cases hxO : x ∈ O
      · exact Or.inl ⟨hxO,hx.2⟩
      · have hxM : x ∈ M := ⟨hx.1,fun hxC => hxO (hQL (hCQ hxC))⟩
        exact Or.inr ⟨x,hxM,hxO,JoinedIn.refl hxM⟩
  have hall := two_open_sets_fg U E hU hE
  rw [hcover] at hall
  exact hall base

end RauzyN4.CompactCoreTransfer
end
end TransferUnit9


section TransferUnit10

/-! The original-object ordinary compact-polyhedron complement test.
There is no Tucker premise and no local-M1 premise in this theorem. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.ActualPLCoreTransfer
open DifferentialGeometry.Topology.PiecewiseLinear
open GlobalPairEmbedding GlobalSafeRemainder GlobalComponentSaturation
open OrdinaryPLCore PolyhedralDomains CompactCoreTransfer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem polyhedral_compact (K : Set stablePlane)
    (hK : IsPolyhedron (stableChart '' K)) : IsCompact K := by
  have h := stableChart.isClosedEmbedding.isCompact_preimage hK.isCompact
  have he : stableChart ⁻¹' (stableChart '' K) = K :=
    Set.preimage_image_eq K stableChart.injective
  rwa [he] at h

theorem plCarrier_polyhedral (N : Geometry.SimplicialComplex ℝ R3Coordinates)
    [Finite N.faces] : IsPolyhedron (stableChart '' plCarrier N) := by
  have he : stableChart '' plCarrier N = N.space := by
    ext y
    constructor
    · rintro ⟨x,⟨z,hz,rfl⟩,rfl⟩
      simpa only [stableChart.apply_symm_apply] using hz
    · intro hy
      exact ⟨stableChart.symm y,⟨y,hy,rfl⟩,stableChart.apply_symm_apply y⟩
  rw [he]
  exact isPolyhedron_space N

/-- Every prescribed ordinary compact polyhedron contained in EVERY actual
open component of EVERY mixed-source complete stopping patch passes the
nonabelian finitely-generated-complement test. The choice of K is arbitrary. -/
theorem actual_component_ordinary_polyhedron_complement_fg
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (K : Set stablePlane)
    (hK : IsPolyhedron (stableChart '' K))
    (hKΩ : K ⊆ pathComponentIn (interior (carrier A)) x)
    (base : ↥(pathComponentIn (interior (carrier A)) x \ K)) :
    Group.FG (FundamentalGroup ↥(pathComponentIn (interior (carrier A)) x \ K) base) := by
  let Ω := pathComponentIn (interior (carrier A)) x
  have hΩ : IsOpen Ω := GlobalFiniteComponents.global_open_component_isOpen A x
  have hKc := polyhedral_compact K hK
  obtain ⟨r,hqr,hC,hKC,hCΩ,hFG⟩ :=
    actual_component_compact_core_with_fg_remainder q A hA x K hKc hKΩ
  let C0 := safeCore (componentCells A x) r
  obtain ⟨NQ,hNQfin,hNQ,hQc,hCQ,hQΩ⟩ := actual_compact_PL_neighborhood C0 Ω hC hΩ hCΩ
  letI : Finite NQ.faces := hNQfin.to_subtype
  let Q := plCarrier NQ
  obtain ⟨NL,hNLfin,hNL,hLc,hQL,hLΩ⟩ := actual_compact_PL_neighborhood Q Ω hQc hΩ hQΩ
  letI : Finite NL.faces := hNLfin.to_subtype
  let L := plCarrier NL
  have hCL : C0 ⊆ L := (hCQ.trans interior_subset).trans (hQL.trans interior_subset)
  have hKL : K ⊆ L := (hKC.trans interior_subset).trans hCL
  obtain ⟨hUf,hUg⟩ := actual_PL_open_shell_finite NL hNL K hK hKL
  obtain ⟨hVf,_⟩ := actual_PL_open_shell_finite NL hNL Q (plCarrier_polyhedral NQ)
    (hQL.trans interior_subset)
  have hA' := componentCells_stops q A hA x
  have he := actual_global_safe_remainder_eq q r hqr (componentCells A x) hA'
  rw [← component_eq_whole_patch A x] at he
  have hMf : Finite (ZerothHomotopy ↥(Ω \ C0)) := by
    rw [he]
    exact GlobalFiniteComponents.global_open_patch_components_finite _
  have hMg (b : ↥(Ω \ C0)) : Group.FG (FundamentalGroup ↥(Ω \ C0) b) := by
    obtain ⟨n,loops,hsurj⟩ := hFG b
    exact Group.fg_of_surjective hsurj
  letI := hMf
  letI := hUf
  letI := hVf
  letI := hMg
  letI := hUg
  letI : LocallyPathConnectedSpace stablePlane :=
    stableChart.symm.isQuotientMap.locallyPathConnectedSpace
  exact double_buffer_core_transfer Ω K C0 Q L hΩ hKc.isClosed hC.isClosed hQc.isClosed
    (hKC.trans interior_subset) (hCQ.trans interior_subset) hQL hLΩ base

end RauzyN4.ActualPLCoreTransfer
end
end TransferUnit10


section TransferUnit11

/-! Actual nonempty CONNECTED capture domains at every boundary point, on
both sides, with the all-ordinary-compact-polyhedron complement test paid. -/
noncomputable section
open Set Topology
open scoped Classical
namespace RauzyN4.ActualConnectedCapture
open DifferentialGeometry.Topology.PiecewiseLinear
open GlobalPairEmbedding GlobalSafeRemainder GlobalLocalCapture GlobalComponentSaturation
open ActualPLCoreTransfer
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

private theorem side_M0 (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y z : stablePlane,
      y ∈ side central inside → z ∈ side central inside →
      dist y p < δ → dist z p < δ →
      JoinedIn (side central inside ∩ Metric.ball p ε) y z := by
  have hpK := (planeTranslate_isClosed central).frontier_subset hp
  cases inside with
  | false =>
    exact R148TwoSidedM0.actual_lattice_exterior_M0 hc p hpK ε hε
  | true =>
    exact R148ExteriorM0Gluing.translated_interiorM0
      R148OriginalInteriorM0.original_interior_M0 hc p hpK ε hε

private theorem boundary_in_side_closure (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central)) :
    p ∈ closure (side central inside) := by
  cases inside with
  | true =>
    change p ∈ closure (interior (planeTranslate central))
    rw [translate_regular_closed hc]
    exact (planeTranslate_isClosed central).frontier_subset hp
  | false =>
    change p ∈ closure ((planeTranslate central)ᶜ)
    rw [frontier_eq_closure_inter_closure] at hp
    exact hp.2

/-- δ is chosen before all nearby side points and all subsequent test polyhedra.
The captured Ω is a literal component of a finite original open patch. -/
theorem both_sides_connected_polyhedral_test_domains
    (central : Z4) (hc : IsA3 central) (inside : Bool)
    (p : stablePlane) (hp : p ∈ frontier (planeTranslate central))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ (q : ℕ) (A : Finset GCell) (a : stablePlane) (δ : ℝ), 0 < δ ∧
      (∀ c ∈ A, GlobalStops q c) ∧ a ∈ interior (carrier A) ∧
      IsOpen (pathComponentIn (interior (carrier A)) a) ∧
      IsPathConnected (pathComponentIn (interior (carrier A)) a) ∧
      side central inside ∩ Metric.ball p δ ⊆ pathComponentIn (interior (carrier A)) a ∧
      pathComponentIn (interior (carrier A)) a ⊆ side central inside ∩ Metric.ball p ε ∧
      Finite (ZerothHomotopy ↥((pathComponentIn (interior (carrier A)) a)ᶜ)) ∧
      ∀ K : Set stablePlane, IsPolyhedron (stableChart '' K) →
        K ⊆ pathComponentIn (interior (carrier A)) a →
        ∀ base : ↥(pathComponentIn (interior (carrier A)) a \ K),
          Group.FG (FundamentalGroup ↥(pathComponentIn (interior (carrier A)) a \ K) base) := by
  obtain ⟨q,A,ρ,hρ,hA,hcapture,hsub,_⟩ :=
    both_sides_finite_patch_capture central hc inside p ε hε
  obtain ⟨η,hη,hmerge⟩ := side_M0 central hc inside p hp ρ hρ
  let δ := min ρ η
  have hδ : 0 < δ := lt_min hρ hη
  obtain ⟨a,haBall,haSide⟩ := mem_closure_iff.mp (boundary_in_side_closure central hc inside p hp)
    (Metric.ball p δ) Metric.isOpen_ball (Metric.mem_ball_self hδ)
  have haDist : dist a p < δ := Metric.mem_ball.mp haBall
  have haB : a ∈ interior (carrier A) := hcapture
    ⟨haSide,Metric.mem_ball.mpr (lt_of_lt_of_le haDist (min_le_left ρ η))⟩
  refine ⟨q,A,a,δ,hδ,hA,haB,
    GlobalFiniteComponents.global_open_component_isOpen A a,
    isPathConnected_pathComponentIn haB,?_,?_,
    GlobalFiniteComponents.global_open_component_complement_finite q A hA a haB,?_⟩
  · intro z hz
    exact (hmerge a z haSide hz.1
      (lt_of_lt_of_le haDist (min_le_right ρ η))
      (lt_of_lt_of_le (Metric.mem_ball.mp hz.2) (min_le_right ρ η))).mono hcapture
  · exact pathComponentIn_subset.trans hsub
  · intro K hK hKΩ base
    exact actual_component_ordinary_polyhedron_complement_fg q A hA a K hK hKΩ base

end RauzyN4.ActualConnectedCapture
end
end TransferUnit11


section TransferUnit12

/-! Actual original stereographic embedding into S3. Adding infinity can
add at most one path-component class; it does not silently identify R3 and S3. -/
noncomputable section
open Set Topology
open DifferentialGeometry.Topology
open scoped Classical
namespace RauzyN4.ActualSphereComplement
open R148ActualSphereCompactification GlobalPairEmbedding GlobalSafeRemainder
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

theorem finite_complement_after_one_point {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (hi : Function.Injective f) (p : Y)
    (hr : Set.range f = ({p}ᶜ : Set Y)) (U : Set X)
    [Finite (ZerothHomotopy ↥(Uᶜ))] : Finite (ZerothHomotopy ↥((f '' U)ᶜ)) := by
  have hne (x : X) : f x ≠ p := by
    have h : f x ∈ Set.range f := ⟨x,rfl⟩
    rw [hr] at h
    exact h
  have hp : p ∉ f '' U := by
    rintro ⟨x,hx,he⟩
    exact hne x he
  let inf : ↥((f '' U)ᶜ) := ⟨p,hp⟩
  have hinc (x : ↥(Uᶜ)) : f x.val ∈ (f '' U)ᶜ := by
    rintro ⟨z,hz,he⟩
    have he' := hi he
    exact x.property (he' ▸ hz)
  let inc : C(↥(Uᶜ),↥((f '' U)ᶜ)) :=
    ⟨fun x => ⟨f x.val,hinc x⟩,
      (f.continuous.comp continuous_subtype_val).subtype_mk hinc⟩
  let m : ZerothHomotopy ↥(Uᶜ) → ZerothHomotopy ↥((f '' U)ᶜ) :=
    ZerothHomotopy.lift (fun x => ZerothHomotopy.mk (inc x))
      (fun {x y} q => Quotient.sound ⟨q.map inc.continuous⟩)
  let g : Option (ZerothHomotopy ↥(Uᶜ)) → ZerothHomotopy ↥((f '' U)ᶜ)
    | none => ZerothHomotopy.mk inf
    | some c => m c
  apply Finite.of_surjective g
  intro c
  obtain ⟨y,rfl⟩ := ZerothHomotopy.mk_surjective c
  by_cases hy : y.val = p
  · refine ⟨none,?_⟩
    change ZerothHomotopy.mk inf = ZerothHomotopy.mk y
    exact congrArg ZerothHomotopy.mk (Subtype.ext hy.symm)
  · have hyr : y.val ∈ Set.range f := hr.symm.subset
      (show y.val ∈ ({p}ᶜ : Set Y) from hy)
    obtain ⟨x,hx⟩ := hyr
    have hxU : x ∉ U := fun hu => y.property ⟨x,hu,hx⟩
    refine ⟨some (ZerothHomotopy.mk ⟨x,hxU⟩),?_⟩
    change ZerothHomotopy.mk (inc ⟨x,hxU⟩) = ZerothHomotopy.mk y
    exact congrArg ZerothHomotopy.mk (Subtype.ext hx)

/-- Every actual capture component has finite complement components in the
literal standard ambient sphere, not just in the stable hyperplane. -/
theorem actual_component_S3_complement_finite
    (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ZerothHomotopy ↥((planeToSphere ''
      pathComponentIn (interior (carrier A)) x)ᶜ)) := by
  letI := GlobalFiniteComponents.global_open_component_complement_finite q A hA x hx
  exact finite_complement_after_one_point planeToSphere planeToSphere_injective infinity
    planeToSphere_range _

end RauzyN4.ActualSphereComplement
end
end TransferUnit12

section ExactActualConsumers
open Set Topology
open RauzyN4 GlobalPairEmbedding GlobalSafeRemainder
open DifferentialGeometry.Topology.PiecewiseLinear
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (K : Set stablePlane) (hK : IsPolyhedron (stableChart '' K))
    (hKΩ : K ⊆ pathComponentIn (interior (carrier A)) x)
    (base : ↥(pathComponentIn (interior (carrier A)) x \ K)) :
    Group.FG (FundamentalGroup ↥(pathComponentIn (interior (carrier A)) x \ K) base) :=
  ActualPLCoreTransfer.actual_component_ordinary_polyhedron_complement_fg q A hA x K hK hKΩ base
example (q : ℕ) (A : Finset GCell) (hA : ∀ c ∈ A, GlobalStops q c)
    (x : stablePlane) (hx : x ∈ interior (carrier A)) :
    Finite (ZerothHomotopy ↥((R148ActualSphereCompactification.planeToSphere ''
      pathComponentIn (interior (carrier A)) x)ᶜ)) :=
  ActualSphereComplement.actual_component_S3_complement_finite q A hA x hx
example (K Ω : Set stablePlane) (hK : IsCompact K) (hΩ : IsOpen Ω) (hKΩ : K ⊆ Ω) :
    ∃ N : Geometry.SimplicialComplex ℝ R3Coordinates, N.faces.Finite ∧
      IsCombinatorialManifoldWithBoundary 3 N ∧ IsCompact (OrdinaryPLCore.plCarrier N) ∧
      K ⊆ interior (OrdinaryPLCore.plCarrier N) ∧ OrdinaryPLCore.plCarrier N ⊆ Ω :=
  OrdinaryPLCore.actual_compact_PL_neighborhood K Ω hK hΩ hKΩ
end ExactActualConsumers

set_option Elab.async false
set_option maxHeartbeats 0
open Lean Elab Command in
run_cmd do
  let targets : List Name := [
    `RauzyN4.FinitePortFG.finite_port_group_fg,
    `RauzyN4.OpenCoverFG.finite_connected_open_cover_univ_fg,
    `RauzyN4.OpenCoverFG.finite_components_of_saturated_subset,
    `RauzyN4.OpenCoverFG.pathComponent_group_fg,
    `RauzyN4.DisconnectedCoverFG.fg_of_retraction,
    `RauzyN4.DisconnectedCoverFG.componentIn_group_fg,
    `RauzyN4.DisconnectedCoverFG.finite_open_cover_fg,
    `RauzyN4.PolyhedralShellFG.finite_subcomplex_complement_pi1_fg,
    `RauzyN4.DisconnectedCoverFG.saturated_subset_group_fg,
    `RauzyN4.PolyhedralShellFG.finite_subcomplex_complement_components,
    `RauzyN4.PolyhedralDomains.polyhedron_sdiff_pi1_fg,
    `RauzyN4.PolyhedralDomains.ordinary_open_shell_finite,
    `RauzyN4.PolyhedralDomains.actual_PL_open_shell_finite,
    `RauzyN4.EscapingComponents.escape_meets_shell,
    `RauzyN4.EscapingComponents.escaping_overlap_components_finite,
    `RauzyN4.TwoOpenPiecesFG.two_open_sets_fg,
    `RauzyN4.CompactCoreTransfer.double_buffer_core_transfer,
    `RauzyN4.ActualPLCoreTransfer.actual_component_ordinary_polyhedron_complement_fg,
    `RauzyN4.ActualConnectedCapture.both_sides_connected_polyhedral_test_domains,
    `RauzyN4.ActualSphereComplement.finite_complement_after_one_point,
    `RauzyN4.ActualSphereComplement.actual_component_S3_complement_finite,
    `RauzyN4.OrdinaryPLCore.compact_PL_neighborhood,
    `RauzyN4.OrdinaryPLCore.actual_compact_PL_neighborhood,
    `RauzyN4.OrdinaryPLCore.actual_component_safe_core_PL_sandwich]
  for target in targets do
    let axs ← Lean.collectAxioms target
    for ax in axs do
      unless ax == `propext || ax == `Classical.choice || ax == `Quot.sound do
        throwError "UNPAID_TRANSFER_AXIOM {target}: {ax}"
    logInfo m!"TRANSFER_TARGET_ACCEPTED {target} :: {axs.toList}"
  logInfo m!"TRANSFER_TARGET_TOTAL {targets.length}"

open Lean Elab Command in
run_cmd do
  let prefixes : List String := ["RauzyN4.OrdinaryPLCore.","RauzyN4.FinitePortFG.",
    "RauzyN4.OpenCoverFG.","RauzyN4.DisconnectedCoverFG.","RauzyN4.PolyhedralShellFG.",
    "RauzyN4.PolyhedralDomains.","RauzyN4.EscapingComponents.","RauzyN4.TwoOpenPiecesFG.",
    "RauzyN4.CompactCoreTransfer.","RauzyN4.ActualPLCoreTransfer.",
    "RauzyN4.ActualConnectedCapture.","RauzyN4.ActualSphereComplement."]
  let env ← getEnv
  let mut checked : Nat := 0
  for (name,info) in Lean.SMap.foldStage2 (fun acc name info => (name,info)::acc)
      ([] : List (Name × ConstantInfo)) env.constants do
    if prefixes.any (fun p => p.isPrefixOf name.toString) then
      if info.isUnsafe || info.isPartial then throwError "UNSAFE_PARTIAL_TRANSFER_MATH {name}"
      checked := checked + 1
  logInfo m!"TRANSFER_PUBLIC_MATH_DECLARATIONS {checked}"
  logInfo "TRANSFER_PUBLIC_UNSAFE_PARTIAL_MATH 0"
