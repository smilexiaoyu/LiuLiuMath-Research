import RauzyN4.BingClosedSideCompression
import RauzyN4.BingFiniteRelativePush
import RauzyN4.BingCleanCollarRepair
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldInvariance
import DifferentialGeometry.Topology.PiecewiseLinear.ManifoldSubdivision
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
NOT_COMPILED candidate. Verification status must come from the root's
actual native and replay receipts, not from this source comment.

This module joins three genuine constructions: closed-side compression,
the finite relative 0/1/2 push, and clean-collar PL disk repair. The input
contains the original sphere embedding and its original whole-complement
small-circle property, the actual PL source disk, and an actual embedded
target disk with explicit contact/support/retained-set conditions. No
compact core, singular pushed map, collar, or replacement disk is supplied.

The PL source already is a finite geometric simplicial complex. Its
dimension bound is derived from IsPLBall, via the actual combinatorial
manifold theorem and card bound. No additional triangulation or source
parameterization certificate is assumed.

The fixed closed set is closure (P minus K). Since P is closed this set
lies in P; a closed equalizer proves that the old map remains the identity
there. Its containment in closure V supplies its open-side range. No
ambient interior of a two-dimensional disk is used.
-/

noncomputable section
open Set Topology Metric Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open DifferentialGeometry.Topology.SimplicialComplex
open scoped ContinuousMap

namespace RauzyN4.BingClosedSideRepair

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 5000000

abbrev Space3 := BingEuclideanSphereChart.Space3
abbrev SourceSphere := BingSourceSquareCut.SourceSphere
abbrev Side (e : C(SourceSphere, Space3)) (a : Space3) : Set Space3 :=
  connectedComponentIn (range e)ᶜ a

/-- A genuine closed fixed set for the finite relative push. Equality of
the old map with the identity extends by a closed equalizer inside P.
The actual closure of the padded open rim neighborhood controls its image. -/
theorem closed_fixed_set_of_padded_core
    {Y : Type*} [MetricSpace Y] {P K V U : Set Y} {g : Y → Y}
    (hP : IsClosed P) (hKeq : K = P \ V) (hVU : closure V ⊆ U)
    (hg : ContinuousOn g P) (hfix : EqOn g id (P \ K)) :
    closure (P \ K) ⊆ P ∧ EqOn g id (closure (P \ K)) ∧
      MapsTo g (closure (P \ K)) U := by
  have hPV : P \ K ⊆ V := by
    intro x hx
    by_contra hn
    exact hx.2 (hKeq.symm ▸ (show x ∈ P \ V from ⟨hx.1, hn⟩))
  have hEqClosed : IsClosed {x ∈ P | g x = x} :=
    hP.isClosed_eq hg continuousOn_id
  have hEq : closure (P \ K) ⊆ {x ∈ P | g x = x} :=
    closure_minimal (fun x hx => ⟨hx.1, hfix hx⟩) hEqClosed
  refine ⟨fun x hx => (hEq hx).1, fun x hx => (hEq hx).2, ?_⟩
  intro x hx
  rw [(hEq hx).2]
  exact hVU (closure_mono hPV hx)

/-- Choose an error buffer before the new map is constructed. The old
compact core image lies in the open support and avoids both the rim and
the retained set. Every sufficiently close relative map keeps these
conditions. No approximating map is an input. -/
theorem exists_clean_core_error_buffer
    {X Y : Type*} [TopologicalSpace X] [MetricSpace Y]
    {P K : Set X} (hK : IsCompact K) (hKP : K ⊆ P)
    {g : X → Y} (hg : ContinuousOn g P)
    {C R N : Set Y} (hC : IsClosed C) (hR : IsClosed R)
    (hN : IsOpen N) (hgN : MapsTo g P N)
    (hCgK : Disjoint C (g '' K))
    (hgR : (g '' P) ∩ R ⊆ C) :
    ∃ eta : ℝ, 0 < eta ∧
      ∀ f : X → Y,
        (∀ x ∈ K, dist (f x) (g x) < eta) → EqOn f g (P \ K) →
          Disjoint C (f '' K) ∧ (f '' P) ∩ R ⊆ C ∧ MapsTo f P N := by
  let W : Set Y := N \ (C ∪ R)
  have hW : IsOpen W := hN.sdiff (hC.union hR)
  have hgKW : g '' K ⊆ W := by
    rintro y ⟨x, hx, rfl⟩
    refine ⟨hgN (hKP hx), ?_⟩
    rintro (hxC | hxR)
    · exact disjoint_left.mp hCgK hxC (mem_image_of_mem g hx)
    · have hxC := hgR ⟨mem_image_of_mem g (hKP hx), hxR⟩
      exact disjoint_left.mp hCgK hxC (mem_image_of_mem g hx)
  obtain ⟨eta, heta, hbuffer⟩ :=
    (hK.image_of_continuousOn (hg.mono hKP)).exists_thickening_subset_open hW hgKW
  refine ⟨eta, heta, ?_⟩
  intro f hnear hfixed
  have hfKW : ∀ x ∈ K, f x ∈ W := by
    intro x hx
    exact hbuffer (Metric.mem_thickening_iff.mpr
      ⟨g x, mem_image_of_mem g hx, hnear x hx⟩)
  refine ⟨?_, ?_, ?_⟩
  · apply disjoint_left.mpr
    rintro y hyC ⟨x, hx, rfl⟩
    exact (hfKW x hx).2 (Or.inl hyC)
  · rintro y ⟨⟨x, hxP, rfl⟩, hxR⟩
    by_cases hxK : x ∈ K
    · exact ((hfKW x hxK).2 (Or.inr hxR)).elim
    · have heq := hfixed ⟨hxP, hxK⟩
      have hxgR : g x ∈ R := heq ▸ hxR
      exact heq.symm ▸ hgR ⟨mem_image_of_mem g hxP, hxgR⟩
  · intro x hxP
    by_cases hxK : x ∈ K
    · exact (hfKW x hxK).1
    · exact (hfixed ⟨hxP, hxK⟩).symm ▸ hgN hxP

/-- Produce the actual open-side singular map, compact core, clean rim,
and retained trace from the literal geometric contact data.

The finite relative push is applied to the given source complex itself.
Its two-dimensional face bound is proved from the original PL-disk
hypothesis. The compact core, closed fixed set, and error buffer are all
constructed internally. The outside-source ambient extension is only a
function; continuity is asserted exactly on the source disk. -/
theorem exists_open_side_compact_core_map_of_disk_contact
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (S : Geometry.SimplicialComplex ℝ Space3) [Finite S.faces]
    (hS : IsPLBall 2 S.space)
    (d : C(PathDisk.Disk, Space3)) (hd : IsEmbedding d)
    (hcontact : S.space ∩ frontier (Side e a) ⊆ range d)
    (hdU : range d ⊆ closure (Side e a))
    (hCU : (boundaryComplex 2 S).space ⊆ Side e a)
    (hCd : Disjoint (boundaryComplex 2 S).space (range d))
    (R N : Set Space3) (hR : IsClosed R) (hN : IsOpen N)
    (hSR : S.space ∩ R ⊆ (boundaryComplex 2 S).space)
    (hdR : range d ∩ R ⊆ (boundaryComplex 2 S).space)
    (hSN : S.space ⊆ N) (hdN : range d ⊆ N) :
    ∃ (K : Set Space3) (f : Space3 → Space3),
      IsCompact K ∧ K ⊆ S.space ∧ Disjoint (boundaryComplex 2 S).space K ∧
      ContinuousOn f S.space ∧ EqOn f id (S.space \ K) ∧
      MapsTo f S.space (Side e a) ∧ MapsTo f S.space N ∧
      Disjoint (boundaryComplex 2 S).space (f '' K) ∧
      (f '' S.space) ∩ R ⊆ (boundaryComplex 2 S).space := by
  classical
  let C : Set Space3 := (boundaryComplex 2 S).space
  letI : Finite (boundaryComplex 2 S).faces :=
    (boundaryComplex_faces_finite 2 S).to_subtype
  have hPcompact : IsCompact S.space := isCompact_geometricSpace S
  have hCcompact : IsCompact C := isCompact_geometricSpace (boundaryComplex 2 S)
  have hCS : C ⊆ S.space := boundaryComplex_space_subset 2 S
  have hC : C ⊆ S.space ∩ Side e a := fun x hx => ⟨hCS hx, hCU hx⟩
  have hUopen : IsOpen (Side e a) :=
    (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  obtain ⟨V, K, g, hV, hCV, hVU, hKeq, hK, hKS, hCK, _hpadded,
      hg, hgfix, hgU, hgN, hCgK, hgR⟩ :=
    BingClosedSideCompression.exists_padded_core_compression S.space (Side e a) C R N
      hPcompact hUopen hCcompact hC d hd hcontact hdU hCd hSR hdR hSN hdN
  let B : Set Space3 := closure (S.space \ K)
  obtain ⟨hBS, hgBfix, hgBU⟩ :=
    closed_fixed_set_of_padded_core hPcompact.isClosed hKeq hVU hg hgfix
  have hBclosed : IsClosed B := isClosed_closure
  obtain ⟨eta, heta, hstable⟩ := exists_clean_core_error_buffer
    hK hKS hg hCcompact.isClosed hR hN hgN hCgK hgR
  have hdim : ∀ s ∈ S.faces, s.card ≤ 3 := fun s hs =>
    IsCombinatorialManifoldWithBoundary.card_le S hS.isCombinatorialManifoldWithBoundary hs
  obtain ⟨F, hFU, hFB, hFnear⟩ :=
    BingFiniteRelativePush.sphere_component_relative_push_of_closed_fixed_set
      e he a hfill S hdim g hg hgU B hBclosed hBS hgBU heta
  let f : Space3 → Space3 := fun x => if hx : x ∈ S.space then F ⟨x, hx⟩ else x
  have hfF : ∀ x : S.space, f x.val = F x := by
    intro x
    simp only [f, dif_pos x.property]
  have hres : S.space.domRestrict f = F := by
    funext x
    exact hfF x
  have hfcont : ContinuousOn f S.space := by
    rw [continuousOn_iff_continuous_domRestrict, hres]
    exact F.continuous
  have hfgfix : EqOn f g (S.space \ K) := by
    intro x hx
    exact (hfF ⟨x, hx.1⟩).trans (hFB ⟨x, hx.1⟩ (subset_closure hx))
  have hfgnear : ∀ x ∈ K, dist (f x) (g x) < eta := by
    intro x hx
    rw [hfF ⟨x, hKS hx⟩]
    exact hFnear ⟨x, hKS hx⟩
  obtain ⟨hCfK, hfR, hfN⟩ := hstable f hfgnear hfgfix
  refine ⟨K, f, hK, hKS, hCK, hfcont, ?_, ?_, hfN, hCfK, hfR⟩
  · intro x hx
    exact (hfgfix hx).trans (hgfix hx)
  · intro x hx
    rw [hfF ⟨x, hx⟩]
    exact hFU ⟨⟨x, hx⟩, rfl⟩

/-- The cross-stage geometric repair theorem. It consumes actual source
and target disks and the original sphere-complement circle condition;
the compressed map, compact core, relative open-side push, and embedded
repair are all outputs of the proof. The old complete boundary parameter
is retained pointwise. -/
theorem exists_embedded_open_side_repair_of_disk_contact
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (S : Geometry.SimplicialComplex ℝ Space3) [Finite S.faces]
    (hS : IsPLBall 2 S.space)
    (gamma : (Fin 3 → ℝ) → Space3)
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) (boundaryComplex 2 S).space)
    (d : C(PathDisk.Disk, Space3)) (hd : IsEmbedding d)
    (hcontact : S.space ∩ frontier (Side e a) ⊆ range d)
    (hdU : range d ⊆ closure (Side e a))
    (hCU : (boundaryComplex 2 S).space ⊆ Side e a)
    (hCd : Disjoint (boundaryComplex 2 S).space (range d))
    (R N : Set Space3) (hR : IsClosed R) (hN : IsOpen N)
    (hSR : S.space ∩ R ⊆ (boundaryComplex 2 S).space)
    (hdR : range d ∩ R ⊆ (boundaryComplex 2 S).space)
    (hSN : S.space ⊆ N) (hdN : range d ⊆ N) :
    ∃ (D : Set Space3) (r : (Fin 3 → ℝ) → Space3),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ Side e a ∧ D ⊆ N ∧
      D ∩ R = (boundaryComplex 2 S).space ∩ R ∧
      EqOn r gamma (stdSimplexBoundary 2) := by
  obtain ⟨K, f, hK, hKS, hCK, hf, hfix, hfU, hfN, hCfK, hfR⟩ :=
    exists_open_side_compact_core_map_of_disk_contact e he a hfill S hS d hd
      hcontact hdU hCU hCd R N hR hN hSR hdR hSN hdN
  have hUopen : IsOpen (Side e a) :=
    (isCompact_range e.continuous).isClosed.isOpen_compl.connectedComponentIn
  have hdim : Module.finrank ℝ Space3 = 3 := by
    simp [Space3, BingEuclideanSphereChart.Space3]
  have hdec : (fun x y : Space3 => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq Space3) := Subsingleton.elim _ _
  have hboundary :
      (@boundaryComplex Space3 _ _
        (fun x y : Space3 => Classical.propDecidable (x = y)) 2 S).space =
      (boundaryComplex 2 S).space :=
    congrArg (fun inst : DecidableEq Space3 =>
      (@boundaryComplex Space3 _ _ inst 2 S).space) hdec
  obtain ⟨D, r, hr, hDU, hDR, hrfix⟩ :=
    BingCleanCollarRepair.exists_repair_of_compact_core hdim S hS (gamma := gamma)
      (by simpa only [hboundary] using hgamma)
      hK hKS (by simpa only [hboundary] using hCK)
      (by simpa only [hboundary] using hCfK) hf hfix (hUopen.inter hN)
      (fun x hx => ⟨hfU hx, hfN hx⟩) hR (by simpa only [hboundary] using hfR)
  refine ⟨D, r, hr, hDU.trans inter_subset_left, hDU.trans inter_subset_right, ?_, hrfix⟩
  simpa only [hboundary] using hDR

/-- Exact retained trace when the retained set contains the old rim. -/
theorem exists_embedded_open_side_repair_exact_trace
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e) (a : Space3)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (S : Geometry.SimplicialComplex ℝ Space3) [Finite S.faces]
    (hS : IsPLBall 2 S.space)
    (gamma : (Fin 3 → ℝ) → Space3)
    (hgamma : IsPLHomeomorphOn gamma (stdSimplexBoundary 2) (boundaryComplex 2 S).space)
    (d : C(PathDisk.Disk, Space3)) (hd : IsEmbedding d)
    (hcontact : S.space ∩ frontier (Side e a) ⊆ range d)
    (hdU : range d ⊆ closure (Side e a))
    (hCU : (boundaryComplex 2 S).space ⊆ Side e a)
    (hCd : Disjoint (boundaryComplex 2 S).space (range d))
    (R N : Set Space3) (hR : IsClosed R) (hN : IsOpen N)
    (hCR : (boundaryComplex 2 S).space ⊆ R)
    (hSR : S.space ∩ R ⊆ (boundaryComplex 2 S).space)
    (hdR : range d ∩ R ⊆ (boundaryComplex 2 S).space)
    (hSN : S.space ⊆ N) (hdN : range d ⊆ N) :
    ∃ (D : Set Space3) (r : (Fin 3 → ℝ) → Space3),
      IsPLHomeomorphOn r (stdSimplex ℝ (Fin 3)) D ∧
      D ⊆ Side e a ∧ D ⊆ N ∧
      D ∩ R = (boundaryComplex 2 S).space ∧
      EqOn r gamma (stdSimplexBoundary 2) := by
  obtain ⟨D, r, hr, hDU, hDN, hDR, hrfix⟩ :=
    exists_embedded_open_side_repair_of_disk_contact e he a hfill S hS gamma hgamma
      d hd hcontact hdU hCU hCd R N hR hN hSR hdR hSN hdN
  exact ⟨D, r, hr, hDU, hDN, hDR.trans (inter_eq_left.mpr hCR), hrfix⟩

/-- Simultaneous repairs in prescribed disjoint open supports. Every
individual disk is generated by the full compression/push/repair chain.
The supports control both size and pairwise disjointness. -/
theorem exists_disjoint_small_open_side_repairs
    {I : Type*}
    (e : C(SourceSphere, Space3)) (he : IsEmbedding e)
    (hfill : BingCircleControl.SmallCircleFilling (range e)ᶜ)
    (a : I → Space3)
    (S : I → Geometry.SimplicialComplex ℝ Space3) [∀ i, Finite (S i).faces]
    (hS : ∀ i, IsPLBall 2 (S i).space)
    (gamma : I → (Fin 3 → ℝ) → Space3)
    (hgamma : ∀ i, IsPLHomeomorphOn (gamma i) (stdSimplexBoundary 2)
      (boundaryComplex 2 (S i)).space)
    (d : I → C(PathDisk.Disk, Space3)) (hd : ∀ i, IsEmbedding (d i))
    (hcontact : ∀ i, (S i).space ∩ frontier (Side e (a i)) ⊆ range (d i))
    (hdU : ∀ i, range (d i) ⊆ closure (Side e (a i)))
    (hCU : ∀ i, (boundaryComplex 2 (S i)).space ⊆ Side e (a i))
    (hCd : ∀ i, Disjoint (boundaryComplex 2 (S i)).space (range (d i)))
    (R : Set Space3) (hR : IsClosed R)
    (hCR : ∀ i, (boundaryComplex 2 (S i)).space ⊆ R)
    (hSR : ∀ i, (S i).space ∩ R ⊆ (boundaryComplex 2 (S i)).space)
    (hdR : ∀ i, range (d i) ∩ R ⊆ (boundaryComplex 2 (S i)).space)
    (N : I → Set Space3) (hN : ∀ i, IsOpen (N i))
    (hSN : ∀ i, (S i).space ⊆ N i) (hdN : ∀ i, range (d i) ⊆ N i)
    (hsep : ∀ i j, i ≠ j → Disjoint (N i) (N j))
    (c : I → Space3) {epsilon : ℝ} (hepsilon : 0 < epsilon)
    (hsize : ∀ i, N i ⊆ closedBall (c i) (epsilon / 4)) :
    ∃ (D : I → Set Space3) (r : I → (Fin 3 → ℝ) → Space3),
      (∀ i, IsPLHomeomorphOn (r i) (stdSimplex ℝ (Fin 3)) (D i)) ∧
      (∀ i, D i ⊆ Side e (a i)) ∧ (∀ i, D i ⊆ N i) ∧
      (∀ i, D i ∩ R = (boundaryComplex 2 (S i)).space) ∧
      (∀ i, EqOn (r i) (gamma i) (stdSimplexBoundary 2)) ∧
      (∀ i, Metric.diam (D i) < epsilon) ∧
      ∀ i j, i ≠ j → Disjoint (D i) (D j) := by
  choose D r hr hDU hDN hDR hrfix using fun i =>
    exists_embedded_open_side_repair_exact_trace e he (a i) hfill (S i) (hS i)
      (gamma i) (hgamma i) (d i) (hd i) (hcontact i) (hdU i) (hCU i) (hCd i)
      R (N i) hR (hN i) (hCR i) (hSR i) (hdR i) (hSN i) (hdN i)
  refine ⟨D, r, hr, hDU, hDN, hDR, hrfix, ?_, ?_⟩
  · intro i
    have hdiam := Metric.diam_le_of_subset_closedBall
      (by positivity : 0 ≤ epsilon / 4) ((hDN i).trans (hsize i))
    linarith only [hdiam, hepsilon]
  · intro i j hij
    exact (hsep i j hij).mono (hDN i) (hDN j)

end RauzyN4.BingClosedSideRepair
