import RauzyN4.BingRelativeFaceGeometry
import DifferentialGeometry.Topology.PiecewiseLinear.ClosedStarNeighborhood
import Mathlib.Topology.Connected.Clopen

/-!
A compact connected proper subset of a PL two-sphere with connected
complement has PL disk neighborhoods inside every prescribed open set.
The complement obstacle and every circle filling are constructed here.
-/

noncomputable section

open Set Filter Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingNonseparatingTraceDisk

set_option autoImplicit false
set_option maxHeartbeats 4800000

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Delta := stdSimplex ℝ (Fin 3)

/-- Compact connected neighborhoods in a connected set give a compact connected
hull of every nonempty compact subset. No local path connectivity is needed. -/
private theorem compact_connected_hull {X : Type*} [TopologicalSpace X]
    {W K : Set X} (hW : IsConnected W) (hK : IsCompact K) (hne : K.Nonempty) (hKW : K ⊆ W)
    (localHull : ∀ x ∈ W, ∃ B : Set X, IsCompact B ∧ IsConnected B ∧ B ⊆ W ∧ B ∈ 𝓝[W] x) :
    ∃ Q : Set X, IsCompact Q ∧ IsConnected Q ∧ K ⊆ Q ∧ Q ⊆ W := by
  classical
  let R (x y : X) : Prop := ∃ B : Set X, IsCompact B ∧ IsConnected B ∧
    B ⊆ W ∧ x ∈ B ∧ y ∈ B
  have near (x : X) (hx : x ∈ W) : ∀ᶠ y in 𝓝[W] x, R x y := by
    obtain ⟨B, hb, hc, hBW, hn⟩ := localHull x hx
    have hxb : x ∈ B := mem_of_mem_nhdsWithin hx hn
    filter_upwards [hn] with y hy
    exact ⟨B, hb, hc, hBW, hxb, hy⟩
  have trans (x y z : X) (_ : x ∈ W) (_ : y ∈ W) (_ : z ∈ W)
      (hxy : R x y) (hyz : R y z) : R x z := by
    obtain ⟨A, ha, hc, hAW, hxa, hya⟩ := hxy
    obtain ⟨B, hb, hd, hBW, hyb, hzb⟩ := hyz
    exact ⟨A ∪ B, ha.union hb, hc.union ⟨y,hya,hyb⟩ hd, union_subset hAW hBW,
      Or.inl hxa, Or.inr hzb⟩
  have symm (x y : X) (_ : x ∈ W) (_ : y ∈ W) (h : R x y) : R y x := by
    obtain ⟨B, hb, hc, hBW, hx, hy⟩ := h
    exact ⟨B, hb, hc, hBW, hy, hx⟩
  obtain ⟨a, ha⟩ := hne
  have cover (x : K) : ∃ B : Set X, IsCompact B ∧ IsConnected B ∧
      B ⊆ W ∧ a ∈ B ∧ B ∈ 𝓝[W] x.val := by
    obtain ⟨C, hC, hCc, hCW, haC, hxC⟩ :=
      hW.isPreconnected.induction₂ R near trans symm (hKW ha) (hKW x.property)
    obtain ⟨B, hB, hBc, hBW, hBn⟩ := localHull x.val (hKW x.property)
    have hxB := mem_of_mem_nhdsWithin (hKW x.property) hBn
    exact ⟨C ∪ B, hC.union hB, hCc.union ⟨x.val,hxC,hxB⟩ hBc, union_subset hCW hBW,
      Or.inl haC, mem_of_superset hBn subset_union_right⟩
  choose B hc hconn hBW haB hn using cover
  obtain ⟨f, hf⟩ := hK.elim_nhdsWithin_subcover' (fun x hx => B ⟨x,hx⟩)
    (fun x hx => (nhdsWithin_mono x hKW) (hn ⟨x,hx⟩))
  let t : Finset K := insert ⟨a,ha⟩ f
  let Q := ⋃ x ∈ t, B x
  have haQ : a ∈ Q := mem_iUnion₂.mpr ⟨⟨a,ha⟩, Finset.mem_insert_self _ _, haB _⟩
  have hp : IsPreconnected Q := by
    have h : IsPreconnected (⋃ x : t, B x.val) :=
      isPreconnected_iUnion ⟨a, mem_iInter.mpr fun x => haB x.val⟩
        (fun x => (hconn x.val).isPreconnected)
    convert h using 1
    ext x
    simp [Q]
  refine ⟨Q, t.isCompact_biUnion (fun x _ => hc x), ⟨⟨a,haQ⟩, hp⟩, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hf hx)
    exact mem_iUnion₂.mpr ⟨y, Finset.mem_insert_of_mem hy, hxy⟩
  · intro x hx
    obtain ⟨y, _, hxy⟩ := mem_iUnion₂.mp hx
    exact hBW y hxy

private theorem sphere_complement_hull {S A V : Set E3} (hS : IsPLSphere 2 S)
    (hA : IsCompact A) (hconn : IsConnected (S \ A)) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ Q : Set E3, IsCompact Q ∧ IsConnected Q ∧ S \ V ⊆ Q ∧ Q ⊆ S \ A := by
  classical
  letI : DecidableEq E3 := Classical.decEq E3
  obtain ⟨L, hfin, hLS⟩ := hS.isPolyhedron.exists_simplicialComplex
  letI : Finite L.faces := hfin.to_subtype
  have hm : IsCombinatorialManifold 2 L :=
    (show IsPLSphere 2 L.space from hLS.symm ▸ hS).isCombinatorialManifold
  have hloc (x : E3) (hx : x ∈ S \ A) :
      ∃ B : Set E3, IsCompact B ∧ IsConnected B ∧ B ⊆ S \ A ∧ B ∈ 𝓝[S \ A] x := by
    obtain ⟨B, hB, hBU, hBn⟩ := hm.exists_isPLBall_subset_of_mem_nhds
      (hLS.symm.subset hx.1) (hA.isClosed.isOpen_compl.mem_nhds hx.2)
    have hBS : B ⊆ S ∩ Aᶜ := hLS ▸ hBU
    have hBn' : B ∈ 𝓝[S] x := by rwa [← hLS]
    exact ⟨B, hB.isPolyhedron.isCompact, hB.isConnected, hBS, (nhdsWithin_mono x sdiff_subset) hBn'⟩
  obtain ⟨a, ha⟩ := hconn.nonempty
  have hOutside : S \ V ⊆ S \ A := fun _ h => ⟨h.1, fun ha' => h.2 (hAV ha')⟩
  obtain ⟨Q, hQ, hc, hs, hsub⟩ := compact_connected_hull hconn
    ((hS.isPolyhedron.isCompact.diff hV).insert a) ⟨a, mem_insert _ _⟩
    (insert_subset ha hOutside) hloc
  exact ⟨Q, hQ, hc, (subset_insert _ _).trans hs, hsub⟩

/-- Every PL circle off a connected obstacle has one entire spherical disk off it. -/
private theorem disk_avoiding_obstacle {S Q J : Set E3} (hS : IsPLSphere 2 S)
    (hQ : IsConnected Q) (hQS : Q ⊆ S) (hJ : IsPLSphere 1 J) (hJU : J ⊆ S ∩ Qᶜ) :
    ∃ B : Set E3, IsPLBall 2 B ∧ J ⊆ B ∧ B ⊆ S ∩ Qᶜ := by
  obtain ⟨B, D, b, d, hb, hd, _, _, cover, meet⟩ :=
    exists_isPLBall_pair_of_isPLSphere_two hS hJ (hJU.trans inter_subset_left)
  have hB : IsPLBall 2 B := ⟨b,hb⟩
  have hD : IsPLBall 2 D := ⟨d,hd⟩
  have hdis : Q ∩ (B ∩ D) = ∅ := by
    rw [meet]
    exact eq_empty_iff_forall_notMem.mpr fun _ h => (hJU h.2).2 h.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hQ.isPreconnected B D
    hB.isPolyhedron.isClosed hD.isPolyhedron.isClosed (hQS.trans cover.symm.subset) hdis with h | h
  · refine ⟨D, hD, meet.symm.subset.trans inter_subset_right, ?_⟩
    intro x hx
    exact ⟨cover.subset (Or.inr hx), fun hq => (hJU (meet.subset ⟨h hq,hx⟩)).2 hq⟩
  · refine ⟨B, hB, meet.symm.subset.trans inter_subset_left, ?_⟩
    intro x hx
    exact ⟨cover.subset (Or.inl hx), fun hq => (hJU (meet.subset ⟨hx,h hq⟩)).2 hq⟩

/-- For every prescribed relatively open neighborhood on a PL sphere, this gives
one closed intrinsic PL disk containing the whole trace in its rim complement. -/
theorem exists_nonseparating_trace_disk {S A V : Set E3} (hS : IsPLSphere 2 S)
    (hA : IsCompact A) (hcA : IsConnected A) (hAS : A ⊆ S)
    (hcomp : IsConnected (S \ A)) (hV : IsOpen V) (hAV : A ⊆ V) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q Delta D ∧ D ⊆ S ∩ V ∧
      A ⊆ D \ q '' stdSimplexBoundary 2 ∧ ∀ x ∈ A, D ∈ 𝓝[S] x := by
  obtain ⟨Q,hQ,hc,hSQ,hQA⟩ := sphere_complement_hull hS hA hcomp hV hAV
  have hAQ : A ⊆ S ∩ Qᶜ := fun _ ha => ⟨hAS ha, fun hq => (hQA hq).2 ha⟩
  have hproper : (S \ Qᶜ).Nonempty := by
    obtain ⟨p,hp⟩ := hc.nonempty
    exact ⟨p, (hQA hp).1, fun hn => hn hp⟩
  obtain ⟨D,q,hD,hDU,hAi,hAn⟩ := BingTerminalPatchEngulfing.exists_disk_engulfing_connected_trace
    hS hQ.isClosed.isOpen_compl hQ.isClosed.isOpen_compl Subset.rfl hA hcA hAQ hproper
    (by
      intro J hJ hJU
      obtain ⟨B, hB, hJB, hBU⟩ := disk_avoiding_obstacle hS hc (hQA.trans sdiff_subset) hJ hJU
      exact hB.nullhomotopic_inclusion hJB hBU)
  refine ⟨D,q,hD,hDU.trans ?_,hAi,hAn⟩
  intro x hx
  refine ⟨hx.1, ?_⟩
  by_contra h
  exact hx.2 (hSQ ⟨hx.1,h⟩)

/-- The literal open set is in the surface subtype, so its boundary in ambient three-space
has no effect on the containment statement. -/
theorem exists_nonseparating_trace_disk_relative {S A : Set E3} {N : Set S}
    (hS : IsPLSphere 2 S) (hA : IsCompact A) (hcA : IsConnected A) (hAS : A ⊆ S)
    (hcomp : IsConnected (S \ A)) (hN : IsOpen N)
    (hAN : ∀ x (hx : x ∈ A), (⟨x,hAS hx⟩ : S) ∈ N) :
    ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q Delta D ∧ D ⊆ (Subtype.val : S → E3) '' N ∧
      A ⊆ D \ q '' stdSimplexBoundary 2 ∧ ∀ x ∈ A, D ∈ 𝓝[S] x := by
  obtain ⟨V,hV,hVN⟩ := (isOpen_induced_iff (f := (Subtype.val : S → E3))).mp hN
  have hAV : A ⊆ V := by
    intro x hx
    exact hVN.symm.subset (hAN x hx)
  obtain ⟨D,q,hD,hDV,hAi,hAn⟩ := exists_nonseparating_trace_disk hS hA hcA hAS hcomp hV hAV
  refine ⟨D,q,hD,?_,hAi,hAn⟩
  intro x hx
  have h := hDV hx
  exact ⟨⟨x,h.1⟩, hVN.subset h.2, rfl⟩

/-- Empty traces require no disk. An empty relative window is allowed in this form. -/
theorem trace_empty_or_disk {S A : Set E3} {N : Set S}
    (hS : IsPLSphere 2 S) (hA : IsCompact A) (hcA : IsPreconnected A) (hAS : A ⊆ S)
    (hcomp : IsConnected (S \ A)) (hN : IsOpen N)
    (hAN : ∀ x (hx : x ∈ A), (⟨x,hAS hx⟩ : S) ∈ N) :
    A = ∅ ∨ ∃ (D : Set E3) (q : (Fin 3 → ℝ) → E3),
      IsPLHomeomorphOn q Delta D ∧ D ⊆ (Subtype.val : S → E3) '' N ∧
      A ⊆ D \ q '' stdSimplexBoundary 2 ∧ ∀ x ∈ A, D ∈ 𝓝[S] x := by
  rcases A.eq_empty_or_nonempty with h | h
  · exact Or.inl h
  · exact Or.inr (exists_nonseparating_trace_disk_relative hS hA ⟨h,hcA⟩ hAS hcomp hN hAN)

end RauzyN4.BingNonseparatingTraceDisk
