import RauzyN4.PerimeterSeams
import RauzyN4.R148ActualRecursiveOpenDiskPorts
import Mathlib.Tactic

/-!
UNVERIFIED_BY_NATIVE_WORKER

This file is the actual arc-level exclusion candidate following the frozen
root-port material.  The main lemma is deliberately proved from the complete
neighbour classification, the point/nonpoint root-family split, and the
perimeter intersection table.  It does not take a finite list of possible
third tiles as a hypothesis.  The four concrete arcs are the entries
15, 21, 22, and 23, identified through `perimeterArc` rather than through a
caller supplied certificate.

The second half records the closed-complement neighbourhood which retains
exactly three complete translated original tiles.  It is a closed lattice
construction, not a claim that the whole open boundary is connected or that
its fundamental group is trivial.
-/

noncomputable section
open Set Pointwise Filter Topology
namespace RauzyN4.R148ActualRootArcExclusiveNeighborhoods
open ReversingZipper
open RauzyN4.R148ActualRecursiveOpenDiskPorts

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 24000000
set_option maxRecDepth 100000

/- The only elementary endpoint bookkeeping used below. -/
private theorem perimeter_inter_other_is_endpoint
    (r : Fin 12) (k j : Fin 4) {x : R4} (hkj : k ≠ j)
    (hxk : x ∈ perimeterPiece r k) (hxj : x ∈ perimeterPiece r j) :
    x = perimeterVertex r k ∨
      x = perimeterVertex r (FourArcCircle.next k) := by
  by_cases hnext : j = FourArcCircle.next k
  · right
    have hxi : x ∈ perimeterPiece r k ∩ perimeterPiece r (FourArcCircle.next k) :=
      ⟨hxk, by simpa [hnext] using hxj⟩
    rw [perimeter_adjacent r k] at hxi
    exact Set.mem_singleton_iff.mp hxi
  · by_cases hprev : k = FourArcCircle.next j
    · left
      have hxi : x ∈ perimeterPiece r j ∩ perimeterPiece r (FourArcCircle.next j) :=
        ⟨hxj, by simpa [hprev] using hxk⟩
      rw [perimeter_adjacent r j] at hxi
      have hv : x = perimeterVertex r (FourArcCircle.next j) :=
        Set.mem_singleton_iff.mp hxi
      simpa [hprev] using hv
    · exact (Set.disjoint_left.mp (perimeter_nonadjacent r k j hkj hnext hprev)
        hxk hxj).elim

private theorem endpoint_of_perimeter_vertex_mem_piece
    (r : Fin 12) (k j : Fin 4) {x : R4}
    (hxv : x = perimeterVertex r j) (hxk : x ∈ perimeterPiece r k) :
    x = perimeterVertex r k ∨
      x = perimeterVertex r (FourArcCircle.next k) := by
  by_cases hjk : j = k
  · left
    simpa [hjk] using hxv
  · by_cases hjnext : j = FourArcCircle.next k
    · right
      simpa [hjnext] using hxv
    · have hxj : x ∈ perimeterPiece r j := by
        rw [hxv, ← perimeter_left r j]
        exact (perimeterHomeomorph r j leftEnd).property
      exact perimeter_inter_other_is_endpoint r k j (Ne.symm hjk) hxk hxj

private theorem orientationHomeomorph_involutive (b : Bool)
    (t : ReversingZipper.Interval) :
    orientationHomeomorph b (orientationHomeomorph b t) = t := by
  cases b <;> simp [orientationHomeomorph]

private theorem orientationHomeomorph_strict (b : Bool)
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    orientationHomeomorph b t ≠ leftEnd ∧
      orientationHomeomorph b t ≠ rightEnd := by
  cases b
  · exact ⟨ht0, ht1⟩
  · constructor
    · intro h
      apply ht1
      apply Subtype.ext
      have hh := congrArg (fun z : ReversingZipper.Interval => (z : ℝ)) h
      change 1 - (t : ℝ) = 0 at hh
      change (t : ℝ) = 1
      linarith
    · intro h
      apply ht0
      apply Subtype.ext
      have hh := congrArg (fun z : ReversingZipper.Interval => (z : ℝ)) h
      change 1 - (t : ℝ) = 1 at hh
      change (t : ℝ) = 0
      linarith

/-
The central actual statement.  Every third translated tile is classified;
root neighbours are sent to another complete perimeter piece (or to a point
endpoint), and balanced neighbours are sent to a perimeter vertex.
-/
theorem no_other_tile_of_perimeter_interior
    (r : Fin 12) (k : Fin 4) {x : R4}
    (hxk : x ∈ perimeterPiece r k)
    (hleft : x ≠ perimeterVertex r k)
    (hright : x ≠ perimeterVertex r (FourArcCircle.next k))
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily (perimeterArc r k))) :
    x ∉ translatedTile q := by
  intro hxq
  have hxk' : ∀ z ∈ rootFamily (rootArcFamily (perimeterArc r k)),
      x ∈ translatedTile z := by
    change ∀ z ∈ rootFamily (rootArcFamily (perimeterArc r k)),
      x ∈ translatedTile z at hxk
    exact hxk
  have hx0 : x ∈ originalTile := by
    have hz : (0 : Z4) ∈ rootFamily (rootArcFamily (perimeterArc r k)) :=
      rootFamily_zero _
    have hx0' := hxk' 0 hz
    simpa only [translatedTile_zero] using hx0'
  have hroot : rootAt r ∈ rootFamily (rootArcFamily (perimeterArc r k)) := by
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨r, perimeter_contains_root r k, rfl⟩)
  have hxr : x ∈ translatedTile (rootAt r) :=
    hxk' _ hroot
  have hclass : q ∈ eighteenShifts :=
    (complete_neighbor_classification q).mp ⟨hq, hq0, ⟨x, hx0, hxq⟩⟩
  rw [shifts_split.1, Finset.mem_union] at hclass
  rcases hclass with hrootq | hbalanced
  · rw [← rootAt_range] at hrootq
    obtain ⟨j, hj, hjq⟩ := Finset.mem_image.mp hrootq
    have hjq' : q = rootAt j := hjq.symm
    have hjr : j ≠ r := by
      intro h
      apply hnot
      rw [hjq']
      simpa [h] using hroot
    have hpair : x ∈ rootJointSet ({r,j} : Finset (Fin 12)) :=
      (rootJoint_pair_mem x r j).mpr ⟨hx0, hxr, by simpa [hjq'] using hxq⟩
    by_cases hpoint : ({r,j} : Finset (Fin 12)) ∈ pointRootFamilies
    · rw [point_root_canonical hpoint] at hpair
      have hxpoint : x = periodicPoint (topMask (rootFamily ({r,j} : Finset (Fin 12)))) :=
        Set.mem_singleton_iff.mp hpair
      obtain ⟨l, hlmask⟩ := point_pair_on_perimeter r j (Ne.symm hjr) hpoint
      have hxvertex : x = perimeterVertex r l := by
        rw [hxpoint, hlmask]
        rfl
      rcases endpoint_of_perimeter_vertex_mem_piece r k l hxvertex hxk with h | h
      · exact (hleft h).elim
      · exact (hright h).elim
    · have hN : (rootJointSet ({r,j} : Finset (Fin 12))).Nonempty :=
        ⟨x, hpair⟩
      have hallowed : ({r,j} : Finset (Fin 12)) ∈ allowedRootFamilies :=
        (root_joint_nonempty_iff (by simp)).mp hN
      have hi : ({r,j} : Finset (Fin 12)) ∈ Finset.univ.image rootArcFamily := by
        rw [rootArcFamily_range]
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hallowed, hpoint⟩,
            by simpa [hjr, Ne.symm hjr]⟩
      obtain ⟨i, hiuniv, hifam⟩ := Finset.mem_image.mp hi
      have hri : r ∈ rootArcFamily i := by rw [hifam]; simp
      obtain ⟨l, hl⟩ := perimeter_covers_arcs r i hri
      have hxl : x ∈ perimeterPiece r l := by
        change x ∈ rootJointSet (rootArcFamily (perimeterArc r l))
        rw [hl, hifam]
        exact hpair
      by_cases hsame : l = k
      · apply hnot
        have hqfam : rootAt j ∈ rootFamily (rootArcFamily (perimeterArc r l)) := by
          rw [hl, hifam]
          exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, by simp, rfl⟩)
        simpa [hjq', hsame] using hqfam
      · rcases perimeter_inter_other_is_endpoint r k l (Ne.symm hsame) hxk hxl with h | h
        · exact (hleft h).elim
        · exact (hright h).elim
  · have hpair : x ∈ originalTile ∩ translatedTile q := ⟨hx0, hxq⟩
    rw [balanced_contact_eq_singleton hbalanced] at hpair
    have hxpoint : x = periodicPoint (positiveMask q) :=
      Set.mem_singleton_iff.mp hpair
    have hrootstar : rootAt r ∈ periodicStar (positiveMask q) :=
      (periodicPoint_tile_iff (balanced_mask_nontrivial hbalanced)
        (eighteen_a3_ne_zero (twelveRoots_subset_eighteen (rootAt_mem r))).1).mp
        (hxpoint ▸ hxr)
    obtain ⟨l, hlmask⟩ := balanced_perimeter_vertices q hbalanced r hrootstar
    have hxvertex : x = perimeterVertex r l := by
      rw [hxpoint, hlmask]
      rfl
    rcases endpoint_of_perimeter_vertex_mem_piece r k l hxvertex hxk with h | h
    · exact (hleft h).elim
    · exact (hright h).elim

/- Concrete strict-interior wrappers.  `u` is the perimeter orientation of
the source parameter, so the four claims retain the literal rootArc charts. -/
private theorem rootArc_from_perimeter
    (r : Fin 12) (k : Fin 4) (i : Fin 24)
    (hi : perimeterArc r k = i) (t : ReversingZipper.Interval) :
    (perimeterHomeomorph r k
      (orientationHomeomorph (perimeterReverse r k) t) : R4) =
      (rootArcHomeomorph i t : R4) := by
  change (rootArcHomeomorph (perimeterArc r k)
    (orientationHomeomorph (perimeterReverse r k)
      (orientationHomeomorph (perimeterReverse r k) t)) : R4) = _
  rw [hi, orientationHomeomorph_involutive]

private theorem actual_arc_no_other
    (r : Fin 12) (k : Fin 4) (i : Fin 24)
    (hi : perimeterArc r k = i)
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd)
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily i)) :
    (rootArcHomeomorph i t : R4) ∉ translatedTile q := by
  let u := orientationHomeomorph (perimeterReverse r k) t
  have hu : u ≠ leftEnd ∧ u ≠ rightEnd :=
    orientationHomeomorph_strict (perimeterReverse r k) ht0 ht1
  have hnot' : q ∉ rootFamily (rootArcFamily (perimeterArc r k)) := by
    simpa [hi] using hnot
  have hleft : (perimeterHomeomorph r k u : R4) ≠ perimeterVertex r k := by
    intro h
    apply hu.1
    apply (perimeterHomeomorph r k).injective
    exact Subtype.ext (h.trans (perimeter_left r k).symm)
  have hright : (perimeterHomeomorph r k u : R4) ≠
      perimeterVertex r (FourArcCircle.next k) := by
    intro h
    apply hu.2
    apply (perimeterHomeomorph r k).injective
    exact Subtype.ext (h.trans (perimeter_right r k).symm)
  have hper := no_other_tile_of_perimeter_interior r k
    (x := (perimeterHomeomorph r k u : R4))
    (perimeterHomeomorph r k u).property hleft hright q hq hq0 hnot'
  intro hxq
  apply hper
  rw [← rootArc_from_perimeter r k i hi t] at hxq
  exact hxq

theorem actual_arc15_no_other_tile
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd)
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily 15)) :
    (rootArcHomeomorph 15 t : R4) ∉ translatedTile q :=
  actual_arc_no_other 5 2 15 (by decide) ht0 ht1 q hq hq0 hnot

theorem actual_arc21_no_other_tile
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd)
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily 21)) :
    (rootArcHomeomorph 21 t : R4) ∉ translatedTile q :=
  actual_arc_no_other 9 0 21 (by decide) ht0 ht1 q hq hq0 hnot

theorem actual_arc22_no_other_tile
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd)
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily 22)) :
    (rootArcHomeomorph 22 t : R4) ∉ translatedTile q :=
  actual_arc_no_other 9 3 22 (by decide) ht0 ht1 q hq hq0 hnot

theorem actual_arc23_no_other_tile
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd)
    (q : Z4) (hq : IsA3 q) (hq0 : q ≠ 0)
    (hnot : q ∉ rootFamily (rootArcFamily 23)) :
    (rootArcHomeomorph 23 t : R4) ∉ translatedTile q :=
  actual_arc_no_other 10 3 23 (by decide) ht0 ht1 q hq hq0 hnot

/- A three-tile closed obstruction.  It is the pair construction with a
 second nonzero translate retained; the membership theorem is literal and
 keeps both excluded root vectors visible. -/
def tripleOtherLattice (r s : Fin 12) : Set R4 :=
  pairOtherLattice r ∩
    vectorTranslate (latticeVec (rootAt s)) '' nonzeroLattice

theorem tripleOtherLattice_isClosed (r s : Fin 12) :
    IsClosed (tripleOtherLattice r s) :=
  (pairOtherLattice_isClosed r).inter
    ((vectorTranslate (latticeVec (rootAt s))).isClosedMap _ nonzeroLattice_isClosed)

private theorem zero_not_mem_nonzeroLattice' : (0 : R4) ∉ nonzeroLattice := by
  rintro ⟨q,⟨_,hq0⟩,he⟩
  apply hq0
  funext i
  have hi : (q i : ℝ) = 0 := congrFun he i
  exact_mod_cast hi

theorem mem_tripleOtherLattice_iff (r s : Fin 12) (x : R4) :
    x ∈ tripleOtherLattice r s ↔
      ∃ q : Z4, IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ q ≠ rootAt s ∧
        latticeVec q = x := by
  constructor
  · rintro ⟨hpr, ⟨z,hz,he⟩⟩
    obtain ⟨q,hq,hq0,hqr,heq⟩ := (mem_pairOtherLattice_iff r x).mp hpr
    refine ⟨q,hq,hq0,hqr,?_,heq⟩
    intro hqs
    have he' : latticeVec (rootAt s) + z = latticeVec q := by
      change latticeVec (rootAt s) + z = x at he
      simpa only [heq] using he
    subst q
    have hz0 : z = 0 := by
      exact add_left_cancel (by simpa only [add_zero] using he')
    exact zero_not_mem_nonzeroLattice' (hz0 ▸ hz)
  · rintro ⟨q,hq,hq0,hqr,hqs,rfl⟩
    refine ⟨(mem_pairOtherLattice_iff r _).mpr ⟨q,hq,hq0,hqr,rfl⟩,?_⟩
    refine ⟨latticeVec (q-rootAt s),
      ⟨q-rootAt s,⟨IsA3_sub hq (rootAt_a3 s),sub_ne_zero.mpr hqs⟩,rfl⟩,?_⟩
    change latticeVec (rootAt s) + latticeVec (q-rootAt s) = latticeVec q
    rw [latticeVec_sub]
    abel

def tripleOtherCover (r s : Fin 12) : Set R4 := originalTile + tripleOtherLattice r s

theorem tripleOtherCover_isClosed (r s : Fin 12) :
    IsClosed (tripleOtherCover r s) :=
  (tripleOtherLattice_isClosed r s).add_left_of_isCompact originalTile_isCompact

theorem mem_tripleOtherCover_iff (r s : Fin 12) (x : R4) :
    x ∈ tripleOtherCover r s ↔
      ∃ q : Z4, IsA3 q ∧ q ≠ 0 ∧ q ≠ rootAt r ∧ q ≠ rootAt s ∧
        x ∈ translatedTile q := by
  constructor
  · rintro ⟨z,hz,l,hl,rfl⟩
    obtain ⟨q,hq,hq0,hqr,hqs,rfl⟩ := (mem_tripleOtherLattice_iff r s l).mp hl
    refine ⟨q,hq,hq0,hqr,hqs,?_⟩
    change z + latticeVec q - latticeVec q ∈ originalTile
    rwa [add_sub_cancel_right]
  · rintro ⟨q,hq,hq0,hqr,hqs,hx⟩
    exact ⟨x-latticeVec q,hx,latticeVec q,
      (mem_tripleOtherLattice_iff r s _).mpr ⟨q,hq,hq0,hqr,hqs,rfl⟩,
      sub_add_cancel x _⟩

def tripleExclusiveRegion (r s : Fin 12) : Set stablePlane :=
  (Subtype.val ⁻¹' tripleOtherCover r s)ᶜ

theorem tripleExclusiveRegion_isOpen (r s : Fin 12) :
    IsOpen (tripleExclusiveRegion r s) :=
  ((tripleOtherCover_isClosed r s).preimage continuous_subtype_val).isOpen_compl

theorem tripleExclusiveRegion_subset_three (r s : Fin 12) :
    tripleExclusiveRegion r s ⊆
      planeTranslate 0 ∪ (planeTranslate (rootAt r) ∪ planeTranslate (rootAt s)) := by
  intro x hx
  obtain ⟨q,hq,hqmem⟩ := original_lattice_cover (x : R4) x.property
  by_cases hq0 : q = 0
  · subst q
    exact Or.inl hqmem
  by_cases hqr : q = rootAt r
  · subst q
    exact Or.inr (Or.inl hqmem)
  by_cases hqs : q = rootAt s
  · subst q
    exact Or.inr (Or.inr hqmem)
  exact (hx ((mem_tripleOtherCover_iff r s (x : R4)).mpr
    ⟨q,hq,hq0,hqr,hqs,hqmem⟩)).elim

def rootArcStablePoint (i : Fin 24) (t : ReversingZipper.Interval) : stablePlane :=
  ⟨(rootArcHomeomorph i t : R4),
    originalTile_subset_plane (by
      simpa only [translatedTile_zero] using
        (rootArcHomeomorph i t).property 0 (rootFamily_zero _))⟩

@[simp] theorem rootArcStablePoint_val (i : Fin 24) (t : ReversingZipper.Interval) :
    (rootArcStablePoint i t : R4) = (rootArcHomeomorph i t : R4) := rfl

private theorem rootArc_mem_tripleExclusiveRegion
    (r s : Fin 12) (a : Fin 24)
    (hfamily : ∀ q : Z4, q ∈ rootFamily (rootArcFamily a) ↔
      q = 0 ∨ q = rootAt r ∨ q = rootAt s)
    (t : ReversingZipper.Interval)
    (hno : ∀ q : Z4, IsA3 q → q ≠ 0 →
      q ∉ rootFamily (rootArcFamily a) →
      (rootArcHomeomorph a t : R4) ∉ translatedTile q) :
    rootArcStablePoint a t ∈ tripleExclusiveRegion r s := by
  intro hh
  obtain ⟨q,hq,hq0,hqr,hqs,hxq⟩ :=
    (mem_tripleOtherCover_iff r s (rootArcStablePoint a t : R4)).mp hh
  have hnot : q ∉ rootFamily (rootArcFamily a) := by
    intro hmem
    rcases (hfamily q).mp hmem with hzero | hrq | hsq
    · exact hq0 hzero
    · exact hqr hrq
    · exact hqs hsq
  exact hno q hq hq0 hnot hxq

private theorem rootFamily15_mem (q : Z4) :
    q ∈ rootFamily (rootArcFamily 15) ↔
      q = 0 ∨ q = rootAt 5 ∨ q = rootAt 10 := by
  simp [rootFamily, rootArcFamily]

private theorem rootFamily21_mem (q : Z4) :
    q ∈ rootFamily (rootArcFamily 21) ↔
      q = 0 ∨ q = rootAt 9 ∨ q = rootAt 10 := by
  simp [rootFamily, rootArcFamily]

private theorem rootFamily22_mem (q : Z4) :
    q ∈ rootFamily (rootArcFamily 22) ↔
      q = 0 ∨ q = rootAt 9 ∨ q = rootAt 11 := by
  simp [rootFamily, rootArcFamily]

private theorem rootFamily23_mem (q : Z4) :
    q ∈ rootFamily (rootArcFamily 23) ↔
      q = 0 ∨ q = rootAt 10 ∨ q = rootAt 11 := by
  simp [rootFamily, rootArcFamily]

/- Direct neighbourhood wrappers for the four actual arcs.  The carrier is
 literal and the three-tile containment is inherited from the closed cover. -/
theorem actual_arc15_triple_neighborhood
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    ∃ N : Set stablePlane, IsOpen N ∧
      rootArcStablePoint 15 t ∈ N ∧
      N ⊆ planeTranslate 0 ∪ (planeTranslate (rootAt 5) ∪ planeTranslate (rootAt 10)) := by
  refine ⟨tripleExclusiveRegion 5 10, tripleExclusiveRegion_isOpen 5 10, ?_,
    tripleExclusiveRegion_subset_three 5 10⟩
  apply rootArc_mem_tripleExclusiveRegion 5 10 15 rootFamily15_mem t
  intro q hq hq0 hnot
  exact actual_arc15_no_other_tile ht0 ht1 q hq hq0 hnot

theorem actual_arc21_triple_neighborhood
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    ∃ N : Set stablePlane, IsOpen N ∧
      rootArcStablePoint 21 t ∈ N ∧
      N ⊆ planeTranslate 0 ∪ (planeTranslate (rootAt 9) ∪ planeTranslate (rootAt 10)) := by
  refine ⟨tripleExclusiveRegion 9 10, tripleExclusiveRegion_isOpen 9 10, ?_,
    tripleExclusiveRegion_subset_three 9 10⟩
  apply rootArc_mem_tripleExclusiveRegion 9 10 21 rootFamily21_mem t
  intro q hq hq0 hnot
  exact actual_arc21_no_other_tile ht0 ht1 q hq hq0 hnot

theorem actual_arc22_triple_neighborhood
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    ∃ N : Set stablePlane, IsOpen N ∧
      rootArcStablePoint 22 t ∈ N ∧
      N ⊆ planeTranslate 0 ∪ (planeTranslate (rootAt 9) ∪ planeTranslate (rootAt 11)) := by
  refine ⟨tripleExclusiveRegion 9 11, tripleExclusiveRegion_isOpen 9 11, ?_,
    tripleExclusiveRegion_subset_three 9 11⟩
  apply rootArc_mem_tripleExclusiveRegion 9 11 22 rootFamily22_mem t
  intro q hq hq0 hnot
  exact actual_arc22_no_other_tile ht0 ht1 q hq hq0 hnot

theorem actual_arc23_triple_neighborhood
    {t : ReversingZipper.Interval} (ht0 : t ≠ leftEnd) (ht1 : t ≠ rightEnd) :
    ∃ N : Set stablePlane, IsOpen N ∧
      rootArcStablePoint 23 t ∈ N ∧
      N ⊆ planeTranslate 0 ∪ (planeTranslate (rootAt 10) ∪ planeTranslate (rootAt 11)) := by
  refine ⟨tripleExclusiveRegion 10 11, tripleExclusiveRegion_isOpen 10 11, ?_,
    tripleExclusiveRegion_subset_three 10 11⟩
  apply rootArc_mem_tripleExclusiveRegion 10 11 23 rootFamily23_mem t
  intro q hq hq0 hnot
  exact actual_arc23_no_other_tile ht0 ht1 q hq hq0 hnot

end RauzyN4.R148ActualRootArcExclusiveNeighborhoods
