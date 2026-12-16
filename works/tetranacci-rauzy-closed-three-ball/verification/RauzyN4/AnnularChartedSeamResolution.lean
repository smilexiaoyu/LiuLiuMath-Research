import RauzyN4.AnnularCrossSeamReading
import RauzyN4.AnnularChartedNormalGerms
import RauzyN4.AnnularNormalLocalInjectivity

/-!
Explicit relative chord resolution in the actual charted manifold.
The double locus, fiber bound and erased finite branch family are
computed from the old map; no repaired properties are assumptions.
-/

noncomputable section
open Set Topology Classical
open scoped Manifold
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCrossSeamReading.ChartedReading

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)
local notation "Model" => (ℝ × ℝ) × ℝ

variable {M : Type u} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {P : Set Plane} {G : Plane → M} {chart : Model → M}

def source (R : ChartedReading P G chart) : Set Plane := R.sourcePos ∪ R.sourceNeg

def resolved (R : ChartedReading P G chart) : Plane → M :=
  R.source.piecewise (chart ∘ crossSeamResolve ∘ R.coord) G

theorem source_eq_preimage (R : ChartedReading P G chart) :
    R.source = P ∩ G ⁻¹' (chart '' spliceCylinder) := R.source_eq

theorem source_subset (R : ChartedReading P G chart) : R.source ⊆ P := by
  rw [R.source_eq_preimage]
  exact inter_subset_left

theorem source_union_face (R : ChartedReading P G chart) : R.source ∪ R.face = P := R.union_eq

theorem face_subset (R : ChartedReading P G chart) : R.face ⊆ P := by
  exact subset_union_right.trans R.source_union_face.subset

theorem pos_polyhedron (R : ChartedReading P G chart) : IsPolyhedron R.sourcePos := by
  have h := R.pos.symm
  rw [← h.image_eq]
  exact isPLBall_bentSheetPos.isPolyhedron.image_of_isPiecewiseAffineOn
    h.isPiecewiseAffineOn h.bijOn.injOn

theorem neg_polyhedron (R : ChartedReading P G chart) : IsPolyhedron R.sourceNeg := by
  have h := R.neg.symm
  rw [← h.image_eq]
  exact isPLBall_bentSheetNeg.isPolyhedron.image_of_isPiecewiseAffineOn
    h.isPiecewiseAffineOn h.bijOn.injOn

theorem source_polyhedron (R : ChartedReading P G chart) : IsPolyhedron R.source :=
  R.pos_polyhedron.union R.neg_polyhedron

theorem bijOn_coord (R : ChartedReading P G chart) : BijOn R.coord R.source bentSource := by
  refine ⟨?_, ?_, ?_⟩
  · rintro x (hx | hx)
    · exact mem_bentSource.mpr (Or.inl ⟨R.sign_pos x hx, R.pos.bijOn.mapsTo hx⟩)
    · exact mem_bentSource.mpr (Or.inr ⟨R.sign_neg x hx, R.neg.bijOn.mapsTo hx⟩)
  · rintro x (hx | hx) y (hy | hy) hxy
    · exact R.pos.bijOn.injOn hx hy (congrArg Prod.snd hxy)
    · have hb : true = false := (R.sign_pos x hx).symm.trans
        ((congrArg Prod.fst hxy).trans (R.sign_neg y hy))
      cases hb
    · have hb : false = true := (R.sign_neg x hx).symm.trans
        ((congrArg Prod.fst hxy).trans (R.sign_pos y hy))
      cases hb
    · exact R.neg.bijOn.injOn hx hy (congrArg Prod.snd hxy)
  · intro q hq
    rcases mem_bentSource.mp hq with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · obtain ⟨x, hx, hcx⟩ := R.pos.bijOn.surjOn hs
      exact ⟨x, Or.inl hx, Prod.ext ((R.sign_pos x hx).trans hb.symm) hcx⟩
    · obtain ⟨x, hx, hcx⟩ := R.neg.bijOn.surjOn hs
      exact ⟨x, Or.inr hx, Prod.ext ((R.sign_neg x hx).trans hb.symm) hcx⟩

theorem mapsTo_model (R : ChartedReading P G chart) :
    MapsTo (crossSeamResolve ∘ R.coord) R.source spliceCylinder := by
  intro x hx
  apply spliceFigure_subset_spliceCylinder
  rw [← image_crossSeamResolve]
  exact ⟨R.coord x, R.bijOn_coord.mapsTo hx, rfl⟩

theorem model_piecewiseAffine (R : ChartedReading P G chart) :
    IsPiecewiseAffineOn (crossSeamResolve ∘ R.coord) R.source := by
  have hp : IsPiecewiseAffineOn (crossSeamResolve ∘ R.coord) R.sourcePos := by
    have h := (isPLHomeomorphOn_crossSeamResolvePos.isPiecewiseAffineOn.comp
      R.pos.isPiecewiseAffineOn).mono_of_isPolyhedron R.pos_polyhedron
      (fun x hx => ⟨hx, R.pos.bijOn.mapsTo hx⟩)
    exact h.congr (fun x hx => crossSeamResolve_eq_pos (R.sign_pos x hx))
  have hn : IsPiecewiseAffineOn (crossSeamResolve ∘ R.coord) R.sourceNeg := by
    have h := (isPLHomeomorphOn_crossSeamResolveNeg.isPiecewiseAffineOn.comp
      R.neg.isPiecewiseAffineOn).mono_of_isPolyhedron R.neg_polyhedron
      (fun x hx => ⟨hx, R.neg.bijOn.mapsTo hx⟩)
    exact h.congr (fun x hx => crossSeamResolve_eq_neg (R.sign_neg x hx))
  exact hp.union_of_isClosed hn R.pos_polyhedron.isClosed R.neg_polyhedron.isClosed

theorem apply_of_mem (R : ChartedReading P G chart) {x : Plane} (hx : x ∈ R.source) :
    R.resolved x = chart (crossSeamResolve (R.coord x)) :=
  Set.piecewise_eq_of_mem _ _ _ hx

theorem apply_of_notMem (R : ChartedReading P G chart) {x : Plane} (hx : x ∉ R.source) :
    R.resolved x = G x := Set.piecewise_eq_of_notMem _ _ _ hx

theorem eqOn_overlap (R : ChartedReading P G chart) :
    EqOn (chart ∘ crossSeamResolve ∘ R.coord) G (R.source ∩ R.face) := by
  intro x hx
  have hlat := R.overlap_lateral x hx
  have hq := R.bijOn_coord.mapsTo hx.1
  have hfix : crossSeamResolve (R.coord x) = (R.coord x).2 := by
    rcases mem_bentSource.mp hq with ⟨hb, hs⟩ | ⟨hb, hs⟩
    · rw [crossSeamResolve_eq_pos hb]
      exact crossSeamResolvePos_eqOn_lateral ⟨hs, hlat⟩
    · rw [crossSeamResolve_eq_neg hb]
      exact crossSeamResolveNeg_eqOn_lateral ⟨hs, hlat⟩
  change chart (crossSeamResolve (R.coord x)) = G x
  rw [hfix, R.reglued_eq hx.1]
  rfl

theorem isPLOn_resolved (R : ChartedReading P G chart)
    (hG : IsPLOn 2 3 G P) (C : PLSeamTubeChart M chart) :
    IsPLOn 2 3 R.resolved P := by
  have hlocal : IsPLOn 2 3 (chart ∘ crossSeamResolve ∘ R.coord) R.source :=
    C.isPLOn_comp R.model_piecewiseAffine R.mapsTo_model
  have h := hlocal.piecewise_of_isClosed
    (hG.mono_of_isPolyhedron R.face_polyhedron R.face_subset)
    R.source_polyhedron.isClosed R.face_polyhedron.isClosed R.eqOn_overlap
  rw [R.source_union_face] at h
  exact h

theorem mapsTo_resolved_source (R : ChartedReading P G chart) :
    MapsTo R.resolved R.source (chart '' spliceCylinder) := by
  intro x hx
  exact ⟨crossSeamResolve (R.coord x), R.mapsTo_model hx, (R.apply_of_mem hx).symm⟩

theorem notMem_tube_of_notMem_source (R : ChartedReading P G chart) {x : Plane}
    (hx : x ∈ P) (hxs : x ∉ R.source) : R.resolved x ∉ chart '' spliceCylinder := by
  rw [R.apply_of_notMem hxs]
  exact fun h => hxs (R.source_eq_preimage.symm.subset ⟨hx, h⟩)

theorem injOn_resolved_source (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder) :
    InjOn R.resolved R.source := by
  intro x hx y hy hxy
  rw [R.apply_of_mem hx, R.apply_of_mem hy] at hxy
  exact R.bijOn_coord.injOn hx hy (injOn_crossSeamResolve
    (R.bijOn_coord.mapsTo hx) (R.bijOn_coord.mapsTo hy)
    (hc (R.mapsTo_model hx) (R.mapsTo_model hy) hxy))

/-- Every double point in the closed tube is eliminated; every
double point outside it is retained with its original fiber. -/
theorem doublePointSet_eq (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder) :
    doublePointSet R.resolved P = doublePointSet G P \ chart '' spliceCylinder := by
  apply Subset.antisymm
  · rintro y ⟨x, hx, z, hz, hxz, hxy, hzy⟩
    by_cases hxs : x ∈ R.source
    · by_cases hzs : z ∈ R.source
      · exact (hxz (R.injOn_resolved_source hc hxs hzs (hxy.trans hzy.symm))).elim
      · exact (R.notMem_tube_of_notMem_source hz hzs
          ((hxy.trans hzy.symm) ▸ R.mapsTo_resolved_source hxs)).elim
    · by_cases hzs : z ∈ R.source
      · exact (R.notMem_tube_of_notMem_source hx hxs
          ((hzy.trans hxy.symm) ▸ R.mapsTo_resolved_source hzs)).elim
      · refine ⟨⟨x, hx, z, hz, hxz, ?_, ?_⟩, ?_⟩
        · exact (R.apply_of_notMem hxs).symm.trans hxy
        · exact (R.apply_of_notMem hzs).symm.trans hzy
        · exact fun h => R.notMem_tube_of_notMem_source hx hxs (hxy.symm ▸ h)
  · rintro y ⟨⟨x, hx, z, hz, hxz, hxy, hzy⟩, hy⟩
    have hxs : x ∉ R.source := fun h =>
      hy (hxy ▸ (R.source_eq_preimage.subset h).2)
    have hzs : z ∉ R.source := fun h =>
      hy (hzy ▸ (R.source_eq_preimage.subset h).2)
    exact ⟨x, hx, z, hz, hxz,
      (R.apply_of_notMem hxs).trans hxy, (R.apply_of_notMem hzs).trans hzy⟩

theorem fiber_le_two (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder)
    (hG : ∀ y, (P ∩ G ⁻¹' {y}).encard ≤ 2) :
    ∀ y, (P ∩ R.resolved ⁻¹' {y}).encard ≤ 2 := by
  intro y
  by_cases hy : y ∈ chart '' spliceCylinder
  · refine le_trans (Set.encard_le_one_iff.mpr ?_) (by norm_num)
    intro a b ha hb
    have hay : R.resolved a = y := ha.2
    have hby : R.resolved b = y := hb.2
    have has : a ∈ R.source := by
      by_contra h
      exact R.notMem_tube_of_notMem_source ha.1 h (hay.symm ▸ hy)
    have hbs : b ∈ R.source := by
      by_contra h
      exact R.notMem_tube_of_notMem_source hb.1 h (hby.symm ▸ hy)
    exact R.injOn_resolved_source hc has hbs (hay.trans hby.symm)
  · refine le_trans (Set.encard_le_encard ?_) (hG y)
    rintro x ⟨hx, hxy⟩
    have hxs : x ∉ R.source := fun h => hy (hxy ▸ R.mapsTo_resolved_source h)
    exact ⟨hx, (R.apply_of_notMem hxs).symm.trans hxy⟩

theorem eqOn_fixed_region (R : ChartedReading P G chart) {K : Set Plane} (hKP : K ⊆ P)
    (hK : Disjoint (G '' K) (chart '' spliceCylinder)) : EqOn R.resolved G K := by
  intro x hx
  apply R.apply_of_notMem
  intro hxs
  exact disjoint_left.mp hK ⟨x, hx, rfl⟩ (R.source_eq_preimage.subset hxs).2

theorem image_subset (R : ChartedReading P G chart) :
    R.resolved '' P ⊆ G '' P ∪ chart '' spliceCylinder := by
  rintro y ⟨x, hx, rfl⟩
  by_cases hxs : x ∈ R.source
  · exact Or.inr (R.mapsTo_resolved_source hxs)
  · exact Or.inl ⟨x, hx, (R.apply_of_notMem hxs).symm⟩

/-- Intrinsic relative boundary is retained by preservation of the
tube height, without using the ambient frontier of the source. -/
theorem proper (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder)
    {BdP : Set Plane} {Bd : Set M} (hold : P ∩ G ⁻¹' Bd = BdP)
    (hends : ∀ x ∈ R.source, x ∈ BdP ↔ (R.coord x).2.2 = 0 ∨ (R.coord x).2.2 = 1)
    (htube : chart '' spliceCylinder ∩ Bd = chart '' spliceEndDisks) :
    P ∩ R.resolved ⁻¹' Bd = BdP := by
  have hmem (x : Plane) (hx : x ∈ R.source) : R.resolved x ∈ Bd ↔ x ∈ BdP := by
    constructor
    · intro hbd
      obtain ⟨q, hq, hqx⟩ := htube.subset ⟨R.mapsTo_resolved_source hx, hbd⟩
      have heq : crossSeamResolve (R.coord x) = q :=
        hc (R.mapsTo_model hx) (spliceEndDisks_subset_spliceCylinder hq)
          ((R.apply_of_mem hx).symm.trans hqx.symm)
      have hsnd : (R.coord x).2.2 = q.2 := by rw [← crossSeamResolve_snd, heq]
      apply (hends x hx).mpr
      rcases hq.2 with hq | hq
      · exact Or.inl (hsnd.trans hq)
      · exact Or.inr (hsnd.trans (mem_singleton_iff.mp hq))
    · intro hb
      apply (htube.symm.subset ?_).2
      exact ⟨crossSeamResolve (R.coord x),
        crossSeamResolve_mem_spliceEndDisks (R.bijOn_coord.mapsTo hx) ((hends x hx).mp hb),
        (R.apply_of_mem hx).symm⟩
  ext x
  constructor
  · rintro ⟨hx, hbd⟩
    by_cases hxs : x ∈ R.source
    · exact (hmem x hxs).mp hbd
    · apply hold.subset
      refine ⟨hx, ?_⟩
      change G x ∈ Bd
      rw [← R.apply_of_notMem hxs]
      exact hbd
  · intro hx
    have hxP := (hold.symm.subset hx).1
    refine ⟨hxP, ?_⟩
    by_cases hxs : x ∈ R.source
    · exact (hmem x hxs).mpr hx
    · change R.resolved x ∈ Bd
      rw [R.apply_of_notMem hxs]
      exact (hold.symm.subset hx).2

/-- The surviving family is the internally chosen `univ.erase c`.
There is no assumption about the new double locus or new count. -/
theorem finite_branch_descent (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder)
    {ι : Type*} [Fintype ι] (D : ι → Set M)
    (hcover : doublePointSet G P = ⋃ i, D i)
    (hdisjoint : Pairwise (fun i j => Disjoint (D i) (D j))) (c : ι)
    (hselected : doublePointSet G P ∩ chart '' spliceCylinder = D c) :
    ∃ J : Finset ι, c ∉ J ∧ J.card < Fintype.card ι ∧
      doublePointSet R.resolved P = ⋃ i ∈ J, D i := by
  let J : Finset ι := Finset.univ.erase c
  have hcJ : c ∉ J := by
    intro hmem
    exact (Finset.mem_erase.mp hmem).1 rfl
  have hstrict : J ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ J, ?_⟩
    intro heq
    exact hcJ (heq.symm ▸ Finset.mem_univ c)
  refine ⟨J, hcJ, by simpa using Finset.card_lt_card hstrict, ?_⟩
  rw [R.doublePointSet_eq hc]
  ext y
  constructor
  · rintro ⟨hy, hyout⟩
    obtain ⟨i, hiy⟩ := mem_iUnion.mp (hcover.subset hy)
    have hic : i ≠ c := by
      intro hi
      subst i
      exact hyout (hselected.symm.subset hiy).2
    exact mem_iUnion₂.mpr ⟨i, Finset.mem_erase.mpr ⟨hic, Finset.mem_univ i⟩, hiy⟩
  · intro hy
    obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.mp hy
    have hyold := hcover.symm.subset (mem_iUnion.mpr ⟨i, hiy⟩)
    refine ⟨hyold, ?_⟩
    intro hytube
    exact disjoint_left.mp (hdisjoint (Finset.mem_erase.mp hi).1) hiy
      (hselected.subset ⟨hyold, hytube⟩)


theorem fiber_eq_of_outside (R : ChartedReading P G chart) {y : M}
    (hy : y ∉ chart '' spliceCylinder) :
    P ∩ R.resolved ⁻¹' {y} = P ∩ G ⁻¹' {y} := by
  ext x
  constructor
  · rintro ⟨hx, hxy⟩
    have hxs : x ∉ R.source := fun h => hy (hxy ▸ R.mapsTo_resolved_source h)
    exact ⟨hx, (R.apply_of_notMem hxs).symm.trans hxy⟩
  · rintro ⟨hx, hxy⟩
    have hxs : x ∉ R.source := fun h => hy (hxy ▸ (R.source_eq_preimage.subset h).2)
    exact ⟨hx, (R.apply_of_notMem hxs).trans hxy⟩

theorem normal_crossings [T2Space M] (R : ChartedReading P G chart)
    (hc : InjOn chart spliceCylinder) (hcc : ContinuousOn chart spliceCylinder)
    (hG : IsPLOn 2 3 G P) (C : PLSeamTubeChart M chart) {Bd : Set M}
    (hnormal : ∀ y ∈ doublePointSet G P, y ∉ chart '' spliceCylinder →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (P ∩ G ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y)) :
    ∀ y ∈ doublePointSet R.resolved P,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ R.resolved) (P ∩ R.resolved ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y) := by
  intro y hy
  have hy' := (R.doublePointSet_eq hc).subset hy
  have htube : IsClosed (chart '' spliceCylinder) :=
    (isPLBall_spliceCylinder.isPolyhedron.isCompact.image_of_continuousOn hcc).isClosed
  have hfib : ∀ᶠ z in 𝓝 y, P ∩ G ⁻¹' {z} = P ∩ R.resolved ⁻¹' {z} := by
    filter_upwards [htube.isOpen_compl.mem_nhds hy'.2] with z hz
    exact (R.fiber_eq_of_outside hz).symm
  exact RauzyN4.AnnularChartedNormalGerms.normal_of_eventually_eq_fiber
    (fun x hx => (R.isPLOn_resolved hG C x hx).continuousWithinAt)
    hfib (hnormal y hy'.1 hy'.2)

theorem proper_frontier (R : ChartedReading P G chart) (hc : InjOn chart spliceCylinder)
    {Bd : Set M} (hold : P ∩ G ⁻¹' Bd = frontier P)
    (htube : chart '' spliceCylinder ∩ Bd = chart '' spliceEndDisks) :
    P ∩ R.resolved ⁻¹' Bd = frontier P :=
  R.proper hc hold R.boundary_iff_end htube

/-- A specified portion of the actual source boundary remains in
the original common wall when the real end disks lie in its buffer. -/
theorem mapsTo_boundary_buffer (R : ChartedReading P G chart)
    {K : Set Plane} {B : Set M} (hK : K ⊆ frontier P)
    (hOld : MapsTo G K B) (hEnds : chart '' spliceEndDisks ⊆ B) :
    MapsTo R.resolved K B := by
  intro x hx
  by_cases hxs : x ∈ R.source
  · apply hEnds
    exact ⟨crossSeamResolve (R.coord x),
      crossSeamResolve_mem_spliceEndDisks (R.bijOn_coord.mapsTo hxs)
        ((R.boundary_iff_end x hxs).mp (hK hx)), (R.apply_of_mem hxs).symm⟩
  · rw [R.apply_of_notMem hxs]
    exact hOld hx

/-- The same actual boundary buffer remains a relative neighborhood
of every new boundary value, so the next deletion may use it again. -/
theorem boundary_buffer_neighborhood (R : ChartedReading P G chart)
    {B Bd : Set M}
    (hOld : ∀ z ∈ G '' frontier P, B ∈ 𝓝[Bd] z)
    (hEnds : ∀ z ∈ chart '' spliceEndDisks, B ∈ 𝓝[Bd] z) :
    ∀ z ∈ R.resolved '' frontier P, B ∈ 𝓝[Bd] z := by
  rintro z ⟨x, hx, rfl⟩
  by_cases hxs : x ∈ R.source
  · apply hEnds
    exact ⟨crossSeamResolve (R.coord x),
      crossSeamResolve_mem_spliceEndDisks (R.bijOn_coord.mapsTo hxs)
        ((R.boundary_iff_end x hxs).mp hx), (R.apply_of_mem hxs).symm⟩
  · rw [R.apply_of_notMem hxs]
    exact hOld (G x) ⟨x, hx, rfl⟩

theorem protected_fiber (R : ChartedReading P G chart)
    {K : Set Plane} (hKP : K ⊆ P)
    (hAvoid : Disjoint (G '' K) (chart '' spliceCylinder))
    (hclean : ∀ x ∈ K, P ∩ G ⁻¹' {G x} = {x}) :
    ∀ x ∈ K, R.resolved x = G x ∧ P ∩ R.resolved ⁻¹' {R.resolved x} = {x} := by
  intro x hx
  have hy : G x ∉ chart '' spliceCylinder :=
    fun h => Set.disjoint_left.mp hAvoid ⟨x, hx, rfl⟩ h
  have hfix := R.eqOn_fixed_region hKP hAvoid hx
  refine ⟨hfix, ?_⟩
  rw [hfix, R.fiber_eq_of_outside hy]
  exact hclean x hx

private theorem locallyInjective_of_charted_normal
    {f : Plane → M} {Bd : Set M} (hf : ContinuousOn f P)
    (hclosed : IsClosed (doublePointSet f P))
    (hnormal : ∀ y ∈ doublePointSet f P,
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ f) (P ∩ f ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y)) :
    IsLocallyInjective (P.domRestrict f) := by
  have hlocal : ∀ x ∈ P, ∃ V ∈ 𝓝[P] x, InjOn f V := by
    intro x hx
    by_cases hdouble : f x ∈ doublePointSet f P
    · obtain ⟨e, he, hxe, hcross⟩ := hnormal (f x) hdouble
      obtain ⟨V, hV, hinj⟩ :=
        RauzyN4.AnnularNormalLocalInjectivity.injective_neighborhood_of_normal_crossing
          (show x ∈ P ∩ f ⁻¹' e.source from ⟨hx, hxe⟩) hcross
      obtain ⟨O, hO, hxO, hOV⟩ := mem_nhdsWithin.mp hV
      have hpre : f ⁻¹' e.source ∈ 𝓝[P] x := hf x hx (e.open_source.mem_nhds hxe)
      refine ⟨O ∩ (P ∩ f ⁻¹' e.source),
        Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO))
          (Filter.inter_mem self_mem_nhdsWithin hpre), ?_⟩
      intro a ha b hb hab
      exact hinj (hOV ha) (hOV hb) (congrArg e hab)
    · have hpre : f ⁻¹' (doublePointSet f P)ᶜ ∈ 𝓝[P] x :=
        hf x hx (hclosed.isOpen_compl.mem_nhds hdouble)
      refine ⟨P ∩ f ⁻¹' (doublePointSet f P)ᶜ,
        Filter.inter_mem self_mem_nhdsWithin hpre, ?_⟩
      intro a ha b hb hab
      by_contra hne
      exact ha.2 ⟨a, ha.1, b, hb.1, hne, rfl, hab.symm⟩
  rw [isLocallyInjective_iff_nhds]
  intro x
  obtain ⟨V, hV, hinj⟩ := hlocal x x.2
  refine ⟨((↑) : P → Plane) ⁻¹' V, preimage_coe_mem_nhds_subtype.mpr hV, ?_⟩
  intro a ha b hb hab
  exact Subtype.ext (hinj ha hb hab)

theorem resolved_locallyInjective [T2Space M] (R : ChartedReading P G chart)
    (hc : InjOn chart spliceCylinder) (hcc : ContinuousOn chart spliceCylinder)
    (hG : IsPLOn 2 3 G P) (C : PLSeamTubeChart M chart) {Bd : Set M}
    (hnormal : ∀ y ∈ doublePointSet G P, y ∉ chart '' spliceCylinder →
      ∃ e ∈ atlas (EuclideanSpace ℝ (Fin 3)) M, y ∈ e.source ∧
        HasPLNormalDoubleCrossingAt (e ∘ G) (P ∩ G ⁻¹' e.source)
          (e '' (e.source ∩ Bd)) (e y))
    {ι : Type*} [Fintype ι] (Δ : ι → Set M)
    (hcover : doublePointSet G P = ⋃ i, Δ i) (hclosed : ∀ i, IsClosed (Δ i))
    (hdisjoint : Pairwise (fun i j => Disjoint (Δ i) (Δ j))) (c : ι)
    (hselected : doublePointSet G P ∩ chart '' spliceCylinder = Δ c) :
    IsLocallyInjective (P.domRestrict R.resolved) := by
  obtain ⟨J, _, _, hJ⟩ := R.finite_branch_descent hc Δ hcover hdisjoint c hselected
  have hclosed' : IsClosed (doublePointSet R.resolved P) := by
    rw [hJ]
    exact isClosed_iUnion_of_finite (fun i =>
      isClosed_iUnion_of_finite (fun _ => hclosed i))
  exact locallyInjective_of_charted_normal
    (fun x hx => (R.isPLOn_resolved hG C x hx).continuousWithinAt)
    hclosed' (R.normal_crossings hc hcc hG C hnormal)

end RauzyN4.AnnularCrossSeamReading.ChartedReading

