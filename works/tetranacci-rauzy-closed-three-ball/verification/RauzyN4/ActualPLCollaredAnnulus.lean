import RauzyN4.ActualMarkedPLAnnulus
import RauzyN4.PLCylinderPasting
import RauzyN4.CollarPositivePush
import RauzyN4.RootSurfaceCollar
import RauzyN4.TerminalCollarOrientation
import Mathlib.Topology.MetricSpace.Thickening

/-!
The raw proper annular map is produced from an actual homotopy in an
actual finite Euclidean three-manifold.  Full boundary collars, a
positive inward push, relative PL approximation and the clean late
strip are all constructed here.  The two boundary loops may lie on
horizontal regions sharing boundary circles with prior cut walls.
-/

noncomputable section
open Set Topology Classical
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ActualPLCollaredAnnulus

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
local instance : DecidableEq E3 := Classical.decEq _

private theorem boundaryComplex_eq_canonical
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (d : DecidableEq E) (n : ℕ) (K : Geometry.SimplicialComplex ℝ E) :
    @boundaryComplex E _ _ d n K = @boundaryComplex E _ _ (Classical.decEq E) n K :=
  congrArg (fun d' : DecidableEq E => @boundaryComplex E _ _ d' n K)
    (Subsingleton.elim d (Classical.decEq E))

/-- Positive times move the whole same carrier into its actual interior. -/
theorem exists_positive_push
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K) :
    ∃ r : C(I × K.space, K.space), (∀ x, r (0, x) = x) ∧
      ∀ t : I, 0 < t.val → ∀ x, (r (t, x)).val ∈ interior K.space := by
  let L := boundaryComplex 3 K
  letI : Finite L.faces := (boundaryComplex_faces_finite 3 K).to_subtype
  letI : CompactSpace L.space := isCompact_iff_compactSpace.mp (isPolyhedron_space L).isCompact
  have hL : IsCombinatorialManifold 2 L := isCombinatorialManifold_boundaryComplex K hK
  obtain ⟨c⟩ := RootSurfaceCollar.exists_collar L hL (by simp [E3])
    univ isOpen_univ (subset_univ _)
  let cE : ThreeManifold.TwoSidedCollar (Subtype.val : L.space → E3) := {
    toFun := Subtype.val ∘ c.toFun
    isOpenEmbedding_toFun := isOpen_univ.isOpenEmbedding_subtypeVal.comp c.isOpenEmbedding_toFun
    zero_eq := fun s => congrArg Subtype.val (c.zero_eq s)
  }
  have hfront : frontier K.space = range (Subtype.val : L.space → E3) := by
    rw [Subtype.range_val]
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank (by simp [E3]) K hK)
  have hzero (q : L.space × ℝ) : cE.toFun q ∈ frontier K.space ↔ q.2 = 0 := by
    rw [hfront]
    constructor
    · rintro ⟨s, hs⟩
      have he := cE.isOpenEmbedding_toFun.injective ((cE.zero_eq s).trans hs)
      exact (congrArg Prod.snd he).symm
    · intro hq
      rw [show q = (q.1, 0) from Prod.ext rfl hq, cE.zero_eq]
      exact ⟨q.1, rfl⟩
  have hreg : closure (interior K.space) = K.space :=
    le_antisymm ((closure_mono interior_subset).trans (isPolyhedron_space K).isClosed.closure_subset)
      (hK.subset_closure_interior_space (by simp [E3]))
  obtain ⟨cOut, _, hside⟩ := TerminalCollarOrientation.exists_outward_collar cE hreg hzero
  exact ⟨CollarPositivePush.inwardMap cOut hfront.subset hside,
    CollarPositivePush.inwardMap_zero cOut hfront.subset hside,
    CollarPositivePush.inwardMap_positive cOut hfront.subset hside⟩

section CleanStrip

variable {F M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [MetricSpace M]

/-- Compactness upgrades the actual injective last third to a smaller
strip whose fibers are unique relative to the whole annular source. -/
theorem exists_clean_late_fibers
    {J : Set F} (hJc : IsCompact J) {f : F × ℝ → M} {Bd : Set M}
    (hf : ContinuousOn f (J ×ˢ Icc (0 : ℝ) 1))
    (hproper : (J ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' Bd = J ×ˢ ({0, 1} : Set ℝ))
    (hends : Disjoint ((fun x : F => f (x, 0)) '' J) ((fun x : F => f (x, 1)) '' J))
    (hstrip : InjOn f (J ×ˢ Icc (2 / 3 : ℝ) 1)) :
    ∃ c : ℝ, (2 / 3 : ℝ) < c ∧ c < 1 ∧
      ∀ q ∈ J ×ˢ Icc c 1, (J ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' {f q} = {q} := by
  let P : Set (F × ℝ) := J ×ˢ Icc (0 : ℝ) 1
  let Q : Set (F × ℝ) := J ×ˢ Icc (0 : ℝ) (2 / 3)
  let L : Set (F × ℝ) := J ×ˢ ({1} : Set ℝ)
  have hPc : IsCompact P := hJc.prod isCompact_Icc
  have hQc : IsCompact Q := hJc.prod isCompact_Icc
  have hLc : IsCompact L := hJc.prod isCompact_singleton
  have hQP : Q ⊆ P := fun z hz => ⟨hz.1, hz.2.1, by linarith [hz.2.2]⟩
  have hLP : L ⊆ P := by
    intro q hq
    exact ⟨hq.1, by rw [show q.2 = 1 from hq.2]; norm_num⟩
  have hAc : IsCompact (f '' Q) := hQc.image_of_continuousOn (hf.mono hQP)
  have hBc : IsCompact (f '' L) := hLc.image_of_continuousOn (hf.mono hLP)
  have hsep : f '' L ⊆ (f '' Q)ᶜ := by
    rintro y ⟨q, hq, rfl⟩ ⟨z, hz, heq⟩
    have hqt : q.2 = 1 := hq.2
    have hqbd : f q ∈ Bd := (hproper.superset ⟨hq.1, Or.inr hqt⟩).2
    have hzbd : f z ∈ Bd := heq.symm ▸ hqbd
    have hzend := hproper.subset ⟨hQP hz, hzbd⟩
    rcases hzend.2 with hz0 | hz1
    · apply disjoint_left.mp hends
        (show f q ∈ (fun x : F => f (x, 0)) '' J from
          ⟨z.1, hz.1, by
            have hzpair : (z.1, (0 : ℝ)) = z :=
              Prod.ext rfl (show (0 : ℝ) = z.2 from (show z.2 = 0 from hz0).symm)
            exact (congrArg f hzpair).trans heq⟩)
      exact ⟨q.1, hq.1, by rw [show q = (q.1, 1) from Prod.ext rfl hqt]⟩
    · linarith [hz.2.2, show z.2 = 1 from hz1]
  obtain ⟨ε, hε, hεavoid⟩ := hBc.exists_thickening_subset_open hAc.isClosed.isOpen_compl hsep
  have huc : UniformContinuousOn f P := hPc.uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
  let η : ℝ := min (δ / 2) (1 / 6)
  have hη : 0 < η := lt_min (by linarith) (by norm_num)
  have hηδ : η ≤ δ / 2 := min_le_left _ _
  have hηsix : η ≤ 1 / 6 := min_le_right _ _
  let c : ℝ := 1 - η
  have hc0 : (2 / 3 : ℝ) < c := by dsimp [c]; linarith
  have hc1 : c < 1 := by dsimp [c]; linarith
  have hclean (q : F × ℝ) (hq : q ∈ J ×ˢ Icc c 1) : f q ∉ f '' Q := by
    have hqP : q ∈ P := ⟨hq.1, by linarith [hq.2.1], hq.2.2⟩
    have htop : (q.1, (1 : ℝ)) ∈ L := ⟨hq.1, rfl⟩
    have hdist : dist q (q.1, (1 : ℝ)) < δ := by
      change dist (q.1, q.2) (q.1, (1 : ℝ)) < δ
      rw [dist_prod_same_left, Real.dist_eq, abs_of_nonpos (by linarith [hq.2.2])]
      dsimp [c] at hq
      linarith [hq.2.1]
    exact hεavoid (Metric.mem_thickening_iff.mpr
      ⟨f (q.1, 1), ⟨(q.1, 1), htop, rfl⟩, hclose q hqP (q.1, 1) (hLP htop) hdist⟩)
  refine ⟨c, hc0, hc1, ?_⟩
  intro q hq
  ext z
  constructor
  · rintro ⟨hz, hzf⟩
    have hzeq : f z = f q := hzf
    have hzlate : (2 / 3 : ℝ) ≤ z.2 := by
      by_contra hn
      exact hclean q hq ⟨z, ⟨hz.1, hz.2.1, le_of_lt (lt_of_not_ge hn)⟩, hzeq⟩
    exact mem_singleton_iff.mpr (hstrip ⟨hz.1, hzlate, hz.2.2⟩
      ⟨hq.1, le_of_lt (hc0.trans_le hq.2.1), hq.2.2⟩ hzeq)
  · intro hz
    have hzq : z = q := hz
    subst z
    exact ⟨⟨hq.1, by linarith [hq.2.1], hq.2.2⟩, rfl⟩

end CleanStrip

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The raw PL annulus, properness, and its whole-source clean late
collar are all produced from the actual homotopy and the two actual
boundary loops.  No collar or inward push is a premise. -/
theorem exists_proper_clean_map
    (K : Geometry.SimplicialComplex ℝ E3) [Finite K.faces]
    (hK : IsCombinatorialManifoldWithBoundary 3 K)
    (J : Geometry.SimplicialComplex ℝ F) [Finite J.faces]
    (e : loopCircle ≃ₜ J.space) (a b : F → E3)
    (ha : IsPiecewiseAffineOn a J.space) (hb : IsPiecewiseAffineOn b J.space)
    (haBd : MapsTo a J.space (boundaryComplex 3 K).space)
    (hbBd : MapsTo b J.space (boundaryComplex 3 K).space)
    (hbinj : InjOn b J.space) (hdis : Disjoint (a '' J.space) (b '' J.space))
    (H : C(I × J.space, K.space))
    (hH0 : ∀ x : J.space, (H (0, x)).val = a x)
    (hH1 : ∀ x : J.space, (H (1, x)).val = b x) :
    ∃ (f : F × ℝ → E3) (D : ActualMarkedPLAnnulus.Data K J f),
      (∀ x ∈ J.space, f (x, 0) = a x) ∧ (∀ x ∈ J.space, f (x, 1) = b x) := by
  obtain ⟨W, ρ, _, hWK, _, hρ, hρ0, _, hρpositive⟩ := hK.exists_collar K
  have hfront : frontier K.space = (boundaryComplex 3 K).space := by
    simpa only [boundaryComplex_eq_canonical] using
      (frontier_space_eq_boundaryComplex_space_of_finrank (by simp [E3]) K hK)
  have hρpos : MapsTo ρ ((boundaryComplex 3 K).space ×ˢ Ioc (0 : ℝ) 1)
      (interior K.space) := by
    intro q hq
    obtain ⟨hmem, hn⟩ := hρpositive hq
    apply (mem_interior_iff_notMem_frontier hmem).mpr
    exact fun hf => hn (hfront.subset hf)
  have hρK : MapsTo ρ ((boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 1) K.space :=
    fun _ hx => hWK (hρ.bijOn.mapsTo hx)
  obtain ⟨r, hr0, hrpos⟩ := exists_positive_push K hK
  obtain ⟨M, hM, hMmap, hM0, hM1⟩ :=
    PLCollaredCylinder.exists_middle_pl_map (isPolyhedron_space J) r hr0 hrpos ρ
      hρ.isPiecewiseAffineOn hρK hρ0 hρpos a b ha hb haBd hbBd H hH0 hH1
  obtain ⟨f, hf, hfK, hfint, hf0, hf1, _, hflate⟩ :=
    PLCylinderPasting.exists_unit_collared_cylinder (isPolyhedron_space J) ρ
      hρ.isPiecewiseAffineOn hρK hρ0 hρpos a b ha hb haBd hbBd M hM hMmap hM0 hM1
  have hproper : (J.space ×ˢ Icc (0 : ℝ) 1) ∩ f ⁻¹' (boundaryComplex 3 K).space =
      J.space ×ˢ ({0, 1} : Set ℝ) := by
    ext q
    constructor
    · rintro ⟨hq, hqBd⟩
      refine ⟨hq.1, ?_⟩
      by_contra hn
      have ht0 : 0 < q.2 := lt_of_le_of_ne hq.2.1 (fun ht => hn (Or.inl ht.symm))
      have ht1 : q.2 < 1 := lt_of_le_of_ne hq.2.2 (fun ht => hn (Or.inr ht))
      exact (hfront.symm.subset hqBd).2 (hfint ⟨hq.1, ht0, ht1⟩)
    · rintro ⟨hx, h0 | h1⟩
      · have hq : q = (q.1, 0) := Prod.ext rfl h0
        rw [hq]
        refine ⟨⟨hx, le_rfl, zero_le_one⟩, ?_⟩
        change f (q.1, 0) ∈ (boundaryComplex 3 K).space
        rw [hf0 q.1 hx]
        exact haBd hx
      · have hq : q = (q.1, 1) := Prod.ext rfl h1
        rw [hq]
        refine ⟨⟨hx, zero_le_one, le_rfl⟩, ?_⟩
        change f (q.1, 1) ∈ (boundaryComplex 3 K).space
        rw [hf1 q.1 hx]
        exact hbBd hx
  have hlate : InjOn (fun x : F => f (x, 1)) J.space := by
    intro x hx y hy hxy
    change f (x, 1) = f (y, 1) at hxy
    rw [hf1 x hx, hf1 y hy] at hxy
    exact hbinj hx hy hxy
  have hends : Disjoint ((fun x : F => f (x, 0)) '' J.space)
      ((fun x : F => f (x, 1)) '' J.space) := by
    have haeq : EqOn (fun x : F => f (x, 0)) a J.space := hf0
    have hbeq : EqOn (fun x : F => f (x, 1)) b J.space := hf1
    rw [haeq.image_eq, hbeq.image_eq]
    exact hdis
  have hstrip : InjOn f (J.space ×ˢ Icc (2 / 3 : ℝ) 1) := by
    have hmem (x : F × ℝ) (hx : x ∈ J.space ×ˢ Icc (2 / 3 : ℝ) 1) :
        (b x.1, 3 - 3 * x.2) ∈ (boundaryComplex 3 K).space ×ˢ Icc (0 : ℝ) 1 :=
      ⟨hbBd hx.1, by constructor <;> linarith [hx.2.1, hx.2.2]⟩
    intro x hx y hy hxy
    rw [hflate x.1 hx.1 x.2 hx.2, hflate y.1 hy.1 y.2 hy.2] at hxy
    have heq := hρ.bijOn.injOn (hmem x hx) (hmem y hy) hxy
    apply Prod.ext
    · exact hbinj hx.1 hy.1 (congrArg Prod.fst heq)
    · have ht := congrArg Prod.snd heq
      dsimp at ht
      linarith
  obtain ⟨c, hc0, hc1, hclean⟩ := exists_clean_late_fibers (isPolyhedron_space J).isCompact
    hf.continuousOn hproper hends hstrip
  exact ⟨f, {
    sourceCircle := e
    pl := hf
    mapsTo := hfK
    proper := hproper
    late_injective := hlate
    ends_disjoint := hends
    cleanLevel := c
    clean_low := hc0
    clean_high := hc1
    clean_fiber := hclean
  }, hf0, hf1⟩

end RauzyN4.ActualPLCollaredAnnulus
