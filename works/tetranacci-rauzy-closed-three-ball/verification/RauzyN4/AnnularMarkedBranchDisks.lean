import RauzyN4.AnnularLocalCrossingChart

/-!
Actual compact source sheets and marked quarter-disks of an annular
normal crossing.  Compactness is used on the actual source carrier;
the two-source-point assertion follows from its actual fiber bound.
No singular-disk package or disk filling is introduced.
-/

noncomputable section
open Set Topology Classical Filter Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularMarkedBranchDisks

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

/-- Shrink the actual open source sheets to actual compact sheets.
The full nearby inverse image is kept inside their interiors. -/
theorem exists_compact_source_sheets
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {P C J : Set (ℝ × ℝ)} {Γ : Set M} {f : (ℝ × ℝ) → M}
    (hP : IsCompact P) (hf : ContinuousOn f P)
    {a b : ℝ × ℝ} (haP : a ∈ P) (hbP : b ∈ P) (hba : f b = f a)
    (hcard : (P ∩ f ⁻¹' {f a}).encard ≤ 2)
    {Pa Pb : Set (ℝ × ℝ)} (hPa : IsOpen Pa) (hPb : IsOpen Pb)
    (haPa : a ∈ Pa) (hbPb : b ∈ Pb) (hPP : Disjoint Pa Pb)
    (hPaP : Pa ⊆ P) (hPbP : Pb ⊆ P) (hPaC : Pa ⊆ C) (hPbC : Pb ⊆ C)
    (hinj₀ : InjOn f Pa) (hinj₁ : InjOn f Pb)
    {e : OpenPartialHomeomorph M (ℝ × ℝ × ℝ)} (hae : f a ∈ e.source)
    (hread₀ : ∀ᶠ y in 𝓝 (f a), y ∈ f '' Pa ↔ (e y).2.2 = 0)
    (hread₁ : ∀ᶠ y in 𝓝 (f a), y ∈ f '' Pb ↔ (e y).2.1 = 0)
    (hreadΓ : ∀ᶠ y in 𝓝 (f a), y ∈ Γ ↔ (e y).2 = 0)
    {ρ : (ℝ × ℝ) × ℝ → ℝ × ℝ}
    (hpos₀ : ∀ x ∈ Pa, 0 < (e (f x)).2.1 ↔
      ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s))
    (hpos₁ : ∀ x ∈ Pb, 0 < (e (f x)).2.2 ↔
      ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) :
    ∃ (A₀ A₁ : Set (ℝ × ℝ)) (U : Set M),
      IsCompact A₀ ∧ IsCompact A₁ ∧ A₀ ⊆ C ∧ A₁ ⊆ C ∧
      A₀ ⊆ P ∧ A₁ ⊆ P ∧ Disjoint A₀ A₁ ∧
      a ∈ interior A₀ ∧ b ∈ interior A₁ ∧ InjOn f A₀ ∧ InjOn f A₁ ∧
      IsOpen U ∧ f a ∈ U ∧ U ⊆ e.source ∧
      (∀ x ∈ P, f x ∈ U → x ∈ interior A₀ ∪ interior A₁) ∧
      (∀ y ∈ U, y ∈ f '' A₀ ↔ (e y).2.2 = 0) ∧
      (∀ y ∈ U, y ∈ f '' A₁ ↔ (e y).2.1 = 0) ∧
      (∀ y ∈ U, y ∈ Γ ↔ (e y).2 = 0) ∧
      (∀ x ∈ A₀, 0 < (e (f x)).2.1 ↔
        ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)) ∧
      ∀ x ∈ A₁, 0 < (e (f x)).2.2 ↔
        ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s) := by
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.mem_nhds_iff.mp (hPa.mem_nhds haPa)
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (hPb.mem_nhds hbPb)
  let A₀ := closedBall a (r₀ / 2)
  let A₁ := closedBall b (r₁ / 2)
  have hA₀sub : A₀ ⊆ Pa := (closedBall_subset_ball (half_lt_self hr₀)).trans hball₀
  have hA₁sub : A₁ ⊆ Pb := (closedBall_subset_ball (half_lt_self hr₁)).trans hball₁
  have haA : a ∈ interior A₀ :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hr₀))
  have hbA : b ∈ interior A₁ :=
    mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds _ (half_pos hr₁))
  have hab : a ≠ b := fun hab => disjoint_left.mp hPP haPa (hab ▸ hbPb)
  have hfib := fiber_eq_pair_of_encard_le_two f P haP hbP hab rfl hba hcard
  have hpoint : ∀ x ∈ P, f x = f a → x ∈ interior A₀ ∪ interior A₁ := by
    intro x hx hfx
    have hx' : x ∈ ({a, b} : Set (ℝ × ℝ)) := hfib ▸ (show x ∈ P ∩ f ⁻¹' {f a}
      from ⟨hx, hfx⟩)
    rcases hx' with rfl | rfl
    · exact Or.inl haA
    · exact Or.inr hbA
  obtain ⟨N, hN, hNpre⟩ := exists_mem_nhds_forall_mem_of_isCompact hP hf
    (isOpen_interior.union isOpen_interior) hpoint
  have hneighborhood : {y | y ∈ e.source ∧ y ∈ N ∧
      (y ∈ f '' Pa ↔ (e y).2.2 = 0) ∧ (y ∈ f '' Pb ↔ (e y).2.1 = 0) ∧
      (y ∈ Γ ↔ (e y).2 = 0)} ∈ 𝓝 (f a) := by
    filter_upwards [e.open_source.mem_nhds hae, hN, hread₀, hread₁, hreadΓ]
      with y hy hNy h₀ h₁ hΓ
    exact ⟨hy, hNy, h₀, h₁, hΓ⟩
  obtain ⟨U, hUsub, hUopen, haU⟩ := mem_nhds_iff.mp hneighborhood
  have hpre : ∀ x ∈ P, f x ∈ U → x ∈ interior A₀ ∪ interior A₁ :=
    fun x hx hxU => hNpre x hx (hUsub hxU).2.1
  have hreadA₀ : ∀ y ∈ U, y ∈ f '' A₀ ↔ y ∈ f '' Pa := by
    intro y hy
    constructor
    · exact fun h => image_mono hA₀sub h
    · rintro ⟨x, hxP, hxy⟩
      rcases hpre x (hPaP hxP) (hxy.symm ▸ hy) with hxA | hxA
      · exact ⟨x, interior_subset hxA, hxy⟩
      · exact (disjoint_left.mp hPP hxP (hA₁sub (interior_subset hxA))).elim
  have hreadA₁ : ∀ y ∈ U, y ∈ f '' A₁ ↔ y ∈ f '' Pb := by
    intro y hy
    constructor
    · exact fun h => image_mono hA₁sub h
    · rintro ⟨x, hxP, hxy⟩
      rcases hpre x (hPbP hxP) (hxy.symm ▸ hy) with hxA | hxA
      · exact (disjoint_left.mp hPP (hA₀sub (interior_subset hxA)) hxP).elim
      · exact ⟨x, interior_subset hxA, hxy⟩
  exact ⟨A₀, A₁, U, isCompact_closedBall _ _, isCompact_closedBall _ _,
    hA₀sub.trans hPaC, hA₁sub.trans hPbC, hA₀sub.trans hPaP, hA₁sub.trans hPbP,
    hPP.mono hA₀sub hA₁sub, haA, hbA, hinj₀.mono hA₀sub, hinj₁.mono hA₁sub,
    hUopen, haU, fun _ hy => (hUsub hy).1, hpre,
    fun y hy => (hreadA₀ y hy).trans (hUsub hy).2.2.1,
    fun y hy => (hreadA₁ y hy).trans (hUsub hy).2.2.2.1,
    fun _ hy => (hUsub hy).2.2.2.2,
    fun x hx => hpos₀ x (hA₀sub hx), fun x hx => hpos₁ x (hA₁sub hx)⟩

theorem mem_collarHalf_iff_height {X : Type*} {J C : Set X} {ρ : X × ℝ → X}
    (hρ : BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C)
    {a : X} (ha : a ∈ J) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) (positive : Bool) :
    ρ (a, t) ∈ collarHalf J ρ positive ↔ if positive then 0 ≤ t else t ≤ 0 := by
  constructor
  · rintro ⟨⟨b, s⟩, ⟨hb, hs⟩, heq⟩
    have hsI : s ∈ Icc (-1 : ℝ) 1 := by
      cases positive
      · exact ⟨hs.1, hs.2.trans zero_le_one⟩
      · exact ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs.1, hs.2⟩
    have hst : s = t := congrArg Prod.snd (hρ.injOn ⟨hb, hsI⟩ ⟨ha, ht⟩ heq)
    subst s
    cases positive
    · exact hs.2
    · exact hs.1
  · intro h
    refine ⟨(a, t), ⟨ha, ?_⟩, rfl⟩
    cases positive
    · exact ⟨ht.1, h⟩
    · exact ⟨h, ht.2⟩

theorem subset_collarHalf {X : Type*} {J C : Set X} {ρ : X × ℝ → X}
    (hρ : BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C)
    (hρ0 : ∀ x ∈ J, ρ (x, 0) = x) (positive : Bool) : J ⊆ collarHalf J ρ positive := by
  intro a ha
  have h := (mem_collarHalf_iff_height hρ ha (t := 0)
    (by constructor <;> norm_num) positive).mpr (by cases positive <;> exact le_rfl)
  rwa [hρ0 a ha] at h

theorem mem_collarHalf_iff_coordinate {X : Type*} {J C : Set X} {ρ : X × ℝ → X}
    (hρ : BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    {x : X} (hx : x ∈ C) {z : ℝ} (hzero : z = 0 ↔ x ∈ J)
    (hpos : 0 < z ↔ ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s))
    (positive : Bool) :
    x ∈ collarHalf J ρ positive ↔ if positive then 0 ≤ z else z ≤ 0 := by
  obtain ⟨⟨a, t⟩, ⟨ha, ht⟩, rfl⟩ := hρ.surjOn hx
  have hzeroJ : ρ (a, t) ∈ J ↔ t = 0 := by
    constructor
    · intro hJ
      have heq := hρ.injOn (show (ρ (a, t), (0 : ℝ)) ∈ J ×ˢ Icc (-1 : ℝ) 1
        from ⟨hJ, by constructor <;> norm_num⟩) ⟨ha, ht⟩ (hρ0 _ hJ)
      exact (congrArg Prod.snd heq).symm
    · rintro rfl
      rwa [hρ0 a ha]
  have hz0 : z = 0 ↔ t = 0 := hzero.trans hzeroJ
  have hzt : 0 < z ↔ 0 < t := by
    rw [hpos]
    constructor
    · rintro ⟨s, hs, w, hw, heq⟩
      have hts : t = s := congrArg Prod.snd (hρ.injOn ⟨ha, ht⟩
        ⟨hw, ⟨(by norm_num : (-1 : ℝ) ≤ 0).trans hs.1.le, hs.2⟩⟩ heq)
      exact hts.symm ▸ hs.1
    · intro htpos
      exact ⟨t, ⟨htpos, ht.2⟩, a, ha, rfl⟩
  rw [mem_collarHalf_iff_height hρ ha ht]
  cases positive
  · exact not_lt.symm.trans ((not_congr hzt).symm.trans not_lt)
  · change 0 ≤ t ↔ 0 ≤ z
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
    exact or_congr hzt.symm (by simpa only [eq_comm] using hz0.symm)

/-- The four half-planes are read from the actual original source
collar, including the shared branch at height zero. -/
theorem mem_source_quarter_iff_crossHalfPlane
    {X M : Type*} {P J C : Set X} {Γ : Set M} {f : X → M} {ρ : X × ℝ → X}
    (hρ : BijOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C) (hρ0 : ∀ x ∈ J, ρ (x, 0) = x)
    (hpre : P ∩ f ⁻¹' Γ = J)
    {A : Bool → Set X} (hAC : ∀ b, A b ⊆ C) (hAP : ∀ b, A b ⊆ P)
    {U : Set M} {e : M → ℝ × ℝ × ℝ}
    (hsheet : ∀ b y, y ∈ U →
      (y ∈ f '' A b ↔ if b then (e y).2.1 = 0 else (e y).2.2 = 0))
    (hbranch : ∀ y ∈ U, y ∈ Γ ↔ (e y).2 = 0)
    (hpos : ∀ b x, x ∈ A b →
      (0 < (if b then (e (f x)).2.2 else (e (f x)).2.1) ↔
        ∃ s ∈ Ioc (0 : ℝ) 1, ∃ w ∈ J, x = ρ (w, s)))
    (i : Fin 4) {y : M} (hy : y ∈ U) :
    y ∈ f '' (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) ↔
      crossNormalFormEquiv (e y) ∈ crossHalfPlane i := by
  let b := (fourSpokeLabel i).1
  let positive := (fourSpokeLabel i).2
  have hside : ∀ x ∈ A b, f x ∈ U →
      (x ∈ collarHalf J ρ positive ↔
        if positive then 0 ≤ (if b then (e (f x)).2.2 else (e (f x)).2.1)
        else (if b then (e (f x)).2.2 else (e (f x)).2.1) ≤ 0) := by
    intro x hx hxU
    apply mem_collarHalf_iff_coordinate hρ hρ0 (hAC b hx) ?_ (hpos b x hx) positive
    have hJiff : x ∈ J ↔ f x ∈ Γ := by
      rw [← hpre]
      exact ⟨fun h => h.2, fun h => ⟨hAP b hx, h⟩⟩
    rw [hJiff, hbranch _ hxU]
    have hother := (hsheet b (f x) hxU).mp ⟨x, hx, rfl⟩
    cases hb : b
    · simp only [hb, Bool.false_eq_true, if_false] at hother ⊢
      exact ⟨fun hz => Prod.ext hz hother, fun hz => congrArg Prod.fst hz⟩
    · simp only [hb, if_true] at hother ⊢
      exact ⟨fun hz => Prod.ext hother hz, fun hz => congrArg Prod.snd hz⟩
  rw [mem_crossHalfPlane_iff_label]
  change y ∈ f '' (A b ∩ collarHalf J ρ positive) ↔
    (if b then (e y).2.1 = 0 else (e y).2.2 = 0) ∧
    (if positive then 0 ≤ (if b then (e y).2.2 else (e y).2.1)
      else (if b then (e y).2.2 else (e y).2.1) ≤ 0)
  constructor
  · rintro ⟨x, ⟨hxA, hxH⟩, rfl⟩
    exact ⟨(hsheet b _ hy).mp ⟨x, hxA, rfl⟩, (hside x hxA hy).mp hxH⟩
  · rintro ⟨hs, hsgn⟩
    obtain ⟨x, hxA, rfl⟩ := (hsheet b _ hy).mpr hs
    exact ⟨x, ⟨hxA, (hside x hxA hy).mpr hsgn⟩, rfl⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- From the actual local normal crossing in an atlas chart, construct
all marked local data required by the finite derived-cell factory:
compact source sheets, a PL target chart, and four actual PL disks.
Every disk lies in the actual image of the original map. -/
theorem exists_marked_branch_disks
    (L : Geometry.SimplicialComplex ℝ E) [Finite L.faces]
    (hL : IsCombinatorialManifold 3 L) :
    letI := combinatorialChartedSpace L hL
    ∀ {P J C : Set (ℝ × ℝ)} {Γ : Set L.space} {f : (ℝ × ℝ) → L.space},
      IsCompact P → ContinuousOn f P →
      (∀ y, (P ∩ f ⁻¹' {y}).encard ≤ 2) →
      IsPolyhedron C → C ⊆ interior P → (∀ x ∈ J, C ∈ 𝓝 x) →
      ∀ {ρ : (ℝ × ℝ) × ℝ → ℝ × ℝ},
        IsPLHomeomorphOn ρ (J ×ˢ Icc (-1 : ℝ) 1) C →
        (∀ x ∈ J, ρ (x, 0) = x) →
        doublePointPreimage f P ∩ C = J → P ∩ f ⁻¹' Γ = J →
        Γ ⊆ doublePointSet f P →
        ∀ {y : L.space}, y ∈ Γ →
          ∀ {e₀ : OpenPartialHomeomorph L.space (EuclideanSpace ℝ (Fin 3))},
            e₀ ∈ atlas (EuclideanSpace ℝ (Fin 3)) L.space → y ∈ e₀.source →
            HasPLDoubleCrossingAt (⇑e₀ ∘ f) (P ∩ f ⁻¹' e₀.source) (e₀ y) →
            ∃ (ψ : (ℝ × ℝ) × ℝ → E) (V : Set ((ℝ × ℝ) × ℝ)) (Ω W : Set E)
              (A : Bool → Set (ℝ × ℝ)) (Q : Fin 4 → Set E)
              (q : Fin 4 → (Fin 3 → ℝ) → E),
              IsOpen V ∧ IsOpen Ω ∧ IsOpen W ∧ (y : E) ∈ W ∧ W ⊆ Ω ∧
              IsPLHomeomorphOn ψ V (L.space ∩ Ω) ∧
              (∀ p ∈ V, ψ p ∈ (Subtype.val ∘ f) '' P ↔ p ∈ crossPlanes) ∧
              (∀ p ∈ V, ψ p ∈ Subtype.val '' Γ ↔ p.1 = 0) ∧
              (∀ b, IsCompact (A b) ∧ A b ⊆ P ∧ A b ⊆ C ∧ InjOn f (A b)) ∧
              Disjoint (A false) (A true) ∧
              (∀ x ∈ P, (f x : E) ∈ W → x ∈ A false ∪ A true) ∧
              (∀ b, ∀ z ∈ Γ, (z : E) ∈ W → z ∈ f '' (A b ∩ J)) ∧
              (∀ i, IsPLHomeomorphOn (q i) (stdSimplex ℝ (Fin 3)) (Q i) ∧
                Q i ⊆ L.space ∩ (Subtype.val ∘ f) '' P) ∧
              (∀ x ∈ L.space ∩ W, ∀ i,
                x ∈ Q i ↔ Function.invFunOn ψ V x ∈ crossHalfPlane i) ∧
              (∀ x ∈ L.space ∩ W, ∀ i,
                x ∈ Q i ↔ x ∈ (Subtype.val ∘ f) ''
                  (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2)) ∧
              ∀ x ∈ L.space ∩ W, ∀ i,
                x ∈ q i '' stdSimplexBoundary 2 ↔ x ∈ Subtype.val '' Γ := by
  let _ := combinatorialChartedSpace L hL
  intro P J C Γ f hP hf hcard hCpoly hCint hCnhds ρ hρ hρ0 hclean hpre hΓD
    y hy e₀ he₀ hye hcross
  have hJC : J ⊆ C := by
    intro x hx
    have h := hρ.bijOn.mapsTo (show (x, (0 : ℝ)) ∈ J ×ˢ Icc (-1 : ℝ) 1
      from ⟨hx, by constructor <;> norm_num⟩)
    rwa [hρ0 x hx] at h
  have hi : (P ∩ f ⁻¹' e₀.source) ∩ (⇑e₀ ∘ f) ⁻¹' {e₀ y} ⊆
      interior (P ∩ f ⁻¹' e₀.source) := by
    rintro x ⟨hx, hxy⟩
    have hfx : f x = y := e₀.injOn hx.2 hye hxy
    have hxJ : x ∈ J := hpre.subset ⟨hx.1, by change f x ∈ Γ; rwa [hfx]⟩
    have hxint : x ∈ interior P := hCint (hJC hxJ)
    have hfc : ContinuousAt f x :=
      (hf x hx.1).continuousAt (mem_interior_iff_mem_nhds.mp hxint)
    exact mem_interior_iff_mem_nhds.mpr
      (Filter.inter_mem (mem_interior_iff_mem_nhds.mp hxint)
        (hfc (e₀.open_source.mem_nhds hx.2)))
  obtain ⟨a, b, Aold, Bold, haA, hbB, haf', hbf', hAP, hBP, hdisj,
    hAn, hBn, hplA, hplB, hcr, hfibnear⟩ :=
    hcross.hasPLTwoSidedDoubleCrossingAt (by simp [Module.finrank_prod]) hi
  have haf : f a = y := e₀.injOn (hAP haA).2 hye haf'
  have hbf : f b = y := e₀.injOn (hBP hbB).2 hye hbf'
  have haJ : a ∈ J := hpre.subset ⟨(hAP haA).1, by change f a ∈ Γ; rwa [haf]⟩
  have hbJ : b ∈ J := hpre.subset ⟨(hBP hbB).1, by change f b ∈ Γ; rwa [hbf]⟩
  have hba : f b = f a := hbf.trans haf.symm
  have hcr' : HasPLTwoSidedCrossingAt ((⇑e₀ ∘ f) '' Aold) ((⇑e₀ ∘ f) '' Bold)
      (e₀ (f a)) := by simpa only [haf] using hcr
  have hfibnear' : ∀ᶠ z in 𝓝 (e₀ (f a)),
      (P ∩ f ⁻¹' e₀.source) ∩ (⇑e₀ ∘ f) ⁻¹' {z} ⊆ Aold ∪ Bold := by
    simpa only [haf] using hfibnear
  obtain ⟨e, g, Pa, Pb, heq, hg, hae, hezero, hPa, hPb, haPa, hbPb, hPP,
    hPaC, hPbC, hPaP, hPbP, _, _, hinjPa, hinjPb, _, _,
    hreadPa, hreadPb, hreadΓ, hposPa, hposPb⟩ :=
    AnnularLocalCrossingChart.exists_marked_chart_of_actual_local_sheets
      hf hCpoly hCint hCnhds hρ hρ0 hclean hpre hΓD haJ hbJ hba (hAP haA).2
      haA hbB hAP hBP hdisj hAn hBn hplA hplB hcr' hfibnear'
  obtain ⟨Ω₀, hΩ₀, hΩ₀eq, hφ⟩ :=
    exists_isPLHomeomorphOn_val_symm_of_pl_transition L hL he₀ g hg
  rw [← heq] at hΩ₀eq hφ
  obtain ⟨A₀, A₁, U, hA₀, hA₁, hA₀C, hA₁C, hA₀P, hA₁P, hAA, haA₀, hbA₁,
    hinj₀, hinj₁, hU, haU, hUe, hpreU, hread₀, hread₁, hreadΓ', hpos₀, hpos₁⟩ :=
    exists_compact_source_sheets hP hf (hAP haA).1 (hBP hbB).1 hba (hcard (f a))
      hPa hPb haPa hbPb hPP hPaP hPbP hPaC hPbC hinjPa hinjPb hae
      hreadPa hreadPb hreadΓ hposPa hposPb
  obtain ⟨O, hO, hOU⟩ := isOpen_induced_iff.mp hU
  let A : Bool → Set (ℝ × ℝ) := fun b => if b then A₁ else A₀
  have hAC : ∀ b, A b ⊆ C := by intro b; cases b <;> assumption
  have hAdom : ∀ b, A b ⊆ P := by intro b; cases b <;> assumption
  let Z := e.target ∩ (fun z => (e.symm z : E)) ⁻¹' O
  have hZ : IsOpen Z :=
    hφ.isPiecewiseAffineOn.continuousOn.isOpen_inter_preimage e.open_target hO
  have hφZ : IsPLHomeomorphOn (fun z => (e.symm z : E)) Z (L.space ∩ (Ω₀ ∩ O)) := by
    simpa only [inter_assoc] using hφ.restrict_preimage_isOpen e.open_target hO
  obtain ⟨hV, hnormal⟩ := isPLHomeomorphOn_linearEquiv_image crossNormalFormEquiv hZ
  let V := crossNormalFormEquiv '' Z
  have hninv : IsPLHomeomorphOn crossNormalFormEquiv.symm V Z := by
    apply hnormal.symm.congr
    intro p hp
    apply crossNormalFormEquiv.injective
    exact (crossNormalFormEquiv.apply_symm_apply p).trans
      (hnormal.bijOn.invOn_invFunOn.2 hp).symm
  let ψ : (ℝ × ℝ) × ℝ → E := fun p => (e.symm (crossNormalFormEquiv.symm p) : E)
  have hψ : IsPLHomeomorphOn ψ V (L.space ∩ (Ω₀ ∩ O)) := hninv.trans hφZ
  have hpZ : ∀ p ∈ V, crossNormalFormEquiv.symm p ∈ Z := fun p hp => hninv.bijOn.mapsTo hp
  have hyU : ∀ p ∈ V, e.symm (crossNormalFormEquiv.symm p) ∈ U := by
    intro p hp
    rw [← hOU]
    exact (hpZ p hp).2
  have hnormalE : ∀ p ∈ V, crossNormalFormEquiv (e (e.symm (crossNormalFormEquiv.symm p))) = p := by
    intro p hp
    rw [e.right_inv (hpZ p hp).1, crossNormalFormEquiv.apply_symm_apply]
  have hF : ∀ p ∈ V, ψ p ∈ (Subtype.val ∘ f) '' P ↔ p ∈ crossPlanes := by
    intro p hp
    change (e.symm (crossNormalFormEquiv.symm p) : E) ∈ (Subtype.val ∘ f) '' P ↔ _
    rw [image_comp, Subtype.val_injective.mem_set_image]
    have hunion : ∀ z ∈ U, z ∈ f '' P ↔ z ∈ f '' A₀ ∪ f '' A₁ := by
      intro z hz
      constructor
      · rintro ⟨x, hx, rfl⟩
        rcases hpreU x hx hz with hxA | hxA
        · exact Or.inl ⟨x, interior_subset hxA, rfl⟩
        · exact Or.inr ⟨x, interior_subset hxA, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨x, hA₀P hx, rfl⟩
        · exact ⟨x, hA₁P hx, rfl⟩
    rw [hunion _ (hyU p hp), mem_union, hread₀ _ (hyU p hp), hread₁ _ (hyU p hp),
      e.right_inv (hpZ p hp).1]
    exact or_comm
  have hΓ : ∀ p ∈ V, ψ p ∈ Subtype.val '' Γ ↔ p.1 = 0 := by
    intro p hp
    change (e.symm (crossNormalFormEquiv.symm p) : E) ∈ Subtype.val '' Γ ↔ _
    rw [Subtype.val_injective.mem_set_image, hreadΓ' _ (hyU p hp), e.right_inv (hpZ p hp).1]
    rfl
  have haΩ : (f a : E) ∈ L.space ∩ (Ω₀ ∩ O) := by
    refine ⟨(f a).2, ?_, ?_⟩
    · change f a ∈ Subtype.val ⁻¹' Ω₀
      rw [hΩ₀eq]
      exact hae
    · change f a ∈ Subtype.val ⁻¹' O
      rwa [hOU]
  have haΓ : (f a : E) ∈ Subtype.val '' Γ := ⟨f a, haf.symm ▸ hy, rfl⟩
  obtain ⟨W, Q, q, hW, haW, hWΩ, hq, hQ, hread, hbd⟩ :=
    hψ.exists_crossHalfPlane_disks hV (hΩ₀.inter hO) hF hΓ haΩ haΓ
  have hWU : ∀ z : L.space, (z : E) ∈ W → z ∈ U := by
    intro z hz
    rw [← hOU]
    exact (hWΩ hz).2
  refine ⟨ψ, V, Ω₀ ∩ O, W, A, Q, q, hV, hΩ₀.inter hO, hW,
    haf ▸ haW, hWΩ, hψ, hF, hΓ, ?_, hAA, ?_, ?_,
    fun i => ⟨hq i, hQ i⟩, hread, ?_, hbd⟩
  · intro b
    cases b
    · exact ⟨hA₀, hA₀P, hA₀C, hinj₀⟩
    · exact ⟨hA₁, hA₁P, hA₁C, hinj₁⟩
  · intro x hx hxW
    exact (hpreU x hx (hWU _ hxW)).elim (fun h => Or.inl (interior_subset h))
      (fun h => Or.inr (interior_subset h))
  · intro b z hz hzW
    have hez : (e z).2 = 0 := (hreadΓ' z (hWU z hzW)).mp hz
    have hzA : z ∈ f '' A b := by
      cases b
      · exact (hread₀ z (hWU z hzW)).mpr (congrArg Prod.snd hez)
      · exact (hread₁ z (hWU z hzW)).mpr (congrArg Prod.fst hez)
    obtain ⟨x, hx, hxz⟩ := hzA
    exact ⟨x, ⟨hx, hpre.subset ⟨hAdom b hx,
      by change f x ∈ Γ; rwa [hxz]⟩⟩, hxz⟩
  · intro x hx i
    obtain ⟨p, hp, hpx⟩ := hψ.bijOn.surjOn ⟨hx.1, hWΩ hx.2⟩
    have hquarter := mem_source_quarter_iff_crossHalfPlane hρ.bijOn hρ0 hpre hAC hAdom
      (fun b z hz => by cases b <;> first | exact hread₀ z hz | exact hread₁ z hz)
      hreadΓ' (fun b z hz => by cases b <;> first | exact hpos₀ z hz | exact hpos₁ z hz)
      i (hyU p hp)
    rw [hnormalE p hp] at hquarter
    rw [hread x hx i, ← hpx, hψ.bijOn.invOn_invFunOn.1 hp]
    have himage : ψ p ∈ (Subtype.val ∘ f) ''
        (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) ↔
        e.symm (crossNormalFormEquiv.symm p) ∈ f ''
          (A (fourSpokeLabel i).1 ∩ collarHalf J ρ (fourSpokeLabel i).2) := by
      rw [image_comp, Subtype.val_injective.mem_set_image]
    exact hquarter.symm.trans himage.symm

end RauzyN4.AnnularMarkedBranchDisks
