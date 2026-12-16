import RauzyN4.AnnularDisjointDiskReplacement

/-!
Clean late control after an actual compactly supported annular surgery.
The new collar width is constructed internally and may be narrower than
the old one.  Whole-source fiber uniqueness follows from the proved
inclusion of double-point sets, rather than a claim that the old width
is unchanged.
-/
noncomputable section
open Set Topology Classical Filter
open scoped ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularSurgeryCleanLate
open AnnularNormalization AnnularDisjointDiskReplacement
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

universe u
local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A fixed point with a unique old fiber still has a unique fiber after
a surgery that creates no new double-point values. -/
theorem unique_fiber_of_fixed_of_doublePointSet_subset
    {X Y : Type*} {P : Set X} {f g : X → Y} {a : X} (ha : a ∈ P)
    (hfix : g a = f a) (hold : P ∩ f ⁻¹' {f a} = {a})
    (hdouble : doublePointSet g P ⊆ doublePointSet f P) :
    P ∩ g ⁻¹' {g a} = {a} := by
  apply Subset.antisymm
  · rintro x ⟨hx, hxa⟩
    by_contra hne
    have hne' : x ≠ a := hne
    have hd : g a ∈ doublePointSet g P := ⟨x, hx, a, ha, hne', hxa, rfl⟩
    have hdf : f a ∈ doublePointSet f P := hfix ▸ hdouble hd
    obtain ⟨v, hv, w, hw, hvw, hva, hwa⟩ := hdf
    have hvEq : v = a := hold.subset ⟨hv, hva⟩
    have hwEq : w = a := hold.subset ⟨hw, hwa⟩
    exact hvw (hvEq.trans hwEq.symm)
  · rintro x rfl
    exact ⟨ha, rfl⟩

/-- Pointwise properness, late-end injectivity, and disjoint end images
already imply whole-source uniqueness at each late boundary point. -/
theorem late_fiber_eq_singleton_of_proper
    {F Y : Type*} {J : Set F} {P : Set (F × ℝ)} {Bd : Set Y} {f : F × ℝ → Y}
    (hproper : P ∩ f ⁻¹' Bd = J ×ˢ ({0, 1} : Set ℝ))
    (hlate : InjOn (fun x => f (x, (1 : ℝ))) J)
    (hends : Disjoint ((fun x => f (x, (0 : ℝ))) '' J)
      ((fun x => f (x, (1 : ℝ))) '' J)) {x : F} (hx : x ∈ J) :
    P ∩ f ⁻¹' {f (x, 1)} = {(x, 1)} := by
  have hend : (x, (1 : ℝ)) ∈ J ×ˢ ({0, 1} : Set ℝ) := ⟨hx, Or.inr rfl⟩
  have hxP := (hproper.superset hend).1
  have hxBd := (hproper.superset hend).2
  apply Subset.antisymm
  · rintro q ⟨hqP, hqf⟩
    have hqf' : f (q.1, q.2) = f (x, 1) := hqf
    have hqBd : f q ∈ Bd := by rw [show f q = f (x, 1) from hqf]; exact hxBd
    have hqend := hproper.subset ⟨hqP, hqBd⟩
    rcases hqend.2 with ht | ht
    · have hearly : f (x, 1) ∈ (fun z => f (z, (0 : ℝ))) '' J :=
        ⟨q.1, hqend.1, by simpa only [show q.2 = 0 from ht] using hqf'⟩
      exact (Set.disjoint_left.mp hends hearly ⟨x, hx, rfl⟩).elim
    · have heq : q.1 = x := hlate hqend.1 hx
        (by simpa only [show q.2 = 1 from ht] using hqf')
      exact Prod.ext heq ht
  · rintro q rfl
    exact ⟨hxP, rfl⟩

/-- Every compact support contained in the source interior misses an
internally chosen final collar of an actual continuous annular parameter. -/
theorem exists_late_strip_avoiding_compact_support
    {F : Type*} [TopologicalSpace F] {J : Set F} (hJ : IsCompact J)
    {P K : Set Plane} (hK : IsCompact K) (hKP : K ⊆ interior P)
    {p : F × ℝ → Plane} (hp : ContinuousOn p (J ×ˢ Icc (0 : ℝ) 1))
    (hlate : ∀ z ∈ J, p (z, 1) ∈ frontier P)
    {κ : ℝ} (hκ : κ < 1) :
    ∃ c : ℝ, κ < c ∧ 0 ≤ c ∧ c < 1 ∧ ∀ q ∈ J ×ˢ Icc c 1, p q ∉ K := by
  let f : F × ℝ → Plane := fun q =>
    p (q.1, (Set.projIcc 0 1 zero_le_one (1 + q.2) : ℝ))
  have hclip : Continuous (fun t : ℝ => (Set.projIcc 0 1 zero_le_one t : ℝ)) :=
    continuous_subtype_val.comp continuous_projIcc
  have hf : ContinuousOn f (J ×ˢ Icc (-1 : ℝ) 1) :=
    hp.comp (continuous_fst.prodMk
      (hclip.comp (continuous_const.add continuous_snd))).continuousOn
      (fun q hq => ⟨hq.1, (Set.projIcc 0 1 zero_le_one (1 + q.2)).property⟩)
  have h0 : ∀ z ∈ J, f (z, 0) ∈ Kᶜ := by
    intro z hz
    change p (z, (Set.projIcc (0 : ℝ) 1 zero_le_one (1 + 0) : ℝ)) ∉ K
    rw [add_zero, Set.projIcc_right]
    exact fun hk => (hlate z hz).2 (hKP hk)
  obtain ⟨ε, hε, hε1, hεsafe⟩ :=
    exists_pos_forall_prod_Icc_mem_of_isCompact hJ hf hK.isClosed.isOpen_compl h0
  let m : ℝ := max κ (1 - ε)
  have hmκ : κ ≤ m := le_max_left _ _
  have hmε : 1 - ε ≤ m := le_max_right _ _
  have hm1 : m < 1 := max_lt hκ (by linarith)
  let c : ℝ := (m + 1) / 2
  have hmc : m < c := by dsimp only [c]; linarith
  have hc0 : 0 ≤ c := by dsimp only [c]; linarith
  have hc1 : c < 1 := by dsimp only [c]; linarith
  refine ⟨c, hmκ.trans_lt hmc, hc0, hc1, ?_⟩
  intro q hq
  have hqt : q.2 ∈ Icc (0 : ℝ) 1 := ⟨hc0.trans hq.2.1, hq.2.2⟩
  have hs : q.2 - 1 ∈ Icc (-ε) ε := by
    constructor <;> linarith [hq.2.1, hq.2.2]
  have hsafe := hεsafe q.1 hq.1 (q.2 - 1) hs
  change p (q.1, (Set.projIcc 0 1 zero_le_one (1 + (q.2 - 1)) : ℝ)) ∉ K at hsafe
  rw [show 1 + (q.2 - 1) = q.2 by ring, Set.projIcc_of_mem zero_le_one hqt] at hsafe
  exact hsafe

/-- A produced disjoint-disk replacement has a new full-source clean
late strip, with its width chosen from the actual compact support. -/
theorem exists_clean_late_strip_of_disjoint_replacement
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D G : FiniteSurfaceMap M} {BdM Γ V : Set M} {Q E E' : Set Plane}
    (hG : IsDisjointDiskReplacement D G BdM Γ V Q E E')
    {F : Type*} [TopologicalSpace F] {J : Set F} (hJ : IsCompact J)
    {p : F × ℝ → Plane} (hp : ContinuousOn p (J ×ˢ Icc (0 : ℝ) 1))
    (hpmap : MapsTo p (J ×ˢ Icc (0 : ℝ) 1) D.domain)
    (hplate : ∀ z ∈ J, p (z, 1) ∈ frontier D.domain)
    {κ : ℝ} (hκ : κ < 1)
    (hclean : ∀ q ∈ J ×ˢ Icc κ 1,
      D.domain ∩ (⇑D) ⁻¹' {D (p q)} = {p q}) :
    ∃ c : ℝ, κ < c ∧ 0 ≤ c ∧ c < 1 ∧
      ∀ q ∈ J ×ˢ Icc c 1, p q ∉ E' ∧ G (p q) = D (p q) ∧
        G.domain ∩ (⇑G) ⁻¹' {G (p q)} = {p q} := by
  obtain ⟨c, hκc, hc0, hc1, hsafe⟩ := exists_late_strip_avoiding_compact_support hJ
    hG.enlarged_disk.isPolyhedron.isCompact hG.support_inside hp hplate hκ
  refine ⟨c, hκc, hc0, hc1, ?_⟩
  intro q hq
  have hq0 : q ∈ J ×ˢ Icc (0 : ℝ) 1 := ⟨hq.1, hc0.trans hq.2.1, hq.2.2⟩
  have hqκ : q ∈ J ×ˢ Icc κ 1 := ⟨hq.1, hκc.le.trans hq.2.1, hq.2.2⟩
  have hfix : G (p q) = D (p q) := hG.fixed_outside ⟨hpmap hq0, hsafe q hq⟩
  refine ⟨hsafe q hq, hfix, ?_⟩
  rw [hG.same_domain]
  exact unique_fiber_of_fixed_of_doublePointSet_subset (hpmap hq0) hfix (hclean q hqκ)
    (hG.same_domain ▸ hG.doublePointSet_subset)

/-- The actual ambient PL embedding on the old strip restricts to the
newly chosen strip.  Together with the preceding whole-fiber conclusion,
this is the clean PL collar required for the next geometric step. -/
theorem exists_clean_late_pl_strip_of_disjoint_replacement
    {M : Type u} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
    {D G : FiniteSurfaceMap M} {BdM Γ V : Set M} {Q E E' : Set Plane}
    (hG : IsDisjointDiskReplacement D G BdM Γ V Q E E')
    {F Z : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    {J : Set F} (hJ : IsPolyhedron J) (v : M → Z)
    {p : F × ℝ → Plane} (hp : ContinuousOn p (J ×ˢ Icc (0 : ℝ) 1))
    (hpmap : MapsTo p (J ×ˢ Icc (0 : ℝ) 1) D.domain)
    (hplate : ∀ z ∈ J, p (z, 1) ∈ frontier D.domain)
    {κ : ℝ} (hκ : κ < 1)
    (hclean : ∀ q ∈ J ×ˢ Icc κ 1,
      D.domain ∩ (⇑D) ⁻¹' {D (p q)} = {p q})
    (hpl : IsPLHomeomorphOn (fun q => v (D (p q))) (J ×ˢ Icc κ 1)
      ((fun q => v (D (p q))) '' (J ×ˢ Icc κ 1))) :
    ∃ c : ℝ, κ < c ∧ 0 ≤ c ∧ c < 1 ∧
      (∀ q ∈ J ×ˢ Icc c 1, p q ∉ E' ∧ G (p q) = D (p q) ∧
        G.domain ∩ (⇑G) ⁻¹' {G (p q)} = {p q}) ∧
      IsPLHomeomorphOn (fun q => v (G (p q))) (J ×ˢ Icc c 1)
        ((fun q => v (G (p q))) '' (J ×ˢ Icc c 1)) := by
  obtain ⟨c, hκc, hc0, hc1, hnew⟩ :=
    exists_clean_late_strip_of_disjoint_replacement hG hJ.isCompact hp hpmap hplate hκ hclean
  refine ⟨c, hκc, hc0, hc1, hnew, ?_⟩
  have hsub : J ×ˢ Icc c 1 ⊆ J ×ˢ Icc κ 1 :=
    prod_mono Subset.rfl (Icc_subset_Icc hκc.le le_rfl)
  have hr := hpl.restrict (hJ.prod isHPolytope_Icc.isPolyhedron) hsub
  have heq : EqOn (fun q => v (G (p q))) (fun q => v (D (p q))) (J ×ˢ Icc c 1) :=
    fun q hq => congrArg v (hnew q hq).2.1
  have himage : (fun q => v (G (p q))) '' (J ×ˢ Icc c 1) =
      (fun q => v (D (p q))) '' (J ×ˢ Icc c 1) := Set.image_congr heq
  rw [himage]
  exact hr.congr heq

end RauzyN4.AnnularSurgeryCleanLate
