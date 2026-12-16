import RauzyN4.R148PathGapCollapse
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Bases

/-! Continuous monotone real coordinates for a path with interval fibers.
A cut separates two actual compact subpath images. Prefix maxima retain
continuity and are constant on the exact original path fibers. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148NonReturningCuts
open R148PathParameterErasure
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

/-- Running maximum on a compact parameter prefix. -/
def prefixMax (h : C(I,ℝ)) (t : I) : ℝ := sSup (h '' Iic t)

theorem le_prefixMax (h : C(I,ℝ)) {s t : I} (hst : s ≤ t) : h s ≤ prefixMax h t :=
  le_csSup ((isClosed_Iic.isCompact).image h.continuous).bddAbove ⟨s,hst,rfl⟩

theorem prefixMax_le (h : C(I,ℝ)) {t : I} {a : ℝ}
    (ha : ∀ s : I, s ≤ t → h s ≤ a) : prefixMax h t ≤ a :=
  csSup_le ⟨h t,⟨t,by exact le_refl t,rfl⟩⟩ (by rintro _ ⟨s,hs,rfl⟩; exact ha s hs)

theorem prefixMax_monotone (h : C(I,ℝ)) : Monotone (prefixMax h) := by
  intro s t hst
  exact prefixMax_le h (fun u hus => le_prefixMax h (hus.trans hst))

theorem prefixMax_continuous (h : C(I,ℝ)) : Continuous (prefixMax h) := by
  have he (t : I) : h '' Iic t = (fun s : I => h (min s t)) '' univ := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      exact ⟨s,mem_univ _,by change h (min s t) = h s; rw [min_eq_left hs]⟩
    · rintro ⟨s,_,rfl⟩
      exact ⟨min s t,by exact min_le_right s t,rfl⟩
  unfold prefixMax
  simp_rw [he]
  exact (isCompact_univ : IsCompact (univ : Set I)).continuous_sSup
    (h.continuous.comp (continuous_snd.min continuous_fst))

variable {X : Type*} [MetricSpace X]

theorem prefixMax_same_fiber (g : C(I,X)) (hg : NonReturning g)
    (h : C(I,ℝ)) (hh : ∀ s t, g s = g t → h s = h t)
    {s t : I} (he : g s = g t) : prefixMax h s = prefixMax h t := by
  wlog hst : s ≤ t generalizing s t
  · exact (this he.symm (le_of_not_ge hst)).symm
  apply le_antisymm (prefixMax_monotone h hst)
  apply prefixMax_le
  intro u hut
  rcases le_total u s with hus | hsu
  · exact le_prefixMax h hus
  · rw [hh u s (hg s u t hsu hut he)]
    exact le_prefixMax h le_rfl

/-- A genuine ordered cut, before any interval parametrization is assumed. -/
theorem exists_ordered_cut (g : C(I,X)) (hg : NonReturning g)
    {a b : I} (hab : a < b) (hne : g a ≠ g b) :
    ∃ φ : C(I,ℝ), (∀ t, φ t ∈ Icc (0 : ℝ) 1) ∧ Monotone φ ∧
      (∀ s t, g s = g t → φ s = φ t) ∧
      (∀ t, t ≤ a → φ t = 0) ∧ (∀ t, b ≤ t → φ t = 1) := by
  have hdis : Disjoint (g '' Iic a) (g '' Ici b) := by
    apply disjoint_left.mpr
    rintro _ ⟨s,hs,rfl⟩ ⟨t,ht,he⟩
    have hga := hg s a t hs (hab.le.trans ht) he.symm
    have hgb := hg s b t (hs.trans hab.le) ht he.symm
    exact hne (hga.trans hgb.symm)
  obtain ⟨h,ha,hb,hbounds⟩ := exists_continuous_zero_one_of_isClosed
    ((isClosed_Iic.isCompact).image g.continuous).isClosed
    ((isClosed_Ici.isCompact).image g.continuous).isClosed hdis
  let k : C(I,ℝ) := h.comp g
  let φ : C(I,ℝ) := ⟨prefixMax k,prefixMax_continuous k⟩
  have hφ (t : I) : φ t ∈ Icc (0 : ℝ) 1 :=
    ⟨(hbounds (g t)).1.trans (le_prefixMax k le_rfl),
      prefixMax_le k (fun s _ => (hbounds (g s)).2)⟩
  refine ⟨φ,hφ,prefixMax_monotone k,?_,?_,?_⟩
  · intro s t he
    exact prefixMax_same_fiber g hg k (fun s t he => congrArg h he) he
  · intro t ht
    apply le_antisymm ?_ (hφ t).1
    exact prefixMax_le k (fun s hs => (ha ⟨s,hs.trans ht,rfl⟩).le)
  · intro t ht
    apply le_antisymm (hφ t).2
    have hh : k t = 1 := hb ⟨t,ht,rfl⟩
    exact hh ▸ le_prefixMax k le_rfl

/-- Two ordered dense samples detect every nonconstant subinterval. -/
theorem exists_internal_samples (g : C(I,X)) (r : ℕ → I) (hr : DenseRange r)
    {a b : I} (hab : a < b) (hne : g a ≠ g b) :
    ∃ i j : ℕ, a < r i ∧ r i < r j ∧ r j < b ∧ g (r i) ≠ g (r j) := by
  obtain ⟨t,ht,⟨i,rfl⟩⟩ := hr.inter_open_nonempty (Ioo a b) isOpen_Ioo
    (nonempty_Ioo.mpr hab)
  have hex : ∃ j, r j ∈ Ioo a b ∧ g (r j) ≠ g (r i) := by
    by_contra hn
    have hall : ∀ j, r j ∈ Ioo a b → g (r j) = g (r i) := by
      intro j hj
      by_contra hne
      exact hn ⟨j,hj,hne⟩
    let S : Set I := {t | g t = g (r i)}
    have hS : IsClosed S := isClosed_eq g.continuous continuous_const
    have hsub : Ioo a b ∩ range r ⊆ S := by
      rintro x ⟨hx,⟨j,rfl⟩⟩
      exact hall j hx
    have hI : Ioo a b ⊆ S := by
      intro x hx
      exact closure_minimal hsub hS (isOpen_Ioo.inter_closure ⟨hx,hr x⟩)
    have hcl := closure_minimal hI hS
    rw [closure_Ioo hab.ne] at hcl
    exact hne ((hcl ⟨le_rfl,hab.le⟩).trans (hcl ⟨hab.le,le_rfl⟩).symm)
  obtain ⟨j,hj,hji⟩ := hex
  have hpar : r i ≠ r j := fun h => hji (congrArg g h).symm
  rcases lt_or_gt_of_ne hpar with hij | hji'
  · exact ⟨i,j,ht.1,hij,hj.2,hji.symm⟩
  · exact ⟨j,i,hj.1,hji',ht.2,hji⟩

end RauzyN4.R148NonReturningCuts
