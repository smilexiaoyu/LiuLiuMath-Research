import RauzyN4.R148BoundarySingletonGluing
import RauzyN4.R148CompactMinimalSeparator
import RauzyN4.R148BoundaryOpenPunctureH0
import Mathlib.Topology.Order.Compact

/-! Compact subsets admitting an injective real coordinate cannot separate
actual boundary points. Minimal separators are cut at an ACTUAL point; the
punctured H1 theorem, not punctured simple connectivity, removes the cut. -/
noncomputable section
open Set Topology CategoryTheory CategoryTheory.Limits
namespace RauzyN4.R148BoundaryLineObstacles
open R148BoundarySingletonGluing R148CompactMinimalSeparator R148BoundaryOpenPunctureH0
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- Every pair of actual points outside this compact obstacle admits a path
avoiding its whole set. The coordinate is literal and injective on that set. -/
theorem compact_real_coordinate_avoiding_paths (K : Set BoundarySpace) (hK : IsCompact K)
    (f : C(K,ℝ)) (hf : Function.Injective f) (a b : BoundarySpace)
    (ha : a ∉ K) (hb : b ∉ K) : JoinedIn Kᶜ a b := by
  classical
  by_contra hn
  have blocks : Blocks K a {b} := by
    intro q hq γ
    have heq : q = b := mem_singleton_iff.mp hq
    subst q
    by_contra hg
    exact hn ⟨γ,fun t ht => hg ⟨t,ht⟩⟩
  obtain ⟨F,hFK,hF⟩ := exists_minimal_separator hK blocks
  have hFi : F.Infinite := by
    intro hfin
    have hFa : a ∈ univ \ (hfin.toFinset : Set BoundarySpace) :=
      ⟨mem_univ _,by simpa only [Set.Finite.coe_toFinset] using (fun h => ha (hFK h))⟩
    have hFb : b ∈ univ \ (hfin.toFinset : Set BoundarySpace) :=
      ⟨mem_univ _,by simpa only [Set.Finite.coe_toFinset] using (fun h => hb (hFK h))⟩
    have hpath := openDomain_avoiding_finite_paths univ isOpen_univ
      boundarySpace_univ_isPathConnected.isConnected hfin.toFinset a b hFa hFb
    obtain ⟨t,ht⟩ := hF.blocks b (mem_singleton b) hpath.somePath
    exact (hpath.somePath_mem t).2 (by simpa only [Set.Finite.coe_toFinset] using ht)
  letI : CompactSpace F := isCompact_iff_compactSpace.mp hF.compact
  letI : Infinite F := infinite_coe_iff.mpr hFi
  let g : C(F,ℝ) := f.comp (ContinuousMap.inclusion hFK)
  have hg : Function.Injective g := by
    intro x y h
    have he := hf h
    exact Subtype.ext (congrArg (fun z : K => z.val) he)
  have hc : IsCompact (range g) := isCompact_range g.continuous
  have hi : (range g).Infinite := infinite_range_of_injective hg
  obtain ⟨m,hm⟩ := hc.exists_isLeast hi.nonempty
  obtain ⟨M,hM⟩ := hc.exists_isGreatest hi.nonempty
  obtain ⟨z,hz,hzm⟩ := hi.exists_notMem_finite (toFinite ({m,M} : Set ℝ))
  obtain ⟨l,hl⟩ := hm.1
  obtain ⟨r,hr⟩ := hM.1
  obtain ⟨t,ht⟩ := hz
  have hlt : g l < g t := by
    rw [hl,ht]
    exact lt_of_le_of_ne (hm.2 ⟨t,ht⟩) (fun he => hzm (Or.inl he.symm))
  have htr : g t < g r := by
    rw [ht,hr]
    exact lt_of_le_of_ne (hM.2 ⟨t,ht⟩) (fun he => hzm (Or.inr he))
  let C : Set BoundarySpace := Subtype.val '' {x : F | g x ≤ g t}
  let D : Set BoundarySpace := Subtype.val '' {x : F | g t ≤ g x}
  have hCk : IsCompact C := (isClosed_le g.continuous continuous_const).isCompact.image continuous_subtype_val
  have hDk : IsCompact D := (isClosed_le continuous_const g.continuous).isCompact.image continuous_subtype_val
  have hCF : C ⊆ F := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hDF : D ⊆ F := by rintro _ ⟨x,_,rfl⟩; exact x.property
  have hunion : C ∪ D = F := by
    apply subset_antisymm (union_subset hCF hDF)
    intro x hx
    rcases le_total (g ⟨x,hx⟩) (g t) with h | h
    · exact Or.inl ⟨⟨x,hx⟩,h,rfl⟩
    · exact Or.inr ⟨⟨x,hx⟩,h,rfl⟩
  have hpC : t.val ∈ C := ⟨t,(show g t ≤ g t from le_rfl),rfl⟩
  have hpD : t.val ∈ D := ⟨t,(show g t ≤ g t from le_rfl),rfl⟩
  have hCD : C ∩ D ⊆ {t.val} := by
    rintro x ⟨⟨c,hc,hcx⟩,⟨d,hd,hdx⟩⟩
    have hdc : d = c := Subtype.ext (hdx.trans hcx.symm)
    rw [hdc] at hd
    exact hcx.symm.trans (congrArg Subtype.val (hg (le_antisymm hc hd)))
  have hFC : ¬ F ⊆ C := by
    intro h
    obtain ⟨c,hc,hcr⟩ := h r.property
    have he : c = r := Subtype.ext hcr
    exact htr.not_ge (he ▸ hc)
  have hFD : ¬ F ⊆ D := by
    intro h
    obtain ⟨d,hd,hdl⟩ := h l.property
    have he : d = l := Subtype.ext hdl
    exact hlt.not_ge (he ▸ hd)
  obtain ⟨q,hq,γ,hγ⟩ := hF.bypass hCk.isClosed hCF hFC
  have heq : q = b := mem_singleton_iff.mp hq
  subst q
  obtain ⟨q,hq,β,hβ⟩ := hF.bypass hDk.isClosed hDF hFD
  have heq : q = b := mem_singleton_iff.mp hq
  subst q
  have hpath := joinedIn_compl_union C D hCk.isClosed hDk.isClosed t.val hpC hpD hCD
    (show JoinedIn Cᶜ a b from ⟨γ,hγ⟩) (show JoinedIn Dᶜ a b from ⟨β,hβ⟩)
  rw [hunion] at hpath
  obtain ⟨u,hu⟩ := hF.blocks b (mem_singleton b) hpath.somePath
  exact hpath.somePath_mem u hu

/-- The empty complement is allowed at this general interface; applications
supply an explicit point outside the obstacle when path-connectedness is needed. -/
theorem compact_real_coordinate_compl_preconnected (K : Set BoundarySpace) (hK : IsCompact K)
    (f : C(K,ℝ)) (hf : Function.Injective f) : IsPreconnected Kᶜ := by
  apply isPreconnected_of_forall_pair
  intro a ha b hb
  let h := compact_real_coordinate_avoiding_paths K hK f hf a b ha hb
  exact ⟨range h.somePath,range_subset_iff.mpr h.somePath_mem,
    ⟨0,h.somePath.source⟩,⟨1,h.somePath.target⟩,isPreconnected_range h.somePath.continuous⟩

end RauzyN4.R148BoundaryLineObstacles
