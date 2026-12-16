import RauzyN4.AnnularCrossSeamResolution

/-!
For a continuous map with closed double locus, normal two-sheet
crossings force local injectivity.  Applied to the explicitly resolved
map, this derives local injectivity from the old finite branch family
and the transported old crossings.  It is not an input about a repaired
map.  The last lemma keeps any prescribed actual boundary wall through
the actual tube end disks.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularNormalLocalInjectivity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem injective_neighborhood_of_normal_crossing
    {f : E → F} {P : Set E} {Bd : Set F} {x : E} (hx : x ∈ P)
    (hc : HasPLNormalDoubleCrossingAt f P Bd (f x)) :
    ∃ V ∈ 𝓝[P] x, InjOn f V := by
  rcases hc with ⟨_, Mb, hc⟩ | ⟨_, hc⟩
  · obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, _, _, _, hAn, hBn, hfA, hfB, _, hcover⟩ := hc
    rcases hcover.self_of_nhds (show x ∈ P ∩ f ⁻¹' {f x} from ⟨hx, rfl⟩) with hxA | hxB
    · have hxa : x = a := hfA.bijOn.injOn hxA haA hfa.symm
      exact ⟨A, hxa.symm ▸ hAn, hfA.bijOn.injOn⟩
    · have hxb : x = b := hfB.bijOn.injOn hxB hbB hfb.symm
      exact ⟨B, hxb.symm ▸ hBn, hfB.bijOn.injOn⟩
  · obtain ⟨a, b, A, B, haA, hbB, hfa, hfb, _, _, _, hAn, hBn, hfA, hfB, _, hcover⟩ := hc
    rcases hcover.self_of_nhds (show x ∈ P ∩ f ⁻¹' {f x} from ⟨hx, rfl⟩) with hxA | hxB
    · have hxa : x = a := hfA.bijOn.injOn hxA haA hfa.symm
      exact ⟨A, hxa.symm ▸ hAn, hfA.bijOn.injOn⟩
    · have hxb : x = b := hfB.bijOn.injOn hxB hbB hfb.symm
      exact ⟨B, hxb.symm ▸ hBn, hfB.bijOn.injOn⟩

/-- No multiplicity hypothesis is needed: the normal crossing chart
itself gives injectivity near its two source sheets, and closedness
separates every remaining source point from the double locus. -/
theorem locallyInjective_of_closed_doublePointSet
    {f : E → F} {P : Set E} {Bd : Set F} (hf : ContinuousOn f P)
    (hclosed : IsClosed (doublePointSet f P))
    (hnormal : ∀ y ∈ doublePointSet f P, HasPLNormalDoubleCrossingAt f P Bd y) :
    IsLocallyInjective (P.domRestrict f) := by
  have hlocal : ∀ x ∈ P, ∃ V ∈ 𝓝[P] x, InjOn f V := by
    intro x hx
    by_cases hdouble : f x ∈ doublePointSet f P
    · exact injective_neighborhood_of_normal_crossing hx (hnormal (f x) hdouble)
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
  refine ⟨((↑) : P → E) ⁻¹' V, preimage_coe_mem_nhds_subtype.mpr hV, ?_⟩
  intro a ha b hb hab
  exact Subtype.ext (hinj ha hb hab)

open RauzyN4.AnnularCrossSeamResolution

/-- Local injectivity of the actual resolved map is produced from
the actual old finite branch data and old off-tube normal crossings. -/
theorem resolved_locallyInjective [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {P : Set E} {G : E → F} {chart : (ℝ × ℝ) × ℝ → F}
    (R : Reading P G chart) (hc : InjOn chart spliceCylinder)
    (hG : IsPiecewiseAffineOn G P) (hchart : IsPiecewiseAffineOn chart spliceCylinder)
    {Bd : Set F}
    (hnormal : ∀ y ∈ doublePointSet G P, y ∉ chart '' spliceCylinder →
      HasPLNormalDoubleCrossingAt G P Bd y)
    {ι : Type*} [Fintype ι] (D : ι → Set F)
    (hcover : doublePointSet G P = ⋃ i, D i) (hclosed : ∀ i, IsClosed (D i))
    (hdisjoint : Pairwise (fun i j => Disjoint (D i) (D j))) (c : ι)
    (hselected : doublePointSet G P ∩ chart '' spliceCylinder = D c) :
    IsLocallyInjective (P.domRestrict R.resolved) := by
  obtain ⟨J, _, _, heq⟩ := R.finite_branch_descent hc D hcover hdisjoint c hselected
  have hnewclosed : IsClosed (doublePointSet R.resolved P) := by
    rw [heq]
    exact isClosed_iUnion_of_finite (fun i => isClosed_iUnion_of_finite (fun _ => hclosed i))
  exact locallyInjective_of_closed_doublePointSet (R.piecewiseAffine hG hchart).continuousOn
    hnewclosed (R.normal_crossings hc hG hchart hnormal)

/-- The boundary target may be an actual common wall such as
`boundary T ∩ boundary K`.  Only the actual tube end disks and the old
boundary image are used; the whole intrinsic boundary is never
substituted for that prescribed wall. -/
theorem resolved_mapsTo_boundary_wall
    {P B : Set E} {G : E → F} {chart : (ℝ × ℝ) × ℝ → F} {W : Set F}
    (R : Reading P G chart) (hold : MapsTo G B W)
    (hends : ∀ x ∈ R.source, x ∈ B → (R.coord x).2.2 = 0 ∨ (R.coord x).2.2 = 1)
    (hendW : chart '' spliceEndDisks ⊆ W) : MapsTo R.resolved B W := by
  intro x hx
  by_cases hxs : x ∈ R.source
  · exact hendW ⟨crossSeamResolve (R.coord x),
      crossSeamResolve_mem_spliceEndDisks (R.bijOn_coord.mapsTo hxs) (hends x hxs hx),
      (R.apply_of_mem hxs).symm⟩
  · rw [R.apply_of_notMem hxs]
    exact hold hx

end RauzyN4.AnnularNormalLocalInjectivity
