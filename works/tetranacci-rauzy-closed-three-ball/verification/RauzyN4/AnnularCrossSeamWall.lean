import RauzyN4.ReturningArcAnnularMap

/-!
The wall argument uses only a local source disk at points of the tube.
For the actual punctured source this disk is the already constructed
outer source disk: avoidance of the late circle separates the tube
from the pure source cap.  No target map on that cap is constructed.
-/

noncomputable section
open Set Topology Classical Metric
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.AnnularCrossSeamWall

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A source set that agrees locally with the actual source disk has
the connected interior neighborhoods used by the wall argument. -/
theorem local_disk_interior_neighborhood
    {P D O : Set Plane} (hD : IsPLBall 2 D) (hPD : P ⊆ D)
    (hO : IsOpen O) (hOP : O ∩ D ⊆ P)
    {x : Plane} (hx : x ∈ P) (hxO : x ∈ O)
    {V₀ : Set Plane} (hV₀ : V₀ ∈ 𝓝 x) :
    ∃ V : Set Plane, IsOpen V ∧ x ∈ V ∧ V ⊆ V₀ ∧
      IsPreconnected (V ∩ interior P) ∧ V ∩ P ⊆ closure (interior P) := by
  have hOi : O ∩ interior D ⊆ interior P := by
    intro z hz
    apply mem_interior_iff_mem_nhds.mpr
    exact Filter.mem_of_superset
      (Filter.inter_mem (hO.mem_nhds hz.1) (mem_interior_iff_mem_nhds.mp hz.2)) hOP
  obtain ⟨V, hV, hxV, hVsub, hVconn⟩ :=
    hD.exists_isOpen_isPreconnected_inter_interior (hPD hx)
      (Filter.inter_mem hV₀ (hO.mem_nhds hxO))
  have hVV₀ : V ⊆ V₀ := fun z hz => (hVsub hz).1
  have hVO : V ⊆ O := fun z hz => (hVsub hz).2
  have hi : V ∩ interior P = V ∩ interior D := by
    apply Subset.antisymm
    · exact inter_subset_inter_right _ (interior_mono hPD)
    · exact fun z hz => ⟨hz.1, hOi ⟨hVO hz.1, hz.2⟩⟩
  refine ⟨V, hV, hxV, hVV₀, hi.symm ▸ hVconn, ?_⟩
  intro z hz
  have hzcl : z ∈ closure (interior D) := by
    rw [IsPLBall.closure_interior (n := 1) hD]
    exact hPD hz.2
  rw [mem_closure_iff_nhds]
  intro W hW
  obtain ⟨y, hyWO, hyint⟩ := mem_closure_iff_nhds.mp hzcl (W ∩ O)
    (Filter.inter_mem hW (hO.mem_nhds (hVO hz.1)))
  exact ⟨y, hyWO.1, hOi ⟨hyWO.2, hyint⟩⟩

section Wall

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  {chart : (ℝ × ℝ) × ℝ → M} {f : Plane → M} {Dom J₁ J₂ : Set Plane}

theorem crossSeamPage_wall_of_local_disk
    (hchart : ContinuousOn chart spliceCylinder) (hinjc : InjOn chart spliceCylinder)
    (hDom : IsCompact Dom) (hf : ContinuousOn f Dom)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (hinj₁ : InjOn f J₁)
    (hsurj₁ : chart '' spliceCore ⊆ f '' J₁) {i : Fin 4}
    (huniq : ∀ x ∈ Dom, ∀ y ∈ Dom, f x = f y → f x ∈ chart '' crossOpenSheetOf i → x = y)
    (hsurj : chart '' crossOpenSheetOf i ⊆ f '' Dom)
    (hZ₁ : J₁ ⊆ crossSeamPage chart f Dom i)
    (hZ₂ : Disjoint J₂ (crossSeamPage chart f Dom i))
    (hopen : IsOpen (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)))
    (hfrontier : ∀ z ∈ Dom, f z ∈ chart '' spliceCylinder →
      (z ∈ frontier Dom ↔ ((Function.invFunOn chart spliceCylinder ∘ f) z).2 = 0 ∨
        ((Function.invFunOn chart spliceCylinder ∘ f) z).2 = 1))
    {D O : Set Plane} (hD : IsPLBall 2 D) (hDomD : Dom ⊆ D)
    (hO : IsOpen O) (hOD : O ∩ D ⊆ Dom)
    {x : Plane} (hxO : x ∈ O) (hx : x ∈ crossSeamPage chart f Dom i)
    (hxw : x ∈ closure (Dom \ (Dom ∩ f ⁻¹' (chart '' spliceCylinder)))) :
    (Function.invFunOn chart spliceCylinder ∘ f) x ∈
      spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
  have hbij := bijOn_crossSeamPage hchart hinjc hDom.isClosed hf hJ hinj₁ hsurj₁ huniq hsurj hZ₁
    hZ₂
  have hZDom := crossSeamPage_subset (chart := chart) (f := f) hDom.isClosed i
  have hcont := continuousOn_invFunOn_crossSeamPage hchart hinjc hDom hf hJ hinj₁ hsurj₁ huniq
    hsurj hZ₁ hZ₂
  have hfcyl : ∀ z ∈ crossSeamPage chart f Dom i, f z ∈ chart '' spliceCylinder := fun z hz =>
    image_mono (crossSheetOf_subset_spliceCylinder i)
      (crossSeamPage_subset_preimage hchart hDom.isClosed hf i hz).2
  have hψS : (Function.invFunOn chart spliceCylinder ∘ f) x ∈ crossSheetOf i := hbij.mapsTo hx
  have hψx : chart ((Function.invFunOn chart spliceCylinder ∘ f) x) = f x :=
    Function.invFunOn_eq (hfcyl x hx)
  have hψcyl := crossSheetOf_subset_spliceCylinder i hψS
  refine ⟨?_, hψcyl.2⟩
  by_contra hlat
  have hsq := mem_spliceSquare.mp hψcyl.1
  have hnb : ¬(((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 = -1 ∨
      ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 = 1 ∨
      ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 = -1 ∨
      ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 = 1) := fun h => hlat ⟨hψcyl.1, h⟩
  simp only [not_or] at hnb
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hnb
  have ha1 : -1 < ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 :=
    lt_of_le_of_ne hsq.1.1 (Ne.symm hn1)
  have ha2 : ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 < 1 := lt_of_le_of_ne hsq.1.2 hn2
  have hb1 : -1 < ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 :=
    lt_of_le_of_ne hsq.2.1 (Ne.symm hn3)
  have hb2 : ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 < 1 := lt_of_le_of_ne hsq.2.2 hn4
  obtain ⟨ρ, hρ, hρ1, hρ2, hρ3, hρ4⟩ : ∃ ρ : ℝ, 0 < ρ ∧
      ρ ≤ ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 + 1 ∧
      ρ ≤ 1 - ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 ∧
      ρ ≤ ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 + 1 ∧
      ρ ≤ 1 - ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 :=
    ⟨min (min (((Function.invFunOn chart spliceCylinder ∘ f) x).1.1 + 1)
        (1 - ((Function.invFunOn chart spliceCylinder ∘ f) x).1.1))
      (min (((Function.invFunOn chart spliceCylinder ∘ f) x).1.2 + 1)
        (1 - ((Function.invFunOn chart spliceCylinder ∘ f) x).1.2)),
      lt_min (lt_min (by linarith) (by linarith)) (lt_min (by linarith) (by linarith)),
      (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
      (min_le_right _ _).trans (min_le_left _ _), (min_le_right _ _).trans (min_le_right _ _)⟩
  have hball : ∀ q ∈ Metric.ball ((Function.invFunOn chart spliceCylinder ∘ f) x) ρ,
      q.1.1 ∈ Ioo (-1 : ℝ) 1 ∧ q.1.2 ∈ Ioo (-1 : ℝ) 1 := by
    intro q hq
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hq
    have h1 := (le_max_left _ _).trans_lt ((le_max_left _ _).trans_lt hq)
    have h2 := (le_max_right _ _).trans_lt ((le_max_left _ _).trans_lt hq)
    rw [abs_lt] at h1 h2
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩
  obtain ⟨N, hN, hNsub⟩ := exists_mem_nhds_inter_image_subset_image_inter
    isHPolytope_spliceCylinder.1 hchart hinjc hψcyl (Metric.ball_mem_nhds _ hρ)
  have hpre : f ⁻¹' N ∈ 𝓝[Dom] x := hf x (hZDom hx) (by rw [← hψx]; exact hN)
  obtain ⟨V₀, hV₀, hV₀sub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hpre
  obtain ⟨V, hVo, hxV, hVV₀, hVconn, hreg⟩ :=
    local_disk_interior_neighborhood hD hDomD hO hOD (hZDom hx) hxO hV₀
  have hBcyl : (Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1 ⊆ spliceCylinder :=
    prod_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) Ioo_subset_Icc_self
  have hcylc : IsClosed (chart '' spliceCylinder) :=
    (isHPolytope_spliceCylinder.1.image_of_continuousOn hchart).isClosed
  have hu₁ : IsOpen (interior Dom ∩
      f ⁻¹' (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1))) :=
    (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior hopen
  have hu₂ : IsOpen (interior Dom ∩ f ⁻¹' (chart '' spliceCylinder)ᶜ) :=
    (hf.mono interior_subset).isOpen_inter_preimage isOpen_interior hcylc.isOpen_compl
  have hdisj : Disjoint (interior Dom ∩
      f ⁻¹' (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)))
      (interior Dom ∩ f ⁻¹' (chart '' spliceCylinder)ᶜ) :=
    disjoint_left.mpr fun z hz hz' => hz'.2 (image_mono hBcyl hz.2)
  have hcover : V ∩ interior Dom ⊆ (interior Dom ∩
      f ⁻¹' (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1))) ∪
        (interior Dom ∩ f ⁻¹' (chart '' spliceCylinder)ᶜ) := by
    rintro z ⟨hzV, hzint⟩
    by_cases hzc : f z ∈ chart '' spliceCylinder
    · left
      refine ⟨hzint, ?_⟩
      have hzN : f z ∈ N := hV₀sub ⟨hVV₀ hzV, interior_subset hzint⟩
      obtain ⟨q, ⟨hqc, hqb⟩, hqz⟩ := hNsub ⟨hzN, hzc⟩
      have hzfront := hfrontier z (interior_subset hzint) hzc
      have hψz : (Function.invFunOn chart spliceCylinder ∘ f) z = q := by
        change Function.invFunOn chart spliceCylinder (f z) = q
        rw [← hqz]
        exact hinjc.leftInvOn_invFunOn hqc
      have hnf : z ∉ frontier Dom := fun h => h.2 hzint
      rw [hψz] at hzfront
      obtain ⟨hq1, hq2⟩ := hball q hqb
      exact ⟨q, ⟨⟨hq1, hq2⟩, lt_of_le_of_ne hqc.2.1 fun h => hnf (hzfront.mpr (Or.inl h.symm)),
        lt_of_le_of_ne hqc.2.2 fun h => hnf (hzfront.mpr (Or.inr h))⟩, hqz⟩
    · exact Or.inr ⟨hzint, hzc⟩
  have hne : (V ∩ interior Dom ∩ (interior Dom ∩
      f ⁻¹' (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)))).Nonempty := by
    have hY'S : ({((Function.invFunOn chart spliceCylinder ∘ f) x).1} : Set (ℝ × ℝ)) ×ˢ
        Ioo (0 : ℝ) 1 ⊆ crossSheetOf i :=
      prod_mono (singleton_subset_iff.mpr hψS.1) Ioo_subset_Icc_self
    have hψY : (Function.invFunOn chart spliceCylinder ∘ f) x ∈
        closure (({((Function.invFunOn chart spliceCylinder ∘ f) x).1} : Set (ℝ × ℝ)) ×ˢ
          Ioo (0 : ℝ) 1) := by
      rw [closure_prod_eq, closure_singleton, closure_Ioo zero_ne_one]
      exact ⟨rfl, hψS.2⟩
    have hclY : closure (({((Function.invFunOn chart spliceCylinder ∘ f) x).1} :
        Set (ℝ × ℝ)) ×ˢ Ioo (0 : ℝ) 1) ⊆ crossSheetOf i :=
      closure_minimal hY'S (isHPolytope_crossSheetOf i).1.isClosed
    have hmem := (hcont.mono hclY).image_closure ⟨_, hψY, rfl⟩
    rw [hbij.injOn.leftInvOn_invFunOn hx] at hmem
    obtain ⟨_, hzV, q, hq, rfl⟩ := mem_closure_iff_nhds.mp hmem V (hVo.mem_nhds hxV)
    obtain ⟨hzZ, hψzq⟩ := Function.invFunOn_pos (hbij.surjOn (hY'S hq))
    have hzDom := hZDom hzZ
    have hfz := hfcyl _ hzZ
    have hzint : Function.invFunOn (Function.invFunOn chart spliceCylinder ∘ f)
        (crossSeamPage chart f Dom i) q ∈ interior Dom := by
      by_contra hzi
      have hzf : Function.invFunOn (Function.invFunOn chart spliceCylinder ∘ f)
          (crossSeamPage chart f Dom i) q ∈ frontier Dom := ⟨subset_closure hzDom, hzi⟩
      rw [hfrontier _ hzDom hfz, hψzq] at hzf
      rcases hzf with h | h
      · exact hq.2.1.ne' h
      · exact hq.2.2.ne h
    refine ⟨_, ⟨hzV, hzint⟩, hzint, q, ⟨⟨?_, ?_⟩, hq.2⟩, ?_⟩
    · rw [mem_singleton_iff.mp hq.1]
      exact ⟨ha1, ha2⟩
    · rw [mem_singleton_iff.mp hq.1]
      exact ⟨hb1, hb2⟩
    · exact (congrArg chart hψzq).symm.trans (Function.invFunOn_eq hfz)
  rcases hVconn.subset_or_subset hu₁ hu₂ hdisj hcover with hsub | hsub
  · have hSclosed : IsClosed (Dom ∩ f ⁻¹' (chart '' spliceCylinder)) :=
      hf.preimage_isClosed_of_isClosed hDom.isClosed hcylc
    have hVS : V ∩ Dom ⊆ Dom ∩ f ⁻¹' (chart '' spliceCylinder) := by
      rintro y ⟨hyV, hyDom⟩
      have hycl : y ∈ closure (V ∩ interior Dom) := by
        rw [mem_closure_iff_nhds]
        intro W hW
        have hy' : y ∈ closure (interior Dom) := hreg ⟨hyV, hyDom⟩
        obtain ⟨z, ⟨hzW, hzV⟩, hzint⟩ :=
          mem_closure_iff_nhds.mp hy' (W ∩ V) (Filter.inter_mem hW (hVo.mem_nhds hyV))
        exact ⟨z, hzW, hzV, hzint⟩
      refine closure_minimal (fun z hz => ?_) hSclosed hycl
      exact ⟨interior_subset hz.2, image_mono hBcyl (hsub hz).2⟩
    obtain ⟨y, hyV, hyDom, hyS⟩ := mem_closure_iff_nhds.mp hxw V (hVo.mem_nhds hxV)
    exact hyS (hVS ⟨hyV, hyDom⟩)
  · obtain ⟨z, hzV, hzu₁⟩ := hne
    exact disjoint_left.mp hdisj hzu₁ (hsub hzV)

end Wall

open RauzyN4.ReturningAnnulusSource

/-- The actual punctured source agrees with its already constructed
outer disk near every point outside the specified late circle. -/
theorem exists_local_disk_of_punctured_param
    {D P : Set Plane} {ψ : Source → Plane}
    (hψcap : IsPLHomeomorphOn ψ capped D)
    (hψ : IsPLHomeomorphOn ψ annulus P)
    {x : Plane} (hx : x ∈ P) (hxlate : x ∉ ψ '' late) :
    ∃ O : Set Plane, IsOpen O ∧ x ∈ O ∧ O ∩ D ⊆ P := by
  have htop : IsPLBall 2 top :=
    (isPLBall_stdSimplex 2).of_isPLHomeomorphOn
      ((isPLBall_stdSimplex 2).isPolyhedron.isPLHomeomorphOn_prod_const (1 : ℝ))
  have hcapClosed : IsClosed (ψ '' top) :=
    (htop.isPolyhedron.isCompact.image_of_continuousOn
      (hψcap.isPiecewiseAffineOn.continuousOn.mono subset_union_left)).isClosed
  have hxcap : x ∉ ψ '' top := by
    obtain ⟨p, hp, rfl⟩ := hψ.bijOn.surjOn hx
    rintro ⟨q, hq, hqp⟩
    have hqp' : q = p := hψcap.bijOn.injOn (Or.inl hq) (Or.inr hp) hqp
    have hpl : p ∈ late := ⟨hp.1, by rw [← hqp']; exact hq.2⟩
    exact hxlate ⟨p, hpl, rfl⟩
  refine ⟨(ψ '' top)ᶜ, hcapClosed.isOpen_compl, hxcap, ?_⟩
  intro z hz
  obtain ⟨p, hp, hpz⟩ := hψcap.bijOn.surjOn hz.2
  rcases hp with hp | hp
  · exact (hz.1 ⟨p, hp, hpz⟩).elim
  · rw [← hpz]
    exact hψ.bijOn.mapsTo hp

theorem subset_outer_disk_of_punctured_param
    {D P : Set Plane} {ψ : Source → Plane}
    (hψcap : IsPLHomeomorphOn ψ capped D)
    (hψ : IsPLHomeomorphOn ψ annulus P) : P ⊆ D := by
  rintro x hx
  obtain ⟨p, hp, rfl⟩ := hψ.bijOn.surjOn hx
  exact hψcap.bijOn.mapsTo (Or.inr hp)

/-- The wall condition on a real punctured disk follows from the
actual tube's avoidance of its late boundary image. -/
theorem crossSeamPage_wall_of_punctured_param
    {M : Type*} [TopologicalSpace M] [T2Space M]
    {chart : (ℝ × ℝ) × ℝ → M} {f : Plane → M} {Dom J₁ J₂ D : Set Plane}
    (hchart : ContinuousOn chart spliceCylinder) (hinjc : InjOn chart spliceCylinder)
    (hDom : IsCompact Dom) (hf : ContinuousOn f Dom)
    (hJ : Dom ∩ f ⁻¹' (chart '' spliceCore) = J₁ ∪ J₂) (hinj₁ : InjOn f J₁)
    (hsurj₁ : chart '' spliceCore ⊆ f '' J₁) {i : Fin 4}
    (huniq : ∀ x ∈ Dom, ∀ y ∈ Dom, f x = f y → f x ∈ chart '' crossOpenSheetOf i → x = y)
    (hsurj : chart '' crossOpenSheetOf i ⊆ f '' Dom)
    (hZ₁ : J₁ ⊆ crossSeamPage chart f Dom i)
    (hZ₂ : Disjoint J₂ (crossSeamPage chart f Dom i))
    (hopen : IsOpen (chart '' ((Ioo (-1 : ℝ) 1 ×ˢ Ioo (-1 : ℝ) 1) ×ˢ Ioo (0 : ℝ) 1)))
    (hfrontier : ∀ z ∈ Dom, f z ∈ chart '' spliceCylinder →
      (z ∈ frontier Dom ↔ ((Function.invFunOn chart spliceCylinder ∘ f) z).2 = 0 ∨
        ((Function.invFunOn chart spliceCylinder ∘ f) z).2 = 1))
    (hD : IsPLBall 2 D) {ψ : Source → Plane}
    (hψcap : IsPLHomeomorphOn ψ capped D)
    (hψ : IsPLHomeomorphOn ψ annulus Dom)
    (havoid : Disjoint (f '' (ψ '' late)) (chart '' spliceCylinder))
    {x : Plane} (hx : x ∈ crossSeamPage chart f Dom i)
    (hxw : x ∈ closure (Dom \ (Dom ∩ f ⁻¹' (chart '' spliceCylinder)))) :
    (Function.invFunOn chart spliceCylinder ∘ f) x ∈
      spliceSquareBoundary ×ˢ Icc (0 : ℝ) 1 := by
  have hxDom := crossSeamPage_subset (chart := chart) (f := f) hDom.isClosed i hx
  have hxTube : f x ∈ chart '' spliceCylinder :=
    image_mono (crossSheetOf_subset_spliceCylinder i)
      (crossSeamPage_subset_preimage hchart hDom.isClosed hf i hx).2
  have hxlate : x ∉ ψ '' late := fun hxlate =>
    Set.disjoint_left.mp havoid ⟨x, hxlate, rfl⟩ hxTube
  obtain ⟨O, hO, hxO, hOD⟩ := exists_local_disk_of_punctured_param hψcap hψ hxDom hxlate
  exact crossSeamPage_wall_of_local_disk hchart hinjc hDom hf hJ hinj₁ hsurj₁ huniq hsurj
    hZ₁ hZ₂ hopen hfrontier hD (subset_outer_disk_of_punctured_param hψcap hψ)
    hO hOD hxO hx hxw

end RauzyN4.AnnularCrossSeamWall

