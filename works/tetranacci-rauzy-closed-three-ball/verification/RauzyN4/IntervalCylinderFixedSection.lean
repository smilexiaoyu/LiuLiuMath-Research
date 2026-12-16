import RauzyN4.PinnedLoopCompatible

/-!
Relative PL interpolation of interval maps, fixing a specified
interior vertical section pointwise.  The construction uses the paid
interval pseudo-isotopy on each of the two actual half rectangles.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.IntervalCylinderFixedSection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private theorem exists_rectangle_of_fixed_endpoints
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w (Icc a b) (Icc a b)) (hwa : w a = a) (hwb : w b = b) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Ψ (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc a b, Ψ (x, 0) = (x, 0)) ∧
      (∀ x ∈ Icc a b, Ψ (x, 1) = (w x, 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (a, t) = (a, t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ψ (b, t) = (b, t) := by
  obtain ⟨v, hv, hv0, hv1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints zero_lt_one hab
  let vi := Function.invFunOn v (Icc (0 : ℝ) 1)
  have hvi : IsPLHomeomorphOn vi (Icc a b) (Icc (0 : ℝ) 1) := hv.symm
  have hva : vi a = 0 := by
    have hh := hv.bijOn.invOn_invFunOn.1 (show (0 : ℝ) ∈ Icc 0 1 from by norm_num)
    rwa [hv0] at hh
  have hvb : vi b = 1 := by
    have hh := hv.bijOn.invOn_invFunOn.1 (show (1 : ℝ) ∈ Icc 0 1 from by norm_num)
    rwa [hv1] at hh
  let w' : ℝ → ℝ := vi ∘ w ∘ v
  have hw' : IsPLHomeomorphOn w' (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    (hv.trans hw).trans hvi
  have hw'0 : w' 0 = 0 := by
    change vi (w (v 0)) = 0
    rw [hv0, hwa, hva]
  have hw'1 : w' 1 = 1 := by
    change vi (w (v 1)) = 1
    rw [hv1, hwb, hvb]
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦl, hΦr⟩ :=
    exists_isPLHomeomorphOn_unitSquare_of_fixed_endpoints hw' hw'0 hw'1
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let Ψ : ℝ × ℝ → ℝ × ℝ := Prod.map v id ∘ Φ ∘ Prod.map vi id
  have hΨ : IsPLHomeomorphOn Ψ (Icc a b ×ˢ Icc (0 : ℝ) 1)
      (Icc a b ×ˢ Icc (0 : ℝ) 1) :=
    ((hvi.prodMap hid).trans hΦ).trans (hv.prodMap hid)
  refine ⟨Ψ, hΨ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change Prod.map v id (Φ (vi x, 0)) = (x, 0)
    rw [hΦ0 (vi x) (hvi.bijOn.mapsTo hx)]
    exact Prod.ext (hv.bijOn.invOn_invFunOn.2 hx) rfl
  · intro x hx
    change Prod.map v id (Φ (vi x, 1)) = (w x, 1)
    rw [hΦ1 (vi x) (hvi.bijOn.mapsTo hx)]
    apply Prod.ext
    · change v (vi (w (v (vi x)))) = w x
      rw [hv.bijOn.invOn_invFunOn.2 hx,
        hv.bijOn.invOn_invFunOn.2 (hw.bijOn.mapsTo hx)]
    · rfl
  · intro t ht
    change Prod.map v id (Φ (vi a, t)) = (a, t)
    rw [hva, hΦl t ht]
    exact Prod.ext hv0 rfl
  · intro t ht
    change Prod.map v id (Φ (vi b, t)) = (b, t)
    rw [hvb, hΦr t ht]
    exact Prod.ext hv1 rfl

private theorem strictMonoOn_of_fixed_endpoints
    {a b : ℝ} (hab : a < b) {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w (Icc a b) (Icc a b)) (hwa : w a = a) (hwb : w b = b) :
    StrictMonoOn w (Icc a b) := by
  rcases ContinuousOn.strictMonoOn_of_injOn_Icc' hab.le
    hw.isPiecewiseAffineOn.continuousOn hw.bijOn.injOn with h | h
  · exact h
  · have hh := h ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab
    rw [hwa, hwb] at hh
    exact False.elim (not_lt_of_ge hab.le hh)

/-- Both halves of the interval are preserved by a PL homeomorphism
fixing the two endpoints and the specified interior point. -/
private theorem restrict_halves
    {a c b : ℝ} (hac : a < c) (hcb : c < b) {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w (Icc a b) (Icc a b))
    (hwa : w a = a) (hwc : w c = c) (hwb : w b = b) :
    IsPLHomeomorphOn w (Icc a c) (Icc a c) ∧
      IsPLHomeomorphOn w (Icc c b) (Icc c b) := by
  have hmono := strictMonoOn_of_fixed_endpoints (hac.trans hcb) hw hwa hwb
  have hcl : c ∈ Icc a b := ⟨hac.le, hcb.le⟩
  have hl : Icc a c ⊆ Icc a b := fun _ hx => ⟨hx.1, hx.2.trans hcb.le⟩
  have hr : Icc c b ⊆ Icc a b := fun _ hx => ⟨hac.le.trans hx.1, hx.2⟩
  constructor
  · refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isHPolytope_Icc.isPolyhedron
        (hw.isPiecewiseAffineOn.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron hl) ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨(hw.bijOn.mapsTo (hl hx)).1, ?_⟩
      exact (hmono.monotoneOn (hl hx) hcl hx.2).trans_eq hwc
    · exact hw.bijOn.injOn.mono hl
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hw.bijOn.surjOn (hl hy)
      refine ⟨x, ⟨hx.1, ?_⟩, hxy⟩
      by_contra hxc
      have hh := hmono hcl hx (lt_of_not_ge hxc)
      rw [hwc, hxy] at hh
      exact not_lt_of_ge hy.2 hh
  · refine isPLHomeomorphOn_of_isPiecewiseAffineOn_of_bijOn
      isHPolytope_Icc.isPolyhedron
        (hw.isPiecewiseAffineOn.mono_of_isPolyhedron isHPolytope_Icc.isPolyhedron hr) ⟨?_, ?_, ?_⟩
    · intro x hx
      refine ⟨?_, (hw.bijOn.mapsTo (hr hx)).2⟩
      exact hwc ▸ hmono.monotoneOn hcl (hr hx) hx.1
    · exact hw.bijOn.injOn.mono hr
    · intro y hy
      obtain ⟨x, hx, hxy⟩ := hw.bijOn.surjOn (hr hy)
      refine ⟨x, ⟨?_, hx.2⟩, hxy⟩
      by_contra hcx
      have hh := hmono hx hcl (lt_of_not_ge hcx)
      rw [hxy, hwc] at hh
      exact not_lt_of_ge hy.1 hh

/-- The interpolation fixes the whole prescribed vertical section,
not only its two endpoints. -/
theorem exists_fixing_section
    {a c b : ℝ} (hac : a < c) (hcb : c < b) {w : ℝ → ℝ}
    (hw : IsPLHomeomorphOn w (Icc a b) (Icc a b))
    (hwa : w a = a) (hwc : w c = c) (hwb : w b = b) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Ψ (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc a b, Ψ (x, 0) = (x, 0)) ∧
      (∀ x ∈ Icc a b, Ψ (x, 1) = (w x, 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (a, t) = (a, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (c, t) = (c, t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ψ (b, t) = (b, t) := by
  obtain ⟨hwl, hwr⟩ := restrict_halves hac hcb hw hwa hwc hwb
  obtain ⟨L, hL, hL0, hL1, hLa, hLc⟩ :=
    exists_rectangle_of_fixed_endpoints hac hwl hwa hwc
  obtain ⟨R, hR, hR0, hR1, hRc, hRb⟩ :=
    exists_rectangle_of_fixed_endpoints hcb hwr hwc hwb
  let PL : Set (ℝ × ℝ) := Icc a c ×ˢ Icc (0 : ℝ) 1
  let PR : Set (ℝ × ℝ) := Icc c b ×ˢ Icc (0 : ℝ) 1
  have hcompat : EqOn L R (PL ∩ PR) := by
    intro p hp
    have hpc : p.1 = c := le_antisymm hp.1.1.2 hp.2.1.1
    have he : p = (c, p.2) := Prod.ext hpc rfl
    rw [he, hLc p.2 hp.1.2, hRc p.2 hp.2.2]
  have hmeet : SurjOn L (PL ∩ PR) (PL ∩ PR) := by
    intro p hp
    have hpc : p.1 = c := le_antisymm hp.1.1.2 hp.2.1.1
    have he : p = (c, p.2) := Prod.ext hpc rfl
    exact ⟨p, hp, by rw [he, hLc p.2 hp.1.2]⟩
  obtain ⟨Ψ, hΨ, hΨL, hΨR⟩ := exists_isPLHomeomorphOn_union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron) hL hR hcompat hmeet
  have hunion : PL ∪ PR = Icc a b ×ˢ Icc (0 : ℝ) 1 := by
    change (Icc a c ×ˢ Icc (0 : ℝ) 1) ∪ (Icc c b ×ˢ Icc (0 : ℝ) 1) = _
    rw [← union_prod, Icc_union_Icc_eq_Icc hac.le hcb.le]
  rw [hunion] at hΨ
  refine ⟨Ψ, hΨ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases le_total x c with hxc | hcx
    · exact (hΨL ⟨⟨hx.1, hxc⟩, by norm_num⟩).trans (hL0 x ⟨hx.1, hxc⟩)
    · exact (hΨR ⟨⟨hcx, hx.2⟩, by norm_num⟩).trans (hR0 x ⟨hcx, hx.2⟩)
  · intro x hx
    rcases le_total x c with hxc | hcx
    · exact (hΨL ⟨⟨hx.1, hxc⟩, by norm_num⟩).trans (hL1 x ⟨hx.1, hxc⟩)
    · exact (hΨR ⟨⟨hcx, hx.2⟩, by norm_num⟩).trans (hR1 x ⟨hcx, hx.2⟩)
  · intro t ht
    exact (hΨL ⟨⟨le_rfl, hac.le⟩, ht⟩).trans (hLa t ht)
  · intro t ht
    exact (hΨL ⟨⟨hac.le, le_rfl⟩, ht⟩).trans (hLc t ht)
  · intro t ht
    exact (hΨR ⟨⟨hcb.le, le_rfl⟩, ht⟩).trans (hRb t ht)

/-- Interpolate two independently prescribed interval maps while
fixing their common marked point throughout the entire rectangle. -/
theorem exists_between_fixing_section
    {a c b : ℝ} (hac : a < c) (hcb : c < b) {u v : ℝ → ℝ}
    (hu : IsPLHomeomorphOn u (Icc a b) (Icc a b))
    (hv : IsPLHomeomorphOn v (Icc a b) (Icc a b))
    (hua : u a = a) (huc : u c = c) (hub : u b = b)
    (hva : v a = a) (hvc : v c = c) (hvb : v b = b) :
    ∃ Ψ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Ψ (Icc a b ×ˢ Icc (0 : ℝ) 1) (Icc a b ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Icc a b, Ψ (x, 0) = (u x, 0)) ∧
      (∀ x ∈ Icc a b, Ψ (x, 1) = (v x, 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (a, t) = (a, t)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Ψ (c, t) = (c, t)) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Ψ (b, t) = (b, t) := by
  let ui := Function.invFunOn u (Icc a b)
  let w : ℝ → ℝ := v ∘ ui
  have hw : IsPLHomeomorphOn w (Icc a b) (Icc a b) := hu.symm.trans hv
  have hfix (x : ℝ) (hx : x ∈ Icc a b) (hux : u x = x) (hvx : v x = x) : w x = x := by
    have hi := hu.bijOn.invOn_invFunOn.1 hx
    rw [hux] at hi
    change ui x = x at hi
    change v (ui x) = x
    rw [hi, hvx]
  obtain ⟨Φ, hΦ, hΦ0, hΦ1, hΦa, hΦc, hΦb⟩ := exists_fixing_section hac hcb hw
    (hfix a ⟨le_rfl, (hac.trans hcb).le⟩ hua hva)
    (hfix c ⟨hac.le, hcb.le⟩ huc hvc)
    (hfix b ⟨(hac.trans hcb).le, le_rfl⟩ hub hvb)
  let Ψ : ℝ × ℝ → ℝ × ℝ := Φ ∘ Prod.map u id
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  refine ⟨Ψ, (hu.prodMap hid).trans hΦ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact hΦ0 (u x) (hu.bijOn.mapsTo hx)
  · intro x hx
    change Φ (u x, 1) = (v x, 1)
    rw [hΦ1 (u x) (hu.bijOn.mapsTo hx)]
    apply Prod.ext
    · change v (Function.invFunOn u (Icc a b) (u x)) = v x
      rw [hu.bijOn.invOn_invFunOn.1 hx]
    · rfl
  · intro t ht
    change Φ (u a, t) = (a, t)
    rw [hua, hΦa t ht]
  · intro t ht
    change Φ (u c, t) = (c, t)
    rw [huc, hΦc t ht]
  · intro t ht
    change Φ (u b, t) = (b, t)
    rw [hub, hΦb t ht]

end RauzyN4.IntervalCylinderFixedSection
