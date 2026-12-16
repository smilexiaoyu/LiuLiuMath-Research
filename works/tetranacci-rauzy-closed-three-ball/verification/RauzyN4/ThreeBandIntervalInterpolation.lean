import RauzyN4.IntervalCylinderFixedSection

/-!
Interpolate the two actual end interval maps in the outer two bands,
keeping the middle band and the whole marked central section fixed.
All three actual bands are preserved individually.
-/

noncomputable section
open Set Topology Classical
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.ThreeBandIntervalInterpolation

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

private abbrev J : Set ℝ := Icc (-1 : ℝ) 1

private theorem exists_on_height_interval
    {a b : ℝ} (hab : a < b) {u v : ℝ → ℝ}
    (hu : IsPLHomeomorphOn u J J) (hv : IsPLHomeomorphOn v J J)
    (hum : u (-1) = -1) (hu0 : u 0 = 0) (hup : u 1 = 1)
    (hvm : v (-1) = -1) (hv0 : v 0 = 0) (hvp : v 1 = 1) :
    ∃ Φ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Φ (J ×ˢ Icc a b) (J ×ˢ Icc a b) ∧
      (∀ x ∈ J, Φ (x, a) = (u x, a)) ∧
      (∀ x ∈ J, Φ (x, b) = (v x, b)) ∧
      ∀ t ∈ Icc a b, Φ (0, t) = (0, t) := by
  obtain ⟨Ψ, hΨ, hΨ0, hΨ1, -, hΨc, -⟩ :=
    IntervalCylinderFixedSection.exists_between_fixing_section
      (show (-1 : ℝ) < 0 from by norm_num) zero_lt_one hu hv hum hu0 hup hvm hv0 hvp
  obtain ⟨h, hh, hh0, hh1⟩ := exists_isPLHomeomorphOn_Icc_map_endpoints zero_lt_one hab
  let hi := Function.invFunOn h (Icc (0 : ℝ) 1)
  have hhi : IsPLHomeomorphOn hi (Icc a b) (Icc (0 : ℝ) 1) := hh.symm
  have hhia : hi a = 0 := by
    have he := hh.bijOn.invOn_invFunOn.1 (show (0 : ℝ) ∈ Icc 0 1 from by norm_num)
    rwa [hh0] at he
  have hhib : hi b = 1 := by
    have he := hh.bijOn.invOn_invFunOn.1 (show (1 : ℝ) ∈ Icc 0 1 from by norm_num)
    rwa [hh1] at he
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  let Φ : ℝ × ℝ → ℝ × ℝ := Prod.map id h ∘ Ψ ∘ Prod.map id hi
  refine ⟨Φ, ((hid.prodMap hhi).trans hΨ).trans (hid.prodMap hh), ?_, ?_, ?_⟩
  · intro x hx
    change Prod.map id h (Ψ (x, hi a)) = (u x, a)
    rw [hhia, hΨ0 x hx]
    exact Prod.ext rfl hh0
  · intro x hx
    change Prod.map id h (Ψ (x, hi b)) = (v x, b)
    rw [hhib, hΨ1 x hx]
    exact Prod.ext rfl hh1
  · intro t ht
    change Prod.map id h (Ψ (0, hi t)) = (0, t)
    rw [hΨc (hi t) (hhi.bijOn.mapsTo ht)]
    exact Prod.ext rfl (hh.bijOn.invOn_invFunOn.2 ht)

private theorem block_mem_iff
    {P Q : Set (ℝ × ℝ)} {Φ f : ℝ × ℝ → ℝ × ℝ}
    (hΦ : IsPLHomeomorphOn Φ P P) (hf : IsPLHomeomorphOn f Q Q)
    (hQP : Q ⊆ P) (hfix : EqOn Φ f Q) {p : ℝ × ℝ} (hp : p ∈ P) :
    Φ p ∈ Q ↔ p ∈ Q := by
  constructor
  · intro hΦp
    obtain ⟨q, hq, hqp⟩ := hf.bijOn.surjOn hΦp
    have heq : q = p := hΦ.bijOn.injOn (hQP hq) hp ((hfix hq).trans hqp)
    exact heq ▸ hq
  · intro hpQ
    rw [hfix hpQ]
    exact hf.bijOn.mapsTo hpQ

/-- The fixed middle band prevents later endpoint matching from
moving any of the four prescribed old boundary-band markings. -/
theorem exists_with_middle_fixed
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    {u v : ℝ → ℝ}
    (hu : IsPLHomeomorphOn u J J) (hv : IsPLHomeomorphOn v J J)
    (hum : u (-1) = -1) (hu0 : u 0 = 0) (hup : u 1 = 1)
    (hvm : v (-1) = -1) (hv0 : v 0 = 0) (hvp : v 1 = 1) :
    ∃ Φ : ℝ × ℝ → ℝ × ℝ,
      IsPLHomeomorphOn Φ (J ×ˢ Icc (0 : ℝ) 1) (J ×ˢ Icc (0 : ℝ) 1) ∧
      (∀ x ∈ J, Φ (x, 0) = (u x, 0)) ∧
      (∀ x ∈ J, Φ (x, 1) = (v x, 1)) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, Φ (0, t) = (0, t)) ∧
      EqOn Φ id (J ×ˢ Icc a b) ∧
      (∀ p ∈ J ×ˢ Icc (0 : ℝ) 1,
        (Φ p).2 ∈ Icc (0 : ℝ) a ↔ p.2 ∈ Icc (0 : ℝ) a) ∧
      (∀ p ∈ J ×ˢ Icc (0 : ℝ) 1,
        (Φ p).2 ∈ Icc a b ↔ p.2 ∈ Icc a b) ∧
      (∀ p ∈ J ×ˢ Icc (0 : ℝ) 1,
        (Φ p).2 ∈ Icc b 1 ↔ p.2 ∈ Icc b 1) ∧
      (∀ p ∈ J ×ˢ Icc (0 : ℝ) 1, (Φ p).2 = 0 ↔ p.2 = 0) ∧
      ∀ p ∈ J ×ˢ Icc (0 : ℝ) 1, (Φ p).2 = 1 ↔ p.2 = 1 := by
  have hid : IsPLHomeomorphOn (id : ℝ → ℝ) J J :=
    isHPolytope_Icc.isPolyhedron.isPLHomeomorphOn_id
  obtain ⟨L, hL, hL0, hLa, hLc⟩ := exists_on_height_interval ha hu hid hum hu0 hup rfl rfl rfl
  obtain ⟨R, hR, hRb, hR1, hRc⟩ :=
    exists_on_height_interval hb hid hv rfl rfl rfl hvm hv0 hvp
  let PL : Set (ℝ × ℝ) := J ×ˢ Icc (0 : ℝ) a
  let PM : Set (ℝ × ℝ) := J ×ˢ Icc a b
  let PR : Set (ℝ × ℝ) := J ×ˢ Icc b 1
  let P : Set (ℝ × ℝ) := J ×ˢ Icc (0 : ℝ) 1
  have hM : IsPLHomeomorphOn (id : ℝ × ℝ → ℝ × ℝ) PM PM :=
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron).isPLHomeomorphOn_id
  have hLMcompat : EqOn L id (PL ∩ PM) := by
    intro p hp
    have he : p.2 = a := le_antisymm hp.1.2.2 hp.2.2.1
    have hep : p = (p.1, a) := Prod.ext rfl he
    rw [hep, hLa p.1 hp.1.1]
    rfl
  have hLMmeet : SurjOn L (PL ∩ PM) (PL ∩ PM) := by
    intro p hp
    exact ⟨p, hp, hLMcompat hp⟩
  obtain ⟨LM, hLM, hLML, hLMM⟩ := exists_isPLHomeomorphOn_union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    hL hM hLMcompat hLMmeet
  have hPLM : PL ∪ PM = J ×ˢ Icc (0 : ℝ) b := by
    change (J ×ˢ Icc (0 : ℝ) a) ∪ (J ×ˢ Icc a b) = _
    rw [← prod_union, Icc_union_Icc_eq_Icc ha.le hab.le]
  rw [hPLM] at hLM
  have hLMRcompat : EqOn LM R ((J ×ˢ Icc (0 : ℝ) b) ∩ PR) := by
    intro p hp
    have he : p.2 = b := le_antisymm hp.1.2.2 hp.2.2.1
    have hep : p = (p.1, b) := Prod.ext rfl he
    have hpM : p ∈ PM := ⟨hp.1.1, he.symm ▸ ⟨hab.le, le_rfl⟩⟩
    rw [hLMM hpM, hep, hRb p.1 hp.1.1]
    rfl
  have hLMRmeet : SurjOn LM ((J ×ˢ Icc (0 : ℝ) b) ∩ PR)
      ((J ×ˢ Icc (0 : ℝ) b) ∩ PR) := by
    intro p hp
    have he : p.2 = b := le_antisymm hp.1.2.2 hp.2.2.1
    have hpM : p ∈ PM := ⟨hp.1.1, he.symm ▸ ⟨hab.le, le_rfl⟩⟩
    exact ⟨p, hp, hLMM hpM⟩
  obtain ⟨Φ, hΦ, hΦLM, hΦR⟩ := exists_isPLHomeomorphOn_union
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    (isHPolytope_Icc.isPolyhedron.prod isHPolytope_Icc.isPolyhedron)
    hLM hR hLMRcompat hLMRmeet
  have hPRall : (J ×ˢ Icc (0 : ℝ) b) ∪ PR = P := by
    change (J ×ˢ Icc (0 : ℝ) b) ∪ (J ×ˢ Icc b 1) = _
    rw [← prod_union, Icc_union_Icc_eq_Icc (ha.trans hab).le hb.le]
  rw [hPRall] at hΦ
  have hΦL : EqOn Φ L PL := fun p hp =>
    (hΦLM ⟨hp.1, hp.2.1, hp.2.2.trans hab.le⟩).trans (hLML hp)
  have hΦM : EqOn Φ id PM := fun p hp =>
    (hΦLM ⟨hp.1, ha.le.trans hp.2.1, hp.2.2⟩).trans (hLMM hp)
  have hPLP : PL ⊆ P := fun p hp => ⟨hp.1, hp.2.1, hp.2.2.trans (hab.trans hb).le⟩
  have hPMP : PM ⊆ P := fun p hp => ⟨hp.1, ha.le.trans hp.2.1, hp.2.2.trans hb.le⟩
  have hPRP : PR ⊆ P := fun p hp => ⟨hp.1, (ha.trans hab).le.trans hp.2.1, hp.2.2⟩
  have hΦ0 (x : ℝ) (hx : x ∈ J) : Φ (x, 0) = (u x, 0) :=
    (hΦL ⟨hx, le_rfl, ha.le⟩).trans (hL0 x hx)
  have hΦ1 (x : ℝ) (hx : x ∈ J) : Φ (x, 1) = (v x, 1) :=
    (hΦR ⟨hx, hb.le, le_rfl⟩).trans (hR1 x hx)
  refine ⟨Φ, hΦ, hΦ0, hΦ1, ?_, hΦM, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases hta : t ≤ a
    · exact (hΦL ⟨by norm_num, ht.1, hta⟩).trans (hLc t ⟨ht.1, hta⟩)
    · by_cases htb : t ≤ b
      · exact hΦM ⟨by norm_num, (lt_of_not_ge hta).le, htb⟩
      · exact (hΦR ⟨by norm_num, (lt_of_not_ge htb).le, ht.2⟩).trans
          (hRc t ⟨(lt_of_not_ge htb).le, ht.2⟩)
  · intro p hp
    have hmem := block_mem_iff hΦ hL hPLP hΦL hp
    exact ⟨fun hh => (hmem.mp ⟨(hΦ.bijOn.mapsTo hp).1, hh⟩).2,
      fun hh => (hmem.mpr ⟨hp.1, hh⟩).2⟩
  · intro p hp
    have hmem := block_mem_iff hΦ hM hPMP hΦM hp
    exact ⟨fun hh => (hmem.mp ⟨(hΦ.bijOn.mapsTo hp).1, hh⟩).2,
      fun hh => (hmem.mpr ⟨hp.1, hh⟩).2⟩
  · intro p hp
    have hmem := block_mem_iff hΦ hR hPRP hΦR hp
    exact ⟨fun hh => (hmem.mp ⟨(hΦ.bijOn.mapsTo hp).1, hh⟩).2,
      fun hh => (hmem.mpr ⟨hp.1, hh⟩).2⟩
  · intro p hp
    constructor
    · exact snd_eq_of_map_level hΦ hu (by norm_num) hΦ0 hp
    · intro he
      have hep : p = (p.1, 0) := Prod.ext rfl he
      rw [hep, hΦ0 p.1 hp.1]
  · intro p hp
    constructor
    · exact snd_eq_of_map_level hΦ hv (by norm_num) hΦ1 hp
    · intro he
      have hep : p = (p.1, 1) := Prod.ext rfl he
      rw [hep, hΦ1 p.1 hp.1]

end RauzyN4.ThreeBandIntervalInterpolation
