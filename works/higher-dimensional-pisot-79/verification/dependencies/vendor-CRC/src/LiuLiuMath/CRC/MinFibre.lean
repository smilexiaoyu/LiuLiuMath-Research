import LiuLiuMath.CRC.Phase
import Mathlib.Topology.Baire.LocallyCompactRegular

/-! # Baire separation of all minimal fibres over some open subset -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set Filter Topology
variable {Y G : Type*} [MetricSpace Y] [MetricSpace G] [CompactSpace Y] [CompactSpace G]
  {c : ℕ}

def Spread (g : Y → G) (c : ℕ) (r : ℝ) : Set G :=
  {a | ∃ f : Fin c → Y, (∀ i, g (f i) = a) ∧ ∀ i j, i ≠ j → r ≤ dist (f i) (f j)}

theorem closed_spread (g : Y → G) (hg : Continuous g) (c : ℕ) (r : ℝ) :
    IsClosed (Spread g c r) := by
  let K := {p : G × (Fin c → Y) | (∀ i, g (p.2 i) = p.1) ∧
    ∀ i j, i ≠ j → r ≤ dist (p.2 i) (p.2 j)}
  have he : Spread g c r = Prod.fst '' K := by
    ext a
    constructor
    · rintro ⟨f,hf,h⟩
      exact ⟨(a,f),⟨hf,h⟩,rfl⟩
    · rintro ⟨⟨b,f⟩,⟨hf,h⟩,rfl⟩
      exact ⟨f,hf,h⟩
  rw [he]
  have hK : IsClosed K := by
    have all {ι : Type} (P : G × (Fin c → Y) → ι → Prop)
        (h : ∀ i, IsClosed {p | P p i}) : IsClosed {p | ∀ i, P p i} := by
      rw [show {p | ∀ i, P p i} = ⋂ i, {p | P p i} by ext; simp]
      exact isClosed_iInter h
    unfold K
    rw [ofPred_and]
    apply IsClosed.inter
    · apply all
      intro i
      exact isClosed_eq (hg.comp ((continuous_apply i).comp continuous_snd)) continuous_fst
    · apply all
      intro i
      apply all
      intro j
      by_cases he : i = j
      · simp [he]
      simp only [he, ne_eq,not_false_eq_true,true_implies]
      exact isClosed_le continuous_const (((continuous_apply i).comp continuous_snd).dist
        ((continuous_apply j).comp continuous_snd))
  exact (hK.isCompact.image continuous_fst).isClosed

theorem spread_open [Nonempty G] (g : Y → G) (hg : Continuous g)
    (lower : ∀ a, Nonempty (Fin c ↪ {y // g y = a})) :
    ∃ r : ℝ, 0 < r ∧ (interior (Spread g c r)).Nonempty := by
  let f := fun n : ℕ => 1 / ((n:ℝ)+1)
  have hu : (univ : Set G) ⊆ ⋃ n, Spread g c (f n) := by
    intro a _
    obtain ⟨e⟩ := lower a
    have h : ∀ᶠ n in atTop, ∀ i j, i ≠ j → f n ≤ dist (e i).val (e j).val := by
      apply eventually_all.mpr
      intro i
      apply eventually_all.mpr
      intro j
      by_cases he : i = j
      · exact Eventually.of_forall (fun _ h' => (h' he).elim)
      have hne : (e i).val ≠ (e j).val := fun eq => he (e.injective (Subtype.ext eq))
      filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (eventually_lt_nhds (dist_pos.mpr hne))] with n hn _
      exact hn.le
    obtain ⟨n,hn⟩ := h.exists
    exact mem_iUnion.mpr ⟨n,fun i => (e i).val,fun i => (e i).property,hn⟩
  by_contra! h
  apply not_isMeagre_of_isOpen isOpen_univ (univ_nonempty : (univ : Set G).Nonempty)
  apply IsMeagre.mono hu
  apply isMeagre_iUnion
  intro n
  apply IsNowhereDense.isMeagre
  rw [IsNowhereDense,(closed_spread g hg c (f n)).closure_eq]
  exact h (f n) (by unfold f;positivity)

/-- Having exactly c points in a fibre is stable under any bijection preserving
and reflecting equality of factors. -/
def ListsFibre (g : Y → G) (x : Fin c → Y) : Prop :=
  Function.Injective x ∧ (∀ i j, g (x i) = g (x j)) ∧
    ∀ i y, g y = g (x i) → ∃ j, x j = y

omit [MetricSpace Y] [MetricSpace G] [CompactSpace Y] [CompactSpace G] in
theorem ListsFibre.map {g : Y → G} {x : Fin c → Y} (h : ListsFibre g x)
    (p : Y → Y) (hp : Function.Bijective p)
    (he : ∀ a b, g (p a) = g (p b) ↔ g a = g b) :
    ListsFibre g (fun i => p (x i)) := by
  refine ⟨hp.1.comp h.1,fun i j => (he _ _).mpr (h.2.1 i j),?_⟩
  intro i y hy
  obtain ⟨z,rfl⟩ := hp.2 y
  obtain ⟨j,hj⟩ := h.2.2 i z ((he _ _).mp hy)
  exact ⟨j,congrArg p hj⟩

omit [MetricSpace G] [CompactSpace Y] [CompactSpace G] in
theorem ListsFibre.separation {g : Y → G} {x : Fin c → Y} (h : ListsFibre g x)
    {r : ℝ} (hr : 0 < r) (o : Fin c) (hs : g (x o) ∈ Spread g c r)
    (i j : Fin c) (hne : i ≠ j) : r ≤ dist (x i) (x j) := by
  obtain ⟨f,hf,hd⟩ := hs
  choose p hp using fun k => h.2.2 o _ (hf k)
  have inj : Function.Injective p := by
    intro a b e
    by_contra ne
    have d := hd a b ne
    rw [← hp,← hp,e,dist_self] at d
    exact hr.not_ge d
  have sur := Finite.surjective_of_injective inj
  obtain ⟨a,rfl⟩ := sur i
  obtain ⟨b,rfl⟩ := sur j
  rw [hp,hp]
  exact hd a b (fun e => hne (congrArg _ e))

end LiuLiuMath.CRC
