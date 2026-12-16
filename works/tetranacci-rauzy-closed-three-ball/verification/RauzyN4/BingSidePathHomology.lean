import DifferentialGeometry.Topology.Homology.DirectedUnion
import DifferentialGeometry.Topology.Homology.MayerVietorisExactness
import DifferentialGeometry.Topology.Homology.SpherePuncture
import DifferentialGeometry.Topology.VanKampen.CoveredPath
import Mathlib.Tactic

/-!
Proof development, 2026-11-16. Verification status is recorded in the checkpoint receipts.
This file constructs the interval-times-compact-space complement dimension drop.
No general sphere straightening or completed side-path construction is asserted here.
Both homology degrees n and n+1 on the actual slices are required.
-/

noncomputable section
open Set Metric CategoryTheory Topology
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open DifferentialGeometry.Topology.VanKampen
open scoped unitInterval ContinuousMap

namespace RauzyN4.BingSidePathHomology

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

/-- The actual inclusion of complements, with the original ambient points. -/
def complInclusion {A B : Set X} (hAB : A ⊆ B) : C(↥(Bᶜ), ↥(Aᶜ)) :=
  ContinuousMap.inclusion (compl_subset_compl.mpr hAB)

theorem complInclusion_comp {A B M : Set X} (hAB : A ⊆ B) (hBM : B ⊆ M) :
    (complInclusion hAB).comp (complInclusion hBM) = complInclusion (hAB.trans hBM) := rfl

def VanishesOn (n : ℕ) {M : Set X} (α : integralSingularHomology n ↥(Mᶜ))
    (A : Set X) (hAM : A ⊆ M) : Prop :=
  integralSingularHomologyMap n (complInclusion hAM) α = 0

theorem VanishesOn.mono (n : ℕ) {M A B : Set X}
    {α : integralSingularHomology n ↥(Mᶜ)} {hBM : B ⊆ M}
    (h : VanishesOn n α B hBM) (hAB : A ⊆ B) :
    VanishesOn n α A (hAB.trans hBM) := by
  unfold VanishesOn at h ⊢
  rw [← complInclusion_comp hAB hBM, integralSingularHomologyMap_comp,
    LinearMap.comp_apply, h, map_zero]

private theorem vanishesOn_congr_set (n : ℕ) {M A B : Set X}
    (α : integralSingularHomology n ↥(Mᶜ))
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : A = B)
    (h : VanishesOn n α A hAM) : VanishesOn n α B hBM := by
  cases hAB
  exact h

/-- The actual MV difference map is injective when the previous homology group vanishes. -/
theorem mv_intersection_class_eq_zero (n : ℕ) (s t : Set X)
    (hs : IsOpen s) (ht : IsOpen t) (hcover : ∀ x : X, x ∈ s ∨ x ∈ t)
    (hH : Subsingleton (integralSingularHomology (n + 1) X))
    (α : integralSingularHomology n ↥(s ∩ t))
    (hsα : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) α = 0)
    (htα : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) α = 0) :
    α = 0 := by
  have hdiff : singularMayerVietorisDifferenceMap integralSingularCoefficients
      (TopCat.of X) s t n α = 0 := by
    change (integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) α,
      -integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) α) = (0, 0)
    simp only [hsα, htα, neg_zero]
  obtain ⟨β, hβ⟩ :=
    (singularMayerVietoris_exact_difference integralSingularCoefficients
      (TopCat.of X) s t hs ht hcover n α).mp hdiff
  have hβ0 : β = 0 := hH.elim _ _
  rw [hβ0, map_zero] at hβ
  exact hβ.symm

/-- Two actual closed pieces can be joined.  The only intersection input is H_(n+1). -/
theorem VanishesOn.union [T2Space X] (n : ℕ) {M A B : Set X}
    (α : integralSingularHomology n ↥(Mᶜ)) (hAM : A ⊆ M) (hBM : B ⊆ M)
    (hA : IsClosed A) (hB : IsClosed B)
    (hH : Subsingleton (integralSingularHomology (n + 1) ↥((A ∩ B)ᶜ)))
    (hαA : VanishesOn n α A hAM) (hαB : VanishesOn n α B hBM) :
    VanishesOn n α (A ∪ B) (union_subset hAM hBM) := by
  let Z := ↥((A ∩ B)ᶜ)
  let s : Set Z := Subtype.val ⁻¹' Aᶜ
  let t : Set Z := Subtype.val ⁻¹' Bᶜ
  have hs : IsOpen s := hA.isOpen_compl.preimage continuous_subtype_val
  have ht : IsOpen t := hB.isOpen_compl.preimage continuous_subtype_val
  have hcover : ∀ z : Z, z ∈ s ∨ z ∈ t := by
    intro z
    change z.val ∉ A ∨ z.val ∉ B
    exact not_and_or.mp z.property
  let e : C(↥((A ∪ B)ᶜ), ↥(s ∩ t)) :=
    ⟨fun x => ⟨⟨x.val, fun hx => x.property (Or.inl hx.1)⟩,
      ⟨fun hx => x.property (Or.inl hx), fun hx => x.property (Or.inr hx)⟩⟩,
      by fun_prop⟩
  let r : C(↥(s ∩ t), ↥((A ∪ B)ᶜ)) :=
    ⟨fun x => ⟨x.val.val, fun hx => hx.elim x.property.1 x.property.2⟩,
      ((continuous_subtype_val : Continuous (Subtype.val : Z → X)).comp
        (continuous_subtype_val : Continuous (Subtype.val : ↥(s ∩ t) → Z))).subtype_mk _⟩
  let a : C(↥(Aᶜ), s) :=
    ⟨fun x => ⟨⟨x.val, fun hx => x.property hx.1⟩, x.property⟩, by fun_prop⟩
  let b : C(↥(Bᶜ), t) :=
    ⟨fun x => ⟨⟨x.val, fun hx => x.property hx.2⟩, x.property⟩, by fun_prop⟩
  let β := integralSingularHomologyMap n
    (complInclusion (union_subset hAM hBM)) α
  let γ := integralSingularHomologyMap n e β
  have hγs : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)) γ = 0 := by
    have hcomp :
        ((ContinuousMap.inclusion (inter_subset_left : s ∩ t ⊆ s)).comp e).comp
          (complInclusion (union_subset hAM hBM)) =
        a.comp (complInclusion hAM) := rfl
    change integralSingularHomologyMap n _
      (integralSingularHomologyMap n e
        (integralSingularHomologyMap n _ α)) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hcomp,
      integralSingularHomologyMap_comp, LinearMap.comp_apply]
    have hα0 : integralSingularHomologyMap n (complInclusion hAM) α = 0 := hαA
    rw [hα0, map_zero]
  have hγt : integralSingularHomologyMap n
      (ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)) γ = 0 := by
    have hcomp :
        ((ContinuousMap.inclusion (inter_subset_right : s ∩ t ⊆ t)).comp e).comp
          (complInclusion (union_subset hAM hBM)) =
        b.comp (complInclusion hBM) := rfl
    change integralSingularHomologyMap n _
      (integralSingularHomologyMap n e
        (integralSingularHomologyMap n _ α)) = 0
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp,
      ← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hcomp,
      integralSingularHomologyMap_comp, LinearMap.comp_apply]
    have hα0 : integralSingularHomologyMap n (complInclusion hBM) α = 0 := hαB
    rw [hα0, map_zero]
  have hγ : γ = 0 := mv_intersection_class_eq_zero n s t hs ht hcover hH γ hγs hγt
  have hre : r.comp e = ContinuousMap.id _ := rfl
  change β = 0
  calc
    β = integralSingularHomologyMap n (ContinuousMap.id _) β := by
      rw [integralSingularHomologyMap_id]; rfl
    _ = integralSingularHomologyMap n r γ := by
      rw [← hre, integralSingularHomologyMap_comp]; rfl
    _ = 0 := by rw [hγ, map_zero]

/-- Image of an actual closed or open parameter strip. -/
def strip (f : C(unitInterval × Y, X)) (A : Set unitInterval) : Set X :=
  f '' (A ×ˢ (univ : Set Y))

theorem strip_mono (f : C(unitInterval × Y, X)) {A B : Set unitInterval} (h : A ⊆ B) :
    strip f A ⊆ strip f B := image_mono (prod_mono h subset_rfl)

theorem strip_subset_range (f : C(unitInterval × Y, X)) (A : Set unitInterval) :
    strip f A ⊆ range f := image_subset_range _ _

@[simp] theorem strip_univ (f : C(unitInterval × Y, X)) : strip f univ = range f := by
  simp [strip]

theorem strip_union (f : C(unitInterval × Y, X)) (A B : Set unitInterval) :
    strip f (A ∪ B) = strip f A ∪ strip f B := by
  simp only [strip, union_prod, image_union]

theorem strip_inter (f : C(unitInterval × Y, X)) (hf : Function.Injective f)
    (A B : Set unitInterval) : strip f (A ∩ B) = strip f A ∩ strip f B := by
  ext x
  constructor
  · rintro ⟨z, ⟨⟨hzA, hzB⟩, hzY⟩, rfl⟩
    exact ⟨⟨z, ⟨hzA, hzY⟩, rfl⟩, ⟨z, ⟨hzB, hzY⟩, rfl⟩⟩
  · rintro ⟨⟨z, hz, rfl⟩, ⟨w, hw, hweq⟩⟩
    have hwz : w = z := hf hweq
    subst w
    exact ⟨z, ⟨⟨hz.1, hw.1⟩, hz.2⟩, rfl⟩

theorem strip_singleton (f : C(unitInterval × Y, X)) (t : unitInterval) :
    strip f {t} = range (fun y => f (t, y)) := by
  ext x
  constructor
  · rintro ⟨⟨s, y⟩, ⟨hs, _⟩, rfl⟩
    rcases hs with rfl
    exact ⟨y, rfl⟩
  · rintro ⟨y, rfl⟩
    exact ⟨(t, y), ⟨rfl, mem_univ _⟩, rfl⟩

theorem isClosed_strip [T2Space X] [CompactSpace Y]
    (f : C(unitInterval × Y, X)) {A : Set unitInterval} (hA : IsClosed A) :
    IsClosed (strip f A) :=
  ((hA.isCompact.prod isCompact_univ).image f.continuous).isClosed

/-- A class killed in the actual slice complement is killed in a small closed strip complement. -/
theorem exists_vanishing_closed_strip [T2Space X] [CompactSpace Y]
    (f : C(unitInterval × Y, X)) (hf : Function.Injective f) (n : ℕ)
    (α : integralSingularHomology n ↥((range f)ᶜ)) (t : unitInterval)
    (hH : Subsingleton (integralSingularHomology n ↥((strip f {t})ᶜ))) :
    ∃ δ : ℝ, 0 < δ ∧
      VanishesOn n α (strip f (closedBall t δ)) (strip_subset_range f _) := by
  let Z := ↥((strip f {t})ᶜ)
  let radius : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  let B : ℕ → Set X := fun k => strip f (closedBall t (radius k))
  let U : ℕ → Set Z := fun k => Subtype.val ⁻¹' (B k)ᶜ
  have hU : ∀ k, IsOpen (U k) := fun k =>
    (isClosed_strip f isClosed_closedBall).isOpen_compl.preimage continuous_subtype_val
  have hrad : Antitone radius := by
    intro i j hij
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)
  have hmono : Monotone U := by
    intro i j hij z hz
    exact fun hzj => hz (strip_mono f (closedBall_subset_closedBall (hrad hij)) hzj)
  have hdir : Directed (· ⊆ ·) U := hmono.directed_le
  have hcover : ⋃ k, U k = univ := by
    apply eq_univ_of_forall
    intro z
    by_cases hz : z.val ∈ range f
    · obtain ⟨⟨s, y⟩, hs⟩ := hz
      have hst : s ≠ t := by
        intro heq
        apply z.property
        exact ⟨(s, y), ⟨heq, mem_univ _⟩, hs⟩
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (K := ℝ) (dist_pos.mpr hst)
      apply mem_iUnion.mpr
      refine ⟨k, ?_⟩
      rintro ⟨⟨s', y'⟩, ⟨hs', _⟩, heq⟩
      have hss' : s' = s := congrArg Prod.fst (hf (heq.trans hs.symm))
      have hbound : dist s t ≤ radius k := by simpa [hss', mem_closedBall] using hs'
      exact (not_lt_of_ge hbound) (by simpa [radius] using hk)
    · exact mem_iUnion.mpr ⟨0, fun h => hz (strip_subset_range f _ h)⟩
  let base : C(↥((range f)ᶜ), U 0) :=
    ⟨fun x => ⟨⟨x.val, fun hx => x.property (strip_subset_range f _ hx)⟩,
      fun hx => x.property (strip_subset_range f _ hx)⟩, by fun_prop⟩
  let β := integralSingularHomologyMap n base α
  have hβ : integralSingularHomologyMap n (singularSubspaceInclusion (U 0)) β = 0 :=
    hH.elim _ _
  obtain ⟨j, h0j, hj⟩ :=
    exists_integralSingularHomologyMap_inclusion_eq_zero_of_directed_open_cover
      n U hU hdir hcover 0 β hβ
  let project : C(U j, ↥((B j)ᶜ)) :=
    ⟨fun x => ⟨x.val.val, x.property⟩,
      ((continuous_subtype_val : Continuous (Subtype.val : Z → X)).comp
        (continuous_subtype_val : Continuous (Subtype.val : ↥(U j) → Z))).subtype_mk _⟩
  have hcomp : project.comp ((ContinuousMap.inclusion h0j).comp base) =
      complInclusion (strip_subset_range f (closedBall t (radius j))) := rfl
  refine ⟨radius j, by dsimp [radius]; positivity, ?_⟩
  unfold VanishesOn
  rw [← hcomp, integralSingularHomologyMap_comp, LinearMap.comp_apply,
    integralSingularHomologyMap_comp, LinearMap.comp_apply]
  change integralSingularHomologyMap n project
    (integralSingularHomologyMap n (ContinuousMap.inclusion h0j) β) = 0
  rw [hj, map_zero]

/-- A genuine arbitrary open cover of the parameter interval admits a uniform finite grid. -/
theorem exists_grid_subordinate {ι : Type} (V : ι → Set unitInterval)
    (hV : ∀ i, IsOpen (V i)) (hcover : (univ : Set unitInterval) ⊆ ⋃ i, V i) :
    ∃ N : ℕ, ∃ hN : 0 < N, ∀ i : Fin N, ∃ j : ι,
      Icc (standardTime N i.castSucc) (standardTime N i.succ) ⊆ V j := by
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric (s := (univ : Set unitInterval))
      isCompact_univ hV hcover
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (K := ℝ) hδ
  let N := m + 1
  have hN : 0 < N := Nat.succ_pos m
  have hmesh : 1 / (N : ℝ) < δ := by simpa [N] using hm
  refine ⟨N, hN, ?_⟩
  intro i
  obtain ⟨j, hj⟩ := hball (standardTime N i.castSucc) (mem_univ _)
  refine ⟨j, ?_⟩
  intro t ht
  apply hj
  rw [mem_ball]
  simpa [dist_comm] using
    (DifferentialGeometry.Topology.VanKampen.Path.dist_standardTime_le hN i t ht).trans_lt hmesh

private theorem interval_union {a b : unitInterval} (hab : a ≤ b) :
    Icc (0 : unitInterval) a ∪ Icc a b = Icc 0 b := by
  ext t
  simp only [mem_union, mem_Icc]
  constructor
  · intro h
    exact h.elim (fun h => ⟨h.1, h.2.trans hab⟩)
      (fun h => ⟨(show (0 : unitInterval) ≤ a from bot_le).trans h.1, h.2⟩)
  · intro h
    rcases le_total t a with hta | hat
    · exact Or.inl ⟨h.1, hta⟩
    · exact Or.inr ⟨hat, h.2⟩

private theorem interval_inter {a b : unitInterval} (hab : a ≤ b) :
    Icc (0 : unitInterval) a ∩ Icc a b = {a} := by
  ext t
  simp only [mem_inter_iff, mem_Icc, mem_singleton_iff]
  constructor
  · intro h
    exact le_antisymm h.1.2 h.2.1
  · rintro rfl
    exact ⟨⟨bot_le, le_rfl⟩, ⟨le_rfl, hab⟩⟩

/-- The actual interval-times-compact-space dimension drop.
The hypotheses concern only the lower-dimensional slices, never the whole image.
-/
theorem complement_homology_subsingleton_of_slices [T2Space X] [CompactSpace Y]
    (f : C(unitInterval × Y, X)) (hf : IsEmbedding f) (n : ℕ)
    (hSlice : ∀ t : unitInterval,
      Subsingleton (integralSingularHomology n ↥((range (fun y => f (t, y)))ᶜ)) ∧
      Subsingleton (integralSingularHomology (n + 1) ↥((range (fun y => f (t, y)))ᶜ))) :
    Subsingleton (integralSingularHomology n ↥((range f)ᶜ)) := by
  classical
  have hzero : ∀ α : integralSingularHomology n ↥((range f)ᶜ), α = 0 := by
    intro α
    have hLocal : ∀ t : unitInterval, ∃ δ : ℝ, 0 < δ ∧
        VanishesOn n α (strip f (closedBall t δ)) (strip_subset_range f _) := by
      intro t
      apply exists_vanishing_closed_strip f hf.injective n α t
      exact Eq.mpr (congrArg
        (fun A : Set X => Subsingleton (integralSingularHomology n ↥(Aᶜ)))
        (strip_singleton f t)) (hSlice t).1
    choose δ hδ hvan using hLocal
    obtain ⟨N, hN, hgrid⟩ := exists_grid_subordinate (fun t => ball t (δ t))
      (fun _ => isOpen_ball) (by
        intro t _
        exact mem_iUnion.mpr ⟨t, mem_ball_self (hδ t)⟩)
    have hpiece (i : Fin N) : VanishesOn n α
        (strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)))
        (strip_subset_range f _) := by
      obtain ⟨t, ht⟩ := hgrid i
      exact VanishesOn.mono n (hvan t) (strip_mono f (ht.trans ball_subset_closedBall))
    have hprefix : ∀ i : Fin (N + 1), VanishesOn n α
        (strip f (Icc (0 : unitInterval) (standardTime N i)))
        (strip_subset_range f _) := by
      intro i
      induction i using Fin.induction with
      | zero =>
          have hbase := (hSlice (0 : unitInterval)).1
          have hsets : strip f (Icc (0 : unitInterval) (standardTime N 0)) =
              range (fun y => f (0, y)) := by
            rw [standardTime_zero, Icc_self, strip_singleton]
          unfold VanishesOn
          exact (show Subsingleton (integralSingularHomology n
            ↥((strip f (Icc (0 : unitInterval) (standardTime N 0)))ᶜ)) by
              rw [hsets]; exact hbase).elim _ _
      | succ i ih =>
          have hle := standardTime_castSucc_le_succ hN i
          have hint : strip f (Icc (0 : unitInterval) (standardTime N i.castSucc)) ∩
              strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)) =
              range (fun y => f (standardTime N i.castSucc, y)) := by
            rw [← strip_inter f hf.injective, interval_inter hle, strip_singleton]
          have hH : Subsingleton (integralSingularHomology (n + 1)
              ↥((strip f (Icc (0 : unitInterval) (standardTime N i.castSucc)) ∩
               strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)))ᶜ)) := by
            rw [hint]
            exact (hSlice (standardTime N i.castSucc)).2
          have hcombine := VanishesOn.union n α
            (strip_subset_range f _) (strip_subset_range f _)
            (isClosed_strip f isClosed_Icc) (isClosed_strip f isClosed_Icc)
            hH ih (hpiece i)
          have hunion : strip f (Icc (0 : unitInterval) (standardTime N i.castSucc)) ∪
              strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)) =
              strip f (Icc (0 : unitInterval) (standardTime N i.succ)) := by
            rw [← strip_union, interval_union hle]
          simpa only [hunion] using hcombine
    have hfull := hprefix (Fin.last N)
    have hsets : strip f (Icc (0 : unitInterval) (standardTime N (Fin.last N))) = range f := by
      rw [standardTime_last hN]
      have hi : Icc (0 : unitInterval) 1 = univ := by
        ext t
        simp only [mem_Icc, mem_univ, iff_true]
        exact ⟨bot_le, le_top⟩
      rw [hi, strip_univ]
    have hfull' : VanishesOn n α (range f) subset_rfl :=
      vanishesOn_congr_set n α (strip_subset_range f _) subset_rfl hsets hfull
    unfold VanishesOn at hfull'
    have hid : complInclusion (show range f ⊆ range f from subset_rfl) =
        ContinuousMap.id ↥((range f)ᶜ) := rfl
    simpa only [hid, integralSingularHomologyMap_id, LinearMap.id_apply] using hfull'
  exact ⟨fun α β => by rw [hzero α, hzero β]⟩

/-- Actual arcs inherit positive-degree complement vanishing from point complements. -/
theorem arc_complement_homology_subsingleton [T2Space X]
    (f : C(unitInterval, X)) (hf : IsEmbedding f) (n : ℕ)
    (hPoint : ∀ x : X, ∀ k : ℕ,
      Subsingleton (integralSingularHomology (k + 1) ↥(({x} : Set X)ᶜ))) :
    Subsingleton (integralSingularHomology (n + 1) ↥((range f)ᶜ)) := by
  let F : C(unitInterval × PUnit, X) :=
    ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
  have hF : Function.Injective F := by
    intro a b h
    apply Prod.ext
    · exact hf.injective h
    · exact Subsingleton.elim _ _
  have hFembedding : IsEmbedding F := (F.continuous.isClosedEmbedding hF).isEmbedding
  have hs (t : unitInterval) : range (fun y : PUnit => F (t, y)) = {f t} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · rintro rfl
      exact ⟨PUnit.unit, rfl⟩
  have h := complement_homology_subsingleton_of_slices F hFembedding (n + 1) (by
    intro t
    rw [hs]
    exact ⟨hPoint (f t) n, hPoint (f t) (n + 1)⟩)
  have hFf : range F = range f := by
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t, PUnit.unit), rfl⟩
  exact Eq.mp (congrArg
    (fun A : Set X => Subsingleton (integralSingularHomology (n + 1) ↥(Aᶜ))) hFf) h

/-- Actual embedded squares inherit positive-degree complement vanishing from point complements. -/
theorem square_complement_homology_subsingleton [T2Space X]
    (f : C(unitInterval × unitInterval, X)) (hf : IsEmbedding f) (n : ℕ)
    (hPoint : ∀ x : X, ∀ k : ℕ,
      Subsingleton (integralSingularHomology (k + 1) ↥(({x} : Set X)ᶜ))) :
    Subsingleton (integralSingularHomology (n + 1) ↥((range f)ᶜ)) := by
  apply complement_homology_subsingleton_of_slices f hf (n + 1)
  intro t
  let g : C(unitInterval, X) :=
    f.comp ⟨Prod.mk t, continuous_const.prodMk continuous_id⟩
  have hg : IsEmbedding g := hf.comp (isEmbedding_prodMkRight t)
  exact ⟨arc_complement_homology_subsingleton g hg n hPoint,
    arc_complement_homology_subsingleton g hg (n + 1) hPoint⟩

/-- No tameness, PL disk, collar, duality certificate, or complement-acyclicity input.
The point-complement base case is the existing actual punctured-sphere contraction.
-/
theorem sphere_square_complement_homology_subsingleton
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : C(unitInterval × unitInterval, sphere (0 : E) 1)) (hf : IsEmbedding f) (n : ℕ) :
    Subsingleton (integralSingularHomology (n + 1) ↥((range f)ᶜ)) := by
  exact square_complement_homology_subsingleton f hf n (fun x k =>
    integralSingularHomology_subsingleton_of_punctured_sphere (k + 1) (Nat.succ_ne_zero k) x)

end RauzyN4.BingSidePathHomology
