import RauzyN4.BingSidePathHomology
import RauzyN4.BingHomologicalPB
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Tactic

/-!
Candidate, 2026-11-17. NOT NATIVE VERIFIED.

This file extends the accepted finite-strip argument to a specified H_0
class rather than incorrectly asserting that ordinary H_0 vanishes.
It constructs actual complement paths for arbitrary embedded arcs and
squares in the standard S^3.  The point-complement base case is the
actual punctured-sphere contraction.  No Alexander-duality certificate,
ambient collar, tame embedding, or PL approximation is supplied.

This pays a nonseparation input for the matching-side construction.  It
does not yet construct its retained PL bands or shared seams, and it does
not claim BingSphereStraightening.
-/

noncomputable section
open Set Metric CategoryTheory Topology
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open DifferentialGeometry.Topology.VanKampen
open RauzyN4.BingSidePathHomology
open scoped unitInterval ContinuousMap

namespace RauzyN4.BingArcSquareComplementPaths

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private theorem vanishesOn_congr_set (n : ℕ) {M A B : Set X}
    (α : integralSingularHomology n ↥(Mᶜ))
    (hAM : A ⊆ M) (hBM : B ⊆ M) (hAB : A = B)
    (h : VanishesOn n α A hAM) : VanishesOn n α B hBM := by
  cases hAB
  exact h

/-- Only this particular class has to vanish in the slice complement.
This is the degree-zero-compatible version of the accepted strip lemma. -/
theorem exists_vanishing_closed_strip_of_vanishing [T2Space X] [CompactSpace Y]
    (f : C(unitInterval × Y, X)) (hf : Function.Injective f) (n : ℕ)
    (α : integralSingularHomology n ↥((range f)ᶜ)) (t : unitInterval)
    (hSlice : VanishesOn n α (strip f {t}) (strip_subset_range f _)) :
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
  have hbase : (singularSubspaceInclusion (U 0)).comp base =
      complInclusion (strip_subset_range f {t}) := rfl
  have hβ : integralSingularHomologyMap n (singularSubspaceInclusion (U 0)) β = 0 := by
    dsimp only [β]
    rw [← LinearMap.comp_apply, ← integralSingularHomologyMap_comp, hbase]
    exact hSlice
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

/-- A specified class vanishes globally if its restrictions to all slices
vanish and the actual next-degree homology of every slice complement is
zero.  In degree zero this is applied only to a difference of endpoints. -/
theorem homology_class_eq_zero_of_slice_vanishing [T2Space X] [CompactSpace Y]
    (f : C(unitInterval × Y, X)) (hf : IsEmbedding f) (n : ℕ)
    (α : integralSingularHomology n ↥((range f)ᶜ))
    (hSlice : ∀ t : unitInterval,
      VanishesOn n α (strip f {t}) (strip_subset_range f _))
    (hSliceNext : ∀ t : unitInterval,
      Subsingleton (integralSingularHomology (n + 1) ↥((strip f {t})ᶜ))) :
    α = 0 := by
  classical
  have hLocal : ∀ t : unitInterval, ∃ δ : ℝ, 0 < δ ∧
      VanishesOn n α (strip f (closedBall t δ)) (strip_subset_range f _) := by
    intro t
    exact exists_vanishing_closed_strip_of_vanishing f hf.injective n α t (hSlice t)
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
        have hsets : strip f {0} =
            strip f (Icc (0 : unitInterval) (standardTime N 0)) := by
          rw [standardTime_zero, Icc_self]
        exact vanishesOn_congr_set n α (strip_subset_range f _) (strip_subset_range f _)
          hsets (hSlice 0)
    | succ i ih =>
        have hle := standardTime_castSucc_le_succ hN i
        have hint : strip f (Icc (0 : unitInterval) (standardTime N i.castSucc)) ∩
            strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)) =
            strip f {standardTime N i.castSucc} := by
          rw [← strip_inter f hf.injective, interval_inter hle]
        have hH : Subsingleton (integralSingularHomology (n + 1)
            ↥((strip f (Icc (0 : unitInterval) (standardTime N i.castSucc)) ∩
             strip f (Icc (standardTime N i.castSucc) (standardTime N i.succ)))ᶜ)) := by
          rw [hint]
          exact hSliceNext (standardTime N i.castSucc)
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

/-- Actual complement paths through a finite family of closed strips.
The endpoints are retained throughout; no arbitrary H_0 class is assumed
to vanish. -/
theorem joinedIn_complement_of_slices [T2Space X] [LocallyPathConnectedSpace X]
    [CompactSpace Y]
    (f : C(unitInterval × Y, X)) (hf : IsEmbedding f)
    (hSliceJoined : ∀ t : unitInterval, ∀ x y : X,
      x ∈ (strip f {t})ᶜ → y ∈ (strip f {t})ᶜ →
      JoinedIn (strip f {t})ᶜ x y)
    (hSliceOne : ∀ t : unitInterval,
      Subsingleton (integralSingularHomology 1 ↥((strip f {t})ᶜ)))
    {x y : X} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  let x' : ↥((range f)ᶜ) := ⟨x, hx⟩
  let y' : ↥((range f)ᶜ) := ⟨y, hy⟩
  let α : integralSingularHomology 0 ↥((range f)ᶜ) :=
    integralZeroChainClass (integralVertexChain x') -
      integralZeroChainClass (integralVertexChain y')
  have hvan : ∀ t : unitInterval,
      VanishesOn 0 α (strip f {t}) (strip_subset_range f _) := by
    intro t
    have hxt : x ∈ (strip f {t})ᶜ := fun h => hx (strip_subset_range f _ h)
    have hyt : y ∈ (strip f {t})ᶜ := fun h => hy (strip_subset_range f _ h)
    unfold VanishesOn
    dsimp only [α]
    rw [map_sub, integralZeroChainClass_map, integralZeroChainClass_map,
      integralVertexChain_map, integralVertexChain_map]
    apply sub_eq_zero.mpr
    exact integralZeroVertexClass_eq_of_joined (hSliceJoined t x y hxt hyt).joined_subtype
  have hzero : α = 0 := homology_class_eq_zero_of_slice_vanishing f hf 0 α hvan hSliceOne
  letI : LocallyPathConnectedSpace ↥((range f)ᶜ) :=
    (isCompact_range f.continuous).isClosed.isOpen_compl.locallyPathConnectedSpace
  have hjoined : Joined x' y' :=
    BingHomologicalPB.joined_of_integralZeroVertexClass_eq (sub_eq_zero.mp hzero)
  exact (joinedIn_iff_joined hx hy).mpr hjoined

/-- Nonseparation of an actual embedded arc is produced from the
punctured-ambient contractions, rather than supplied as a certificate. -/
theorem joinedIn_arc_complement [T2Space X] [LocallyPathConnectedSpace X]
    (f : C(unitInterval, X)) (hf : IsEmbedding f)
    (hPoint : ∀ z : X, ContractibleSpace ↥(({z} : Set X)ᶜ))
    {x y : X} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  let F : C(unitInterval × PUnit, X) :=
    ⟨fun p => f p.1, f.continuous.comp continuous_fst⟩
  have hF : Function.Injective F := by
    intro a b h
    apply Prod.ext
    · exact hf.injective h
    · exact Subsingleton.elim _ _
  have hFembedding : IsEmbedding F := (F.continuous.isClosedEmbedding hF).isEmbedding
  have hs (t : unitInterval) : strip F {t} = {f t} := by
    rw [strip_singleton]
    ext z
    constructor
    · rintro ⟨y, rfl⟩
      rfl
    · rintro rfl
      exact ⟨PUnit.unit, rfl⟩
  have hFf : range F = range f := by
    ext z
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨p.1, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨(t, PUnit.unit), rfl⟩
  have hSliceJoined : ∀ t : unitInterval, ∀ x y : X,
      x ∈ (strip F {t})ᶜ → y ∈ (strip F {t})ᶜ → JoinedIn (strip F {t})ᶜ x y := by
    intro t x y hx hy
    rw [hs t] at hx hy ⊢
    letI := hPoint (f t)
    exact (joinedIn_iff_joined hx hy).mpr (PathConnectedSpace.joined _ _)
  have hSliceOne : ∀ t : unitInterval,
      Subsingleton (integralSingularHomology 1 ↥((strip F {t})ᶜ)) := by
    intro t
    rw [hs t]
    letI := hPoint (f t)
    exact integralSingularHomology_subsingleton_of_contractible 1 (by decide) _
  have hxF : x ∈ (range F)ᶜ := by simpa only [hFf] using hx
  have hyF : y ∈ (range F)ᶜ := by simpa only [hFf] using hy
  simpa only [hFf] using
    joinedIn_complement_of_slices F hFembedding hSliceJoined hSliceOne hxF hyF

/-- Nonseparation of an arbitrary actual embedded square, including a
wild square.  The lower-dimensional slice paths are constructed above. -/
theorem joinedIn_square_complement [T2Space X] [LocallyPathConnectedSpace X]
    (f : C(unitInterval × unitInterval, X)) (hf : IsEmbedding f)
    (hPoint : ∀ z : X, ContractibleSpace ↥(({z} : Set X)ᶜ))
    {x y : X} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  apply joinedIn_complement_of_slices f hf ?_ ?_ hx hy
  · intro t x y hx hy
    let g : C(unitInterval, X) :=
      f.comp ⟨Prod.mk t, continuous_const.prodMk continuous_id⟩
    have hg : IsEmbedding g := hf.comp (isEmbedding_prodMkRight t)
    have hsets : strip f {t} = range g := strip_singleton f t
    rw [hsets] at hx hy ⊢
    exact joinedIn_arc_complement g hg hPoint hx hy
  · intro t
    let g : C(unitInterval, X) :=
      f.comp ⟨Prod.mk t, continuous_const.prodMk continuous_id⟩
    have hg : IsEmbedding g := hf.comp (isEmbedding_prodMkRight t)
    have hsets : strip f {t} = range g := strip_singleton f t
    rw [hsets]
    exact arc_complement_homology_subsingleton g hg 0 (fun z k => by
      letI := hPoint z
      exact integralSingularHomology_subsingleton_of_contractible
        (k + 1) (Nat.succ_ne_zero k) _)

abbrev Sphere3 := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- No geometric certificate is left in the actual S^3 arc theorem. -/
theorem sphere3_arc_complement_joined
    (f : C(unitInterval, Sphere3)) (hf : IsEmbedding f)
    {x y : Sphere3} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  exact joinedIn_arc_complement f hf spherePuncture_contractible hx hy

/-- No geometric certificate is left in the actual S^3 square theorem. -/
theorem sphere3_square_complement_joined
    (f : C(unitInterval × unitInterval, Sphere3)) (hf : IsEmbedding f)
    {x y : Sphere3} (hx : x ∈ (range f)ᶜ) (hy : y ∈ (range f)ᶜ) :
    JoinedIn (range f)ᶜ x y := by
  letI : LocallyPathConnectedSpace Sphere3 :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Sphere3
  exact joinedIn_square_complement f hf spherePuncture_contractible hx hy

end RauzyN4.BingArcSquareComplementPaths
