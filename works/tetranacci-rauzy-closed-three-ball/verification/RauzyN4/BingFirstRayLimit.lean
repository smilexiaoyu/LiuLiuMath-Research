import RauzyN4.BingOrderedRayCrossing
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Semicontinuity.Basic

/-! The first exterior ray contacts along one nested inside history have
a pointwise boundary limit. Compact sets of earlier radii are excluded
from all sufficiently late stages. -/

noncomputable section

open Set Metric Filter Topology
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
open scoped ContinuousMap

namespace RauzyN4.BingFirstRayLimit

open BingTerminalHistory BingTerminalCollarSelection
open BingActualFixedWordThreeColor R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000

local notation "A" => sphere (0 : E) 1
local notation "B" => range boundaryEmbedding

/-- Contact radii of one chart ray in the common compact interval. -/
def contactRadii (G : E ≃ₜ E) (R : ℝ) (T : Set E) (q : S2) : Set ℝ :=
  Icc (1 : ℝ) R ∩ (fun r : ℝ => G (r • (q : E))) ⁻¹' T

private theorem continuous_ray (G : E ≃ₜ E) (q : S2) :
    Continuous (fun r : ℝ => G (r • (q : E))) :=
  G.continuous.comp (continuous_id.smul continuous_const)

private theorem norm_at_radius {r : ℝ} (hr : 0 ≤ r) (q : S2) :
    ‖r • (q : E)‖ = r := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr,
    mem_sphere_zero_iff_norm.mp q.property, mul_one]

/-- Minimizing over the compact interval of contacts gives a lower
semicontinuous function of the direction. -/
theorem lowerSemicontinuous_of_first_ray_hits
    (G : E ≃ₜ E) (R : ℝ) {T : Set E} (hT : IsClosed T) {r : S2 → ℝ}
    (hr : ∀ q, IsLeast (contactRadii G R T q) (r q)) :
    LowerSemicontinuous r := by
  apply lowerSemicontinuous_iff_isClosed_preimage.mpr
  intro c
  let J := Icc (1 : ℝ) R
  let _ : CompactSpace ↥J :=
    isCompact_iff_compactSpace.mp (show IsCompact J from isCompact_Icc)
  let Z : Set (S2 × ↥J) :=
    (fun z : S2 × ↥J => G ((z.2 : ℝ) • (z.1 : E))) ⁻¹' T ∩
      (fun z : S2 × ↥J => (z.2 : ℝ)) ⁻¹' Iic c
  have hf : Continuous (fun z : S2 × ↥J => G ((z.2 : ℝ) • (z.1 : E))) :=
    G.continuous.comp ((continuous_subtype_val.comp continuous_snd).smul
      (continuous_subtype_val.comp continuous_fst))
  have hZ : IsClosed Z :=
    (hT.preimage hf).inter (isClosed_Iic.preimage (continuous_subtype_val.comp continuous_snd))
  have heq : Prod.fst '' Z = r ⁻¹' Iic c := by
    ext q
    constructor
    · rintro ⟨⟨p,t⟩,ht,rfl⟩
      exact ((hr p).2 ⟨t.property, ht.1⟩).trans ht.2
    · intro hq
      exact ⟨(q, ⟨r q, (hr q).1.1⟩), ⟨(hr q).1.2,hq⟩,rfl⟩
  rw [← heq]
  exact isClosedMap_fst_of_compactSpace _ hZ

private theorem exists_first_ray_hits (G : E ≃ₜ E) (R : ℝ)
    {T : Set E} (hT : IsClosed T) (hne : ∀ q, (contactRadii G R T q).Nonempty) :
    ∃ r : S2 → ℝ, ∀ q, IsLeast (contactRadii G R T q) (r q) := by
  choose r hr using fun q =>
    (isCompact_Icc.inter_right (hT.preimage (continuous_ray G q))).exists_isLeast (hne q)
  exact ⟨r,hr⟩

private theorem exists_earlier_contact {T B₀ P : Set E} (hsep : Separates T B₀ P)
    {f : ℝ → E} (hf : Continuous f) {v : ℝ} (hv : 1 ≤ v) (hstart : f 1 ∈ P)
    {y : E} (hy : y ∈ B₀) (hend : f v ∈ connectedComponentIn Tᶜ y) :
    ∃ t ∈ Icc (1 : ℝ) v, t < v ∧ f t ∈ T := by
  let L := f '' Icc (1 : ℝ) v
  let U := connectedComponentIn Tᶜ y
  have hyU : y ∈ U := mem_connectedComponentIn (hsep.left_subset_compl hy)
  have hL : IsPreconnected L := isPreconnected_Icc.image f hf.continuousOn
  have h₁L : f 1 ∈ L := mem_image_of_mem _ ⟨le_rfl,hv⟩
  have hvL : f v ∈ L := mem_image_of_mem _ ⟨hv,le_rfl⟩
  have hLU : IsPreconnected (L ∪ U) :=
    hL.union (f v) hvL hend isPreconnected_connectedComponentIn
  obtain ⟨x,hxT,hxLU⟩ := hsep.inter_nonempty_of_isPreconnected hLU
    ⟨y,hy,Or.inr hyU⟩ ⟨f 1,hstart,Or.inl h₁L⟩
  have hxL : x ∈ L := hxLU.resolve_right fun hxU => (connectedComponentIn_subset _ _ hxU) hxT
  obtain ⟨t,ht,rfl⟩ := hxL
  refine ⟨t,ht,lt_of_le_of_ne ht.2 ?_,hxT⟩
  intro h
  exact (connectedComponentIn_subset _ _ hend) (h ▸ hxT)

/-- The physical conditions on an inside history used in the ray argument. -/
structure OrderedInsideRaySets (T P : ℕ → Set E) (b : ℕ → ℝ) : Prop where
  inside : ∀ n, T n ⊆ euclideanInside
  closed : ∀ n, IsClosed (T n)
  connected : ∀ n, IsConnected (T n)
  chartable : ∀ n, ∃ G : E ≃ₜ E, G '' A = T n
  separates : ∀ n, Separates (T n) B (P n)
  earlier_in_protection : ∀ n m, n < m → T n ⊆ P m
  thin : ∀ n, T n ⊆ thickening (b n) B

/-- Every ray from an earlier chart meets each later ordered inside terminal
before one common chart radius, where the ray is in the original exterior. -/
theorem exists_ordered_inside_ray_crossings {T P : ℕ → Set E} {b : ℕ → ℝ}
    (s : OrderedInsideRaySets T P b) (k : ℕ) (G : E ≃ₜ E) (hG : G '' A = T k) :
    ∃ R : ℝ, 1 < R ∧ (∀ q : S2, G (R • (q : E)) ∈ euclideanOutside) ∧
      ∀ m, k < m → ∀ q : S2, ∃ t ∈ Ioo (1 : ℝ) R, G (t • (q : E)) ∈ T m := by
  have hTile : IsCompact (G.symm '' euclideanTile) :=
    euclideanTile_isCompact.image G.symm.continuous
  obtain ⟨R,hR,hTileR⟩ := hTile.isBounded.subset_ball_lt (1 : ℝ) (0 : E)
  have hRpos : 0 ≤ R := by linarith
  have hE (q : S2) : G (R • (q : E)) ∈ euclideanOutside := by
    rw [euclideanOutside_eq_compl]
    intro h
    have hn : ‖R • (q : E)‖ < R := by
      simpa only [mem_ball,dist_zero_right,G.symm_apply_apply] using
        hTileR (mem_image_of_mem G.symm h)
    rw [norm_at_radius hRpos q] at hn
    exact (lt_irrefl R) hn
  refine ⟨R,hR,hE,?_⟩
  intro m hkm q
  let y := boundaryEmbedding (BingOriginalDenseMarks.sphereParameter 0)
  have hy : y ∈ B := mem_range_self _
  have hyCl : y ∈ closure euclideanOutside :=
    boundary_subset_closureOutside (boundaryEmbedding_range ▸ hy)
  have hU : closure euclideanOutside ⊆ (T m)ᶜ := by
    rw [closureOutside]
    exact compl_subset_compl.mpr (s.inside m)
  have hEnd : G (R • (q : E)) ∈ connectedComponentIn (T m)ᶜ y :=
    euclideanOutside_isConnected.closure.isPreconnected.subset_connectedComponentIn
      hyCl hU (subset_closure (hE q))
  have hStart : G ((1 : ℝ) • (q : E)) ∈ P m := by
    apply s.earlier_in_protection k m hkm
    rw [← hG, one_smul]
    exact mem_image_of_mem _ q.property
  obtain ⟨t,ht,htR,hHit⟩ := exists_earlier_contact (s.separates m)
    (continuous_ray G q) hR.le hStart hy hEnd
  have ht₁ : 1 < t := lt_of_le_of_ne ht.1 fun h =>
    (s.separates m).right_subset_compl hStart (h.symm ▸ hHit)
  exact ⟨t,⟨ht₁,htR⟩,hHit⟩

/-- The full later terminal is in the original-boundary component of each
earlier terminal's complement. This uses the physical protection, a chart
of the earlier terminal and connectedness of the later terminal. -/
theorem OrderedInsideRaySets.outward {T P : ℕ → Set E} {b : ℕ → ℝ}
    (s : OrderedInsideRaySets T P b) (n m : ℕ) (hnm : n < m) (y : E) (hy : y ∈ B) :
    T m ⊆ connectedComponentIn (T n)ᶜ y := by
  obtain ⟨G,hG⟩ := s.chartable n
  obtain ⟨R,_,hE,hcross⟩ := exists_ordered_inside_ray_crossings s n G hG
  let q := BingOriginalDenseMarks.sphereParameter 0
  obtain ⟨t,ht,hit⟩ := hcross m hnm q
  let f (u : ℝ) := G (u • (q : E))
  let L := f '' Icc t R
  let U := closure euclideanOutside
  have hyU : y ∈ U := boundary_subset_closureOutside (boundaryEmbedding_range ▸ hy)
  have hU : U ⊆ (T n)ᶜ := by
    change closure euclideanOutside ⊆ (T n)ᶜ
    rw [closureOutside]
    exact compl_subset_compl.mpr (s.inside n)
  have hL : L ⊆ (T n)ᶜ := by
    intro x hx hxn
    obtain ⟨u,hu,rfl⟩ := hx
    rw [← hG] at hxn
    obtain ⟨v,hv,heq⟩ := hxn
    have hvu : v = u • (q : E) := G.injective heq
    have h1u : 1 < u := ht.1.trans_le hu.1
    have hpos : 0 ≤ u := by linarith
    have he : u = 1 := by
      rw [← norm_at_radius hpos q, ← hvu]
      exact mem_sphere_zero_iff_norm.mp hv
    exact h1u.ne' he
  have hLR : f R ∈ L := mem_image_of_mem _ ⟨ht.2.le,le_rfl⟩
  have hUR : f R ∈ U := subset_closure (hE q)
  have hconn : IsPreconnected (L ∪ U) :=
    (isPreconnected_Icc.image f (continuous_ray G q).continuousOn).union
      (f R) hLR hUR euclideanOutside_isConnected.closure.isPreconnected
  have hsub : L ∪ U ⊆ (T n)ᶜ := union_subset hL hU
  have htL : f t ∈ L := mem_image_of_mem _ ⟨le_rfl,ht.2.le⟩
  have hmem : f t ∈ connectedComponentIn (T n)ᶜ y :=
    hconn.subset_connectedComponentIn (Or.inr hyU) hsub (Or.inl htL)
  have hTm : T m ⊆ (T n)ᶜ := by
    intro x hx hxn
    exact (s.separates m).right_subset_compl (s.earlier_in_protection n m hnm hxn) hx
  rw [connectedComponentIn_eq hmem]
  exact (s.connected m).isPreconnected.subset_connectedComponentIn hit hTm

/-- First contact convergence depends only on the ordered physical sets. -/
theorem exists_first_ray_limit_of_ordered_inside {T P : ℕ → Set E} {b : ℕ → ℝ}
    (s : OrderedInsideRaySets T P b)
    (hb : Tendsto b atTop (𝓝 0)) (k : ℕ) (G : E ≃ₜ E) (hG : G '' A = T k) :
    ∃ (R : ℝ) (r : ℕ → S2 → ℝ) (rB : S2 → ℝ),
      1 < R ∧
      (∀ q : S2, G (R • (q : E)) ∈ euclideanOutside) ∧
      (∀ n q, IsLeast (contactRadii G R (T (k+1+n)) q) (r n q)) ∧
      (∀ q, IsLeast (contactRadii G R B q) (rB q)) ∧
      (∀ n q, r n q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, rB q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, StrictMono (fun n => r n q)) ∧
      (∀ n q, r n q < rB q) ∧
      (∀ q, Tendsto (fun n => r n q) atTop (𝓝 (rB q))) ∧
      (∀ n, LowerSemicontinuous (r n)) ∧ LowerSemicontinuous rB ∧
      ∀ K : Set (S2 × ℝ), IsCompact K →
        (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 < rB z.1) →
        ∀ᶠ n in atTop, ∀ z ∈ K, G (z.2 • (z.1 : E)) ∉ T (k+1+n) := by
  let i (n : ℕ) := k+1+n
  have hki (n : ℕ) : k < i n := by dsimp [i]; omega
  have hBcompact : IsCompact B := isCompact_range boundaryEmbedding.continuous
  have hBinTile : B ⊆ euclideanTile := by
    rw [boundaryEmbedding_range, ← euclideanInside_union_boundary]
    exact subset_union_right
  have hTtile (n : ℕ) : T n ⊆ euclideanTile := by
    rw [← closureInside]
    exact (s.inside n).trans subset_closure
  obtain ⟨R,hR,hE,hcover⟩ := exists_ordered_inside_ray_crossings s k G hG
  have hstart (q : S2) : G ((1 : ℝ) • (q : E)) ∈ T k := by
    rw [← hG, one_smul]
    exact mem_image_of_mem _ q.property
  have hsepB : Separates B euclideanInside euclideanOutside := by
    rw [boundaryEmbedding_range_eq_frontier,euclideanInside_eq_interior,euclideanOutside_eq_compl]
    exact separates_frontier subset_rfl euclideanTile_isClosed.isOpen_compl.interior_eq.symm.subset
  have hBc (q : S2) : (contactRadii G R B q).Nonempty := by
    let f (u : ℝ) := G (u • (q : E))
    let L := f '' Icc (1 : ℝ) R
    have hL : IsPreconnected L := isPreconnected_Icc.image f (continuous_ray G q).continuousOn
    have h₁ : f 1 ∈ L := mem_image_of_mem _ ⟨le_rfl,hR.le⟩
    have hR' : f R ∈ L := mem_image_of_mem _ ⟨hR.le,le_rfl⟩
    obtain ⟨_,hz,⟨t,ht,rfl⟩⟩ := hsepB.inter_nonempty_of_isPreconnected hL
      ⟨f 1,s.inside k (hstart q),h₁⟩ ⟨f R,hE q,hR'⟩
    exact ⟨t,ht,hz⟩
  have hTc (n : ℕ) (q : S2) : (contactRadii G R (T (i n)) q).Nonempty := by
    obtain ⟨t,ht,h⟩ := hcover (i n) (hki n) q
    exact ⟨t,⟨ht.1.le, ht.2.le⟩,h⟩
  obtain ⟨rB,hrB⟩ := exists_first_ray_hits G R hBcompact.isClosed hBc
  choose r hr using fun n => exists_first_ray_hits G R (s.closed (i n)) (hTc n)
  have hstartP (n : ℕ) (q : S2) : G ((1 : ℝ) • (q : E)) ∈ P (i n) :=
    s.earlier_in_protection k (i n) (hki n) (hstart q)
  have hsepT (n : ℕ) : Separates (T (i n)) B (P (i n)) := s.separates (i n)
  have hOutMesh (q : S2) : G (R • (q : E)) ∉ euclideanTile := by
    have h := hE q
    rwa [euclideanOutside_eq_compl] at h
  have hrT (n : ℕ) (q : S2) : r n q ∈ Ioo (1 : ℝ) R := by
    rcases (hr n q).1 with ⟨⟨hlo,hhi⟩,hx⟩
    change G (r n q • (q : E)) ∈ T (i n) at hx
    refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
    · intro h
      apply (hsepT n).right_subset_compl (hstartP n q)
      rw [← h] at hx
      exact hx
    · intro h
      apply hOutMesh q
      apply hTtile (i n)
      rw [← h]
      exact hx
  have hrB' (q : S2) : rB q ∈ Ioo (1 : ℝ) R := by
    rcases (hrB q).1 with ⟨⟨hlo,hhi⟩,hx⟩
    change G (rB q • (q : E)) ∈ B at hx
    refine ⟨lt_of_le_of_ne hlo ?_, lt_of_le_of_ne hhi ?_⟩
    · intro h
      apply hsepB.left_subset_compl (s.inside k (hstart q))
      rw [← h] at hx
      exact hx
    · intro h
      apply hOutMesh q
      apply hBinTile
      rw [← h]
      exact hx
  have hcomp (n : ℕ) (q : S2) {v : ℝ} (hv : v ∈ Icc (1 : ℝ) R)
      {y : E} (hy : y ∈ B) (hend : G (v • (q : E)) ∈ connectedComponentIn (T (i n))ᶜ y) :
      r n q < v := by
    obtain ⟨t,ht,hearly,hhit⟩ := exists_earlier_contact (hsepT n) (continuous_ray G q)
      hv.1 (hstartP n q) hy hend
    exact (((hr n q).2 ⟨⟨ht.1,ht.2.trans hv.2⟩,hhit⟩) : r n q ≤ t).trans_lt hearly
  let y := boundaryEmbedding (BingOriginalDenseMarks.sphereParameter 0)
  have hy : y ∈ B := mem_range_self _
  have hmono (q : S2) : StrictMono (fun n => r n q) := by
    intro n m hnm
    have him : i n < i m := by dsimp [i]; omega
    exact hcomp n q (hr m q).1.1 hy
      (s.outward (i n) (i m) him y hy (hr m q).1.2)
  have hltB (n : ℕ) (q : S2) : r n q < rB q :=
    hcomp n q (hrB q).1.1 (hrB q).1.2
      (mem_connectedComponentIn ((hsepT n).left_subset_compl (hrB q).1.2))
  have havoid (K : Set (S2 × ℝ)) (hK : IsCompact K)
      (hbelow : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 < rB z.1) :
      ∀ᶠ n in atTop, ∀ z ∈ K, G (z.2 • (z.1 : E)) ∉ T (i n) := by
    let f (z : S2 × ℝ) := G (z.2 • (z.1 : E))
    have hf : Continuous f := G.continuous.comp
      (continuous_snd.smul (continuous_subtype_val.comp continuous_fst))
    let L := f '' K
    have hL : IsCompact L := hK.image hf
    have hBL : B ⊆ Lᶜ := by
      intro x hx h
      obtain ⟨z,hz,rfl⟩ := h
      have hlt := hbelow z hz
      have hmem : z.2 ∈ contactRadii G R B z.1 :=
        ⟨⟨hlt.1,(hlt.2.trans (hrB' z.1).2).le⟩,hx⟩
      exact hlt.2.not_ge ((hrB z.1).2 hmem)
    obtain ⟨δ,hδ,hthick⟩ := hBcompact.exists_thickening_subset_open hL.isClosed.isOpen_compl hBL
    obtain ⟨N,hN⟩ := eventually_atTop.mp (hb.eventually_lt_const hδ)
    refine eventually_atTop.mpr ⟨N,?_⟩
    intro n hn z hz ht
    have hi : N ≤ i n := by dsimp [i]; omega
    have h₂ : f z ∈ thickening δ B :=
      thickening_mono (hN (i n) hi).le B (s.thin (i n) ht)
    exact hthick h₂ (mem_image_of_mem f hz)
  have hlim (q : S2) : Tendsto (fun n => r n q) atTop (𝓝 (rB q)) := by
    apply tendsto_order.mpr
    constructor
    · intro c hc
      let K := ({q} : Set S2) ×ˢ Icc (1 : ℝ) c
      have hK : IsCompact K := isCompact_singleton.prod isCompact_Icc
      have hbelow : ∀ z ∈ K, 1 ≤ z.2 ∧ z.2 < rB z.1 := by
        rintro ⟨p,t⟩ ⟨hp,ht⟩
        have hpq : p = q := hp
        subst p
        exact ⟨ht.1,ht.2.trans_lt hc⟩
      filter_upwards [havoid K hK hbelow] with n hn
      by_contra! hn'
      exact hn (q,r n q) ⟨mem_singleton _,⟨(hrT n q).1.le,hn'⟩⟩ (hr n q).1.2
    · intro c hc
      exact Eventually.of_forall fun n => (hltB n q).trans hc
  exact ⟨R,r,rB,hR,hE,hr,hrB,hrT,hrB',hmono,hltB,hlim,
    fun n => lowerSemicontinuous_of_first_ray_hits G R (s.closed (i n)) (hr n),
    lowerSemicontinuous_of_first_ray_hits G R hBcompact.isClosed hrB,havoid⟩

/-- Use the same chart and the same sequence of actual inside terminals
for all directions. The stages are indexed by the tail `k + 1 + n`. Its
first ray hits increase to the first hit of the original boundary. -/
theorem exists_first_ray_limit {a : E} (ha : a ∈ euclideanInside)
    {C : C(unitInterval × S2,E)} {b : ℕ → ℝ} {F : ℕ → Frame a}
    (s : ∀ n, Transition a C b n (F n) (F (n+1)))
    (hb : Tendsto b atTop (𝓝 0)) (k : ℕ) (G : E ≃ₜ E)
    (hG : G '' A = (s k).chosen.stage.terminal) :
    ∃ (R : ℝ) (r : ℕ → S2 → ℝ) (rB : S2 → ℝ),
      1 < R ∧
      (∀ q : S2, G (R • (q : E)) ∈ euclideanOutside) ∧
      (∀ n q, IsLeast (contactRadii G R (s (k+1+n)).chosen.stage.terminal q) (r n q)) ∧
      (∀ q, IsLeast (contactRadii G R B q) (rB q)) ∧
      (∀ n q, r n q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, rB q ∈ Ioo (1 : ℝ) R) ∧
      (∀ q, StrictMono (fun n => r n q)) ∧
      (∀ n q, r n q < rB q) ∧
      (∀ q, Tendsto (fun n => r n q) atTop (𝓝 (rB q))) ∧
      (∀ n, LowerSemicontinuous (r n)) ∧ LowerSemicontinuous rB ∧
      ∀ K : Set (S2 × ℝ), IsCompact K →
        (∀ z ∈ K, 1 ≤ z.2 ∧ z.2 < rB z.1) →
        ∀ᶠ n in atTop, ∀ z ∈ K, G (z.2 • (z.1 : E)) ∉ (s (k+1+n)).chosen.stage.terminal := by
  let T (n : ℕ) := (s n).chosen.stage.terminal
  let P (n : ℕ) := (s n).chosen.stage.protection
  have hord := (ordered_history s).2
  have hs : OrderedInsideRaySets T P b := {
    inside := by
      intro n x hx
      have h := ((s n).chosen.stage.terminal_subset hx).1
      rwa [boundaryEmbedding_range, connectedComponentIn_eq_inside ha] at h
    closed := fun n => (s n).chosen.stage.isPLSphere.isPolyhedron.isCompact.isClosed
    connected := fun n => (s n).chosen.stage.isPLSphere.isConnected
    chartable := fun n => ⟨(F (n+1)).chart,(s n).sphere_image⟩
    separates := fun n => (s n).chosen.stage.separates_protection
    earlier_in_protection := fun n m h =>
      (hord n m h).1.trans (subset_union_left.trans (s m).chosen.stage.protection_contains)
    thin := fun n _ hx =>
      thickening_mono (min_le_left _ _) B ((s n).chosen.stage.terminal_subset hx).2 }
  exact exists_first_ray_limit_of_ordered_inside hs hb k G hG

end RauzyN4.BingFirstRayLimit
