/- Frozen mathematical sources; each body is preserved verbatim after removing imports. -/
import DifferentialGeometry.Topology.PiecewiseLinear.AmbientExtension
import Mathlib.Analysis.SpecificLimits.Basic
import RauzyN4.BingPaidAccessFamily
import RauzyN4.BingPersistentRoomCoordinates
import RauzyN4.BingAnchoredPairedWindow
import RauzyN4.BingNearestOuterAdvance
import RauzyN4.R148ActualStoppingCellUniformOpenPaths
import RauzyN4.BingFiniteAccessClasses
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import RauzyN4.BingAttachedAccessDomain

section BingFrozenSource01
/- BEGIN RauzyN4.BingSupportedConvexCompression 037338e3d63b5d340280dbc51f878676f9711382f1a70a5dce94e195884f7fe3 -/

noncomputable section

open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingSupportedConvexCompression

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- One actual PL contraction on a preassigned compact convex set. The
displacement is obtained by a supported PL Lipschitz extension of `q - x`.
The contraction ratio depends on the extension, but is strictly below one. -/
theorem affine_contraction {K V : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hV : IsOpen V) (hKV : K ⊆ V)
    {q : E} (hq : q ∈ K) :
    ∃ (C : E ≃ₜ E) (r : ℝ),
      IsPLHomeomorphOn C univ univ ∧ EqOn C id Vᶜ ∧
      0 < r ∧ r < 1 ∧ MapsTo C K K ∧
      ∀ x ∈ K, dist (C x) q = r * dist x q := by
  obtain ⟨N,hN,hKN,hNV⟩ := exists_isPolyhedron_neighborhood hK hV hKV
  obtain ⟨P,hP,hKP,hPN⟩ :=
    exists_isPolyhedron_neighborhood hK isOpen_interior hKN
  have hbase : IsPiecewiseAffineOn (fun x : E => q - x) univ := by
    exact (isPiecewiseAffineOn_of_affine
      (AffineMap.const ℝ E q - AffineMap.id ℝ E) isOpen_univ).congr (fun _ _ => rfl)
  have hfield : IsPiecewiseAffineOn (fun x : E => q - x) P :=
    hbase.mono_of_isPolyhedron hP (subset_univ _)
  have hzero : EqOn (fun x : E => q - x) (fun _ => 0) (P \ interior N) := by
    intro x hx
    exact (hx.2 (hPN hx.1)).elim
  obtain ⟨g,k,hg,hkg,hgf,hgzero,_⟩ :=
    hfield.exists_lipschitz_extension_of_eq_zero hP hN hzero
  let τ : ℝ := 1 / ((k : ℝ) + 2)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτeq : τ * ((k : ℝ) + 2) = 1 :=
    div_mul_cancel₀ 1 (by positivity)
  have hτk : 0 ≤ τ * (k : ℝ) := mul_nonneg hτ.le k.property
  have hτone : τ < 1 := by nlinarith
  let r : ℝ := 1 - τ
  have hr : 0 < r := sub_pos.mpr hτone
  have hrone : r < 1 := sub_lt_self _ hτ
  have hmove : IsPiecewiseAffineOn (fun x => τ • g x) univ := by
    exact (hg.affine_comp (τ • AffineMap.id ℝ E)).congr (fun _ _ => rfl)
  have hmoveLip : LipschitzWith (‖τ‖₊ * k)
      (fun x => τ • g x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    calc
      dist (τ • g x) (τ • g y) = τ * dist (g x) (g y) := by
        rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
          abs_of_pos hτ, dist_eq_norm]
      _ ≤ τ * ((k : ℝ) * dist x y) :=
        mul_le_mul_of_nonneg_left (hkg.dist_le_mul x y) hτ.le
      _ = ((‖τ‖₊ * k : NNReal) : ℝ) * dist x y := by
        simp only [NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs, abs_of_pos hτ]
        ring
  have hsmall : ‖τ‖₊ * k < 1 := by
    change ‖τ‖ * (k : ℝ) < 1
    rw [Real.norm_eq_abs, abs_of_pos hτ]
    nlinarith
  have hPL := isPLHomeomorphOn_id_add_of_lipschitz hmove hmoveLip hsmall
  let C : E ≃ₜ E := (Homeomorph.Set.univ E).symm.trans
    (hPL.homeomorph.trans (Homeomorph.Set.univ E))
  have hCfix : EqOn C id Vᶜ := by
    intro x hx
    change x + τ • g x = x
    rw [hgzero (fun hxN => hx (hNV hxN)), smul_zero, add_zero]
  have hCg (x : E) (hx : x ∈ K) : C x = x + τ • (q - x) := by
    change x + τ • g x = _
    rw [hgf (interior_subset (hKP hx))]
  have hCaff (x : E) (hx : x ∈ K) : C x = τ • q + r • x := by
    rw [hCg x hx]
    dsimp only [r]
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hCmaps : MapsTo C K K := by
    intro x hx
    rw [hCaff x hx]
    exact hconv hq hx hτ.le hr.le (by dsimp only [r]; ring)
  refine ⟨C,r,hPL,hCfix,hr,hrone,hCmaps,?_⟩
  intro x hx
  have hsub : C x - q = r • (x - q) := by
    rw [hCg x hx]
    dsimp only [r]
    simp only [sub_smul, one_smul, smul_sub]
    abel
  calc
    dist (C x) q = ‖C x - q‖ := dist_eq_norm _ _
    _ = ‖r • (x - q)‖ := congrArg norm hsub
    _ = r * dist x q := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.le, dist_eq_norm]

/-- A preassigned compact convex set can be compressed into any prescribed
ball about one of its points by a finite actual PL ambient homeomorphism
supported in any open neighborhood of the whole set. No PL hypothesis on
the target compact set is needed. -/
theorem compress_into_ball {K V : Set E} (hK : IsCompact K)
    (hconv : Convex ℝ K) (hV : IsOpen V) (hKV : K ⊆ V)
    {q : E} (hq : q ∈ K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : E ≃ₜ E, IsPLHomeomorphOn C univ univ ∧
      EqOn C id Vᶜ ∧ C '' K ⊆ ball q ε := by
  obtain ⟨C,r,hC,hfix,hr,hrone,hmap,hdist⟩ :=
    affine_contraction hK hconv hV hKV hq
  let F : ℕ → E ≃ₜ E :=
    Nat.rec (Homeomorph.refl E) (fun _ H => H.trans C)
  have hF : ∀ n : ℕ,
      IsPLHomeomorphOn (F n) univ univ ∧ EqOn (F n) id Vᶜ ∧
      MapsTo (F n) K K ∧ ∀ x ∈ K, dist (F n x) q = r ^ n * dist x q := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_,?_,?_,?_⟩
      · change IsPLHomeomorphOn (Homeomorph.refl E) univ univ
        exact ⟨bijOn_id univ, isPiecewiseAffineOn_id isOpen_univ,
          (isPiecewiseAffineOn_id isOpen_univ).congr
            (fun _ hx => (bijOn_id univ).invOn_invFunOn.1 hx)⟩
      · intro x hx
        rfl
      · intro x hx
        exact hx
      · intro x hx
        change dist x q = r ^ 0 * dist x q
        rw [pow_zero, one_mul]
    | succ n ih =>
      refine ⟨ih.1.trans hC,?_,?_,?_⟩
      · intro x hx
        change C (F n x) = x
        exact (congrArg C (ih.2.1 hx)).trans (hfix hx)
      · intro x hx
        change C (F n x) ∈ K
        exact hmap (ih.2.2.1 hx)
      · intro x hx
        change dist (C (F n x)) q = r ^ (n + 1) * dist x q
        rw [hdist _ (ih.2.2.1 hx), ih.2.2.2 x hx, pow_succ]
        ring
  obtain ⟨R,hR⟩ := hK.isBounded.subset_ball q
  have hlim : Tendsto (fun n : ℕ => r ^ n * R) atTop (𝓝 (0 : ℝ)) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le hrone).mul_const R
  have hsmall : ∀ᶠ n : ℕ in atTop, r ^ n * R < ε :=
    hlim.eventually (gt_mem_nhds hε)
  obtain ⟨n,hn⟩ := hsmall.exists
  refine ⟨F n,(hF n).1,(hF n).2.1,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  apply mem_ball.mpr
  rw [(hF n).2.2.2 x hx]
  exact (mul_le_mul_of_nonneg_left (mem_ball.mp (hR hx)).le
    (pow_nonneg hr.le n)).trans_lt hn

end RauzyN4.BingSupportedConvexCompression

end -- source-local noncomputable section
end BingFrozenSource01

section BingFrozenSource02
/- BEGIN RauzyN4.BingPaidConvexCapture af9bdf374bfe7f0afa60f4fb335bd69170bde075a2c8a9751d40716d34e70c7c -/

noncomputable section

open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPaidConvexCapture

open BingOriginalSphereRetraction BingActualPairedStage
open BingAttachedAccessDomain BingPrescribedOpenHit R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- Capture an entire preassigned compact convex kernel in one actual PL
modification, retaining the incoming carrier. The kernel is supplied before
either construction, and may have any size permitted by the work domain.
Its separation from the incoming carrier allows the inverse compression
to fix that carrier pointwise. -/
theorem physical_convex_capture {a : E} (s : Stage {a} univ) {W K : Set E}
    (ho : IsOpen W) (hc : IsPreconnected W)
    (touch : (W ∩ s.carrier).Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hKW : K ⊆ W \ s.carrier) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ EqOn P id Wᶜ ∧
      s.carrier ⊆ P '' s.carrier ∧ K ⊆ interior (P '' s.carrier) := by
  obtain ⟨q,hq⟩ := hne
  obtain ⟨P₀,hP₀,hfix₀,hinc₀,hqI⟩ :=
    capture_point s ho hc touch (hKW hq)
  obtain ⟨ε,hε,hball⟩ :=
    Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hqI)
  obtain ⟨C,hC,hCfix,hCK⟩ :=
    BingSupportedConvexCompression.compress_into_ball hK hconv
      (ho.sdiff s.pl.isPolyhedron.isClosed) hKW hq hε
  have fixD : EqOn C.symm id s.carrier := by
    intro x hx
    exact C.symm_apply_eq.mpr (hCfix (fun hz => hz.2 hx)).symm
  have fixW : EqOn C.symm id Wᶜ := by
    intro x hx
    exact C.symm_apply_eq.mpr (hCfix (fun hz => hx hz.1)).symm
  have eqD : (P₀.trans C.symm) '' s.carrier = C.symm '' (P₀ '' s.carrier) := by
    change (C.symm ∘ P₀) '' s.carrier = _
    rw [image_comp]
  refine ⟨P₀.trans C.symm,hP₀.trans hC.homeomorph_symm,?_,?_,?_⟩
  · intro x hx
    change C.symm (P₀ x) = x
    exact (congrArg C.symm (hfix₀ hx)).trans (fixW hx)
  · rw [eqD]
    intro x hx
    exact ⟨x,hinc₀ hx,fixD hx⟩
  · rw [eqD,← C.symm.image_interior]
    intro x hx
    exact ⟨C x,hball (hCK (mem_image_of_mem C hx)),C.symm_apply_apply x⟩

/-- Pay once for the whole actual compact-kernel capture. The work domain
and its inverse image under the actual incoming chart determine both bills;
the source correction is constructed after the full physical composite. -/
theorem paid_convex_capture {a : E} {Ω W K : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (ho : IsOpen W) (hc : IsPreconnected W)
    (safe : W ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : (W ∩ s.carrier).Nonempty)
    (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (hKW : K ⊆ W \ s.carrier)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α / 2)
    (hi : ∀ x ∈ W, ∀ y ∈ W,
      dist (s.chart.symm x) (s.chart.symm y) < β / 2) :
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β),
      s.carrier ⊂ t.carrier ∧ K ⊆ interior t.carrier := by
  obtain ⟨P,hP,hfix,hinc,hcap⟩ :=
    physical_convex_capture s ho hc touch hK hconv hne hKW
  obtain ⟨t,b,hb⟩ :=
    charge_supported_output s hΩ heΩ safe P hP hfix hα hβ hf hi
  have hD : t.carrier = P '' s.carrier := by rw [b.carrier,hb]
  have hin : s.carrier ⊆ t.carrier := hD.symm ▸ hinc
  have hit : K ⊆ interior t.carrier := hD.symm ▸ hcap
  obtain ⟨q,hq⟩ := hne
  exact ⟨t,b,(Set.ssubset_iff_of_subset hin).mpr
    ⟨q,interior_subset (hit hq),(hKW hq).2⟩,hit⟩

/-- A literal closed metric ball, chosen before the physical construction,
is captured in full. It need not be polyhedral or be shrunk after seeing
the output. -/
theorem paid_closedBall_capture {a q : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    {Ω W : Set E} (s : Stage {a} univ)
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (ho : IsOpen W) (hc : IsPreconnected W)
    (safe : W ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : (W ∩ s.carrier).Nonempty)
    (hKW : closedBall q ρ ⊆ W \ s.carrier)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ x ∈ W, ∀ y ∈ W, dist x y < α / 2)
    (hi : ∀ x ∈ W, ∀ y ∈ W,
      dist (s.chart.symm x) (s.chart.symm y) < β / 2) :
    ∃ (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β),
      s.carrier ⊂ t.carrier ∧ closedBall q ρ ⊆ interior t.carrier := by
  exact paid_convex_capture s hΩ heΩ ho hc safe touch
    (isCompact_closedBall q ρ) (convex_closedBall q ρ)
    ⟨q,mem_closedBall_self hρ⟩ hKW hα hβ hf hi

end RauzyN4.BingPaidConvexCapture

end -- source-local noncomputable section
end BingFrozenSource02

section BingFrozenSource03
/- BEGIN RauzyN4.BingFiniteConvexCapture 028594ce2da977e5ab82a2a2f2c14b5a73285059b498d052b861ed6684ef8446 -/

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteConvexCapture
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPaidConvexCapture BingDisjointAttachedBatch BingPaidAccessFamily BingPrescribedOpenHit
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- All compact convex targets and all disjoint rooms are supplied before
the physical composition. Each operation uses the actual previous carrier.
The future targets remain outside it because their rooms are disjoint. -/
theorem physical_convex_batch {ι : Type} [DecidableEq ι] {a : E}
    (s : Stage {a} univ) (I : Finset ι) (W K : ι → Set E)
    (openW : ∀ i ∈ I, IsOpen (W i)) (connW : ∀ i ∈ I, IsPreconnected (W i))
    (safe : ∀ i ∈ I, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i ∈ I, (W i ∩ s.carrier).Nonempty)
    (compact : ∀ i ∈ I, IsCompact (K i)) (convex : ∀ i ∈ I, Convex ℝ (K i))
    (nonempty : ∀ i ∈ I, (K i).Nonempty)
    (outside : ∀ i ∈ I, K i ⊆ W i \ s.carrier)
    (separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j)) :
    ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ Confined I W P ∧
      s.carrier ⊆ P '' s.carrier ∧ ∀ i ∈ I, K i ⊆ interior (P '' s.carrier) := by
  classical
  have go (J : Finset ι) (hJI : J ⊆ I) :
      ∃ P : E ≃ₜ E, IsPLHomeomorphOn P univ univ ∧ Confined J W P ∧
        s.carrier ⊆ P '' s.carrier ∧ ∀ i ∈ J, K i ⊆ interior (P '' s.carrier) := by
    induction J using Finset.induction_on with
    | empty =>
      exact ⟨Homeomorph.refl E,identity_PL,(fun _ => Or.inl rfl),(fun y h => ⟨y,h,rfl⟩),by simp⟩
    | @insert j J hj ih =>
      have hjI := hJI (Finset.mem_insert_self j J)
      have hsub : J ⊆ I := (Finset.subset_insert j J).trans hJI
      obtain ⟨P,hP,hconf,hinc,hold⟩ := ih hsub
      have hfix : EqOn P id ((euclideanInside ∩ univ) \ {a})ᶜ :=
        (confined_fix hconf).mono (compl_subset_compl.mpr (iUnion₂_subset (fun i hi => safe i (hsub hi))))
      let t := transferredStage s P (Homeomorph.refl E) hP hfix (fun _ _ => rfl)
      have he : t.carrier = P '' s.carrier := rfl
      have ht : (W j ∩ t.carrier).Nonempty := by
        obtain ⟨y,hyw,hyd⟩ := touch j hjI
        exact ⟨y,hyw,he.symm ▸ hinc hyd⟩
      have future : EqOn P id (W j) := by
        intro y hy
        obtain eq | ⟨i,hi,old,_⟩ := hconf y
        · exact eq
        · have hij : i ≠ j := fun eq => hj (eq ▸ hi)
          exact (disjoint_left.mp (separate i (hsub hi) j hjI hij) old hy).elim
      have nextK : K j ⊆ W j \ t.carrier := by
        intro y hy
        obtain ⟨hyw,hyd⟩ := outside j hjI hy
        refine ⟨hyw,?_⟩
        intro hyt
        obtain ⟨z,hz,eq⟩ := he.subset hyt
        exact hyd ((P.injective (eq.trans (future hyw).symm)) ▸ hz)
      obtain ⟨H,hH,fix,inc,hit⟩ := physical_convex_capture t (openW j hjI)
        (connW j hjI) ht (compact j hjI) (convex j hjI) (nonempty j hjI) nextK
      have eqD : (P.trans H) '' s.carrier = H '' t.carrier := by
        change (H ∘ P) '' s.carrier = _
        rw [image_comp,he]
      refine ⟨P.trans H,hP.trans hH,?_,eqD.symm ▸ (show s.carrier ⊆ H '' t.carrier from hinc.trans inc),?_⟩
      · intro y
        change H (P y) = y ∨ _
        by_cases hW : P y ∈ W j
        · have hyW : y ∈ W j := by
            obtain hp | ⟨i,hi,_,hpy⟩ := hconf y
            · exact hp ▸ hW
            · have hij : i ≠ j := fun eq => hj (eq ▸ hi)
              exact (disjoint_left.mp (separate i (hsub hi) j hjI hij) hpy hW).elim
          exact Or.inr ⟨j,Finset.mem_insert_self _ _,hyW,stays H fix hW⟩
        · have hx : H (P y) = P y := fix hW
          obtain hp | ⟨i,hi,hy,hpy⟩ := hconf y
          · exact Or.inl (hx.trans hp)
          · exact Or.inr ⟨i,Finset.mem_insert_of_mem hi,hy,hx.symm ▸ hpy⟩
      · intro i hi
        rw [eqD]
        obtain rfl | hi := Finset.mem_insert.mp hi
        · exact hit
        · exact (hold i hi).trans (interior_mono inc)
  exact go I (Finset.Subset.refl _)

/-- Charge the whole finite convex capture once. The number of targets does
not multiply either bill: each moved point remains in its own room. -/
theorem paid_convex_batch {ι : Type} [DecidableEq ι] {a : E} {Ω : Set E}
    (s : Stage {a} univ) (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (I : Finset ι) (W K : ι → Set E)
    (openW : ∀ i ∈ I, IsOpen (W i)) (connW : ∀ i ∈ I, IsPreconnected (W i))
    (safe : ∀ i ∈ I, W i ⊆ (euclideanInside ∩ univ) \ {a})
    (touch : ∀ i ∈ I, (W i ∩ s.carrier).Nonempty)
    (compact : ∀ i ∈ I, IsCompact (K i)) (convex : ∀ i ∈ I, Convex ℝ (K i))
    (nonempty : ∀ i ∈ I, (K i).Nonempty)
    (outside : ∀ i ∈ I, K i ⊆ W i \ s.carrier)
    (separate : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (W i) (W j))
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : ∀ i ∈ I, ∀ x ∈ W i, ∀ y ∈ W i, dist x y < α/2)
    (hi : ∀ i ∈ I, ∀ x ∈ W i, ∀ y ∈ W i, dist (s.chart.symm x) (s.chart.symm y) < β/2) :
    ∃ (t : Stage {a} univ) (b : ActualPaidBlock Ω (⋃ i ∈ I, W i) s t α β),
      Confined I W b.physical ∧ s.carrier ⊆ t.carrier ∧
      ∀ i ∈ I, K i ⊆ interior t.carrier := by
  obtain ⟨P,hP,conf,inc,hit⟩ := physical_convex_batch s I W K openW connW safe touch
    compact convex nonempty outside separate
  have fw (x : E) : dist ((s.chart.trans P) x) (s.chart x) < α/2 := by
    change dist (P (s.chart x)) (s.chart x) < α/2
    obtain eq | ⟨i,hI,hold,hnew⟩ := conf (s.chart x)
    · rw [eq,dist_self]; exact half_pos hα
    · exact hf i hI _ hnew _ hold
  have inv (y : E) : dist ((s.chart.trans P).symm y) (s.chart.symm y) < β/2 := by
    change dist (s.chart.symm (P.symm y)) (s.chart.symm y) < β/2
    obtain eq | ⟨i,hI,hnew,hold⟩ := conf (P.symm y)
    · rw [P.apply_symm_apply] at eq
      rw [← eq,dist_self]; exact half_pos hβ
    · rw [P.apply_symm_apply] at hold
      exact hi i hI _ hnew _ hold
  obtain ⟨t,b,hb⟩ := charge_motion s hΩ heΩ (iUnion₂_subset safe) P hP (confined_fix conf)
    hα hβ fw inv
  have hD := b.carrier.trans (congrArg (fun F : E ≃ₜ E => F '' s.carrier) hb)
  exact ⟨t,b,hb.symm ▸ conf,hD.symm ▸ inc,fun i hi => hD.symm ▸ hit i hi⟩

end RauzyN4.BingFiniteConvexCapture

end -- source-local noncomputable section
end BingFrozenSource03

section BingFrozenSource04
/- BEGIN RauzyN4.BingReservedConvexSuccessor 5c8237efc8b05977216d883e20656602377f342a4c7e0170d2bdbd41b93f3859 -/

noncomputable section
open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingReservedConvexSuccessor
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit
open BingPaidConvexCapture BingPersistentRoomCoordinates R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

/-- Two arbitrary compact convex targets are declared before the first
operation. Reserving the complete second room in the first source
correction preserves its inverse coordinates pointwise. The second paid
capture therefore starts on the actual first output with its original bill. -/
theorem two_prescribed_cores {a : E} (s : Stage {a} univ) {Ω W V K L : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    (hW : IsOpen W) (cW : IsPreconnected W)
    (hV : IsOpen V) (cV : IsPreconnected V)
    (safeW : W ⊆ (euclideanInside ∩ univ) \ {a})
    (safeV : V ⊆ (euclideanInside ∩ univ) \ {a})
    (reserve : closure V ⊆ euclideanInside) (disjoint : Disjoint W V)
    (touchW : (W ∩ s.carrier).Nonempty) (touchV : (V ∩ s.carrier).Nonempty)
    (hK : IsCompact K) (cK : Convex ℝ K) (neK : K.Nonempty) (oldK : K ⊆ W \ s.carrier)
    (hL : IsCompact L) (cL : Convex ℝ L) (neL : L.Nonempty) (oldL : L ⊆ V \ s.carrier)
    {α β γ δ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ) (hδ : 0 < δ)
    (fw : ∀ x ∈ W, ∀ y ∈ W, dist x y < α/2)
    (iw : ∀ x ∈ W, ∀ y ∈ W, dist (s.chart.symm x) (s.chart.symm y) < β/2)
    (fv : ∀ x ∈ V, ∀ y ∈ V, dist x y < γ/2)
    (iv : ∀ x ∈ V, ∀ y ∈ V, dist (s.chart.symm x) (s.chart.symm y) < δ/2) :
    ∃ (t u : Stage {a} univ) (_first : ActualPaidBlock Ω W s t α β)
      (_second : ActualPaidBlock Ω V t u γ δ),
      s.carrier ⊂ t.carrier ∧ t.carrier ⊂ u.carrier ∧
      K ⊆ interior t.carrier ∧ K ⊆ interior u.carrier ∧ L ⊆ interior u.carrier ∧
      Disjoint L t.carrier ∧ EqOn t.chart.symm s.chart.symm V ∧
      t.chart.symm '' V = s.chart.symm '' V ∧
      (∀ x, dist (u.chart x) (s.chart x) < α+γ) ∧
      ∀ y, dist (u.chart.symm y) (s.chart.symm y) < β+δ := by
  have original : range e ⊆ Ω \ closure V := by
    intro q hq
    exact ⟨heΩ hq,fun h => actualComplementPair.left_subset_compl (reserve h)
      (boundaryEmbedding_range.subset hq)⟩
  obtain ⟨t,b,inc,hitK⟩ := paid_convex_capture s (hΩ.sdiff isClosed_closure) original
    hW cW safeW touchW hK cK neK oldK hα hβ fw iw
  have fixV : EqOn b.physical id V := by
    intro y hy
    exact b.physicalFix (fun hw => disjoint_left.mp disjoint hw hy)
  have invV : EqOn b.physical.symm id V := by
    intro y hy
    exact b.physical.symm_apply_eq.mpr (fixV hy).symm
  have coordinates : EqOn t.chart.symm s.chart.symm V := by
    intro y hy
    rw [b.chart]
    change b.source ((s.chart.trans b.physical).symm y) = s.chart.symm y
    have fixed : b.source ((s.chart.trans b.physical).symm y) =
        (s.chart.trans b.physical).symm y := by
      apply b.sourceFix
      intro hm
      have inRegion : y ∈ Ω \ closure V := by
        have hreg : (s.chart.trans b.physical) ((s.chart.trans b.physical).symm y) ∈
            Ω \ closure V := hm.1
        simpa only [Homeomorph.apply_symm_apply] using hreg
      exact inRegion.2 (subset_closure hy)
    rw [fixed]
    change s.chart.symm (b.physical.symm y) = s.chart.symm y
    rw [invV hy,id_eq]
  have outsideL : L ⊆ V \ t.carrier := by
    intro y hy
    obtain ⟨hv,hd⟩ := oldL hy
    refine ⟨hv,?_⟩
    intro ht
    obtain ⟨z,hz,eq⟩ := b.carrier.subset ht
    exact hd ((b.physical.injective (eq.trans (fixV hv).symm)) ▸ hz)
  have touch : (V ∩ t.carrier).Nonempty := by
    obtain ⟨x,hx,hD⟩ := touchV
    exact ⟨x,hx,inc.subset hD⟩
  have inherited : ∀ x ∈ V, ∀ y ∈ V,
      dist (t.chart.symm x) (t.chart.symm y) < δ/2 := by
    intro x hx y hy
    rw [coordinates hx,coordinates hy]
    exact iv x hx y hy
  obtain ⟨u,c,inc',hitL⟩ := paid_convex_capture t hΩ heΩ hV cV safeV touch
    hL cL neL outsideL hγ hδ fv inherited
  refine ⟨t,u,enlarge_correction_region b sdiff_subset,c,inc,inc',hitK,
    hitK.trans (interior_mono inc'.subset),hitL,?_,coordinates,coordinates.image_eq,?_,?_⟩
  · exact disjoint_left.mpr (fun y hy => (outsideL hy).2)
  · intro x
    exact (dist_triangle _ (t.chart x) _).trans_lt (by
      have h₀ := b.forward x
      have h₁ := c.forward x
      linarith)
  · intro y
    exact (dist_triangle _ (t.chart.symm y) _).trans_lt (by
      have h₀ := b.inverse y
      have h₁ := c.inverse y
      linarith)

end RauzyN4.BingReservedConvexSuccessor

end -- source-local noncomputable section
end BingFrozenSource04

section BingFrozenSource05
/- BEGIN RauzyN4.BingOriginalWindowConvexCapture 128548f10c47b787e0c67b498fd657d453b0562707edd1e96b575aa8683eaa4b -/

noncomputable section

open Set Metric Topology Filter
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingOriginalWindowConvexCapture

open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit
open BingPaidConvexCapture BingAnchoredPairedWindow BingRenewableFace
open BingOriginalDenseMarks (sphereParameter)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

/-- The actual anchored paired window always contains an entire positive
radius closed ball outside the incoming carrier. Thus the prescribed-core
service below has genuinely nonempty inputs for every positive pair of
budgets. -/
theorem exterior_window_ball {a : E} (s : Stage {a} univ) (p : S2)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (q : E) (ρ : ℝ), 0 < ρ ∧
      closedBall q ρ ⊆ window s p α β \ s.carrier := by
  classical
  let W := window s p α β
  obtain ⟨hW,_,hxW,_,_,_,_,_,_⟩ := window_geometry s p hα hβ
  have hxfr : s.chart p.val ∈ frontier s.carrier :=
    s.boundary.subset (mem_image_of_mem s.chart p.property)
  have hn : (W \ s.carrier).Nonempty := by
    by_contra h
    have hsub : W ⊆ s.carrier := by
      intro y hy
      by_contra hyd
      exact h ⟨y,hy,hyd⟩
    exact hxfr.2 (interior_maximal hsub hW hxW)
  obtain ⟨q,hq⟩ := hn
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp
    ((hW.sdiff s.pl.isPolyhedron.isClosed).mem_nhds hq)
  refine ⟨q,r / 2,half_pos hr,?_⟩
  intro y hy
  exact hball (mem_ball.mpr
    ((mem_closedBall.mp hy).trans_lt (half_lt_self hr)))

/-- The window is determined by the incoming chart and the two budgets.
Every compact convex kernel declared inside its exterior can then be
captured in full, with the actual source correction and one paid block. -/
theorem prescribed_window_capture {a : E} (s : Stage {a} univ) (p : S2)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    {K : Set E} (hK : IsCompact K) (hconv : Convex ℝ K)
    (hne : K.Nonempty) (hKW : K ⊆ window s p α β \ s.carrier) :
    ∃ (t : Stage {a} univ)
      (_b : ActualPaidBlock Ω (window s p α β) s t α β),
      s.carrier ⊂ t.carrier ∧ K ⊆ interior t.carrier := by
  obtain ⟨hW,hc,hx,hs,_,_,_,hf,hi⟩ := window_geometry s p hα hβ
  have touch : (window s p α β ∩ s.carrier).Nonempty :=
    ⟨s.chart p.val,hx,s.pl.isPolyhedron.isClosed.frontier_subset
      (s.boundary.subset (mem_image_of_mem s.chart p.property))⟩
  exact paid_convex_capture s hΩ heΩ hW hc
    (fun y hy => ⟨⟨(hs hy).1,mem_univ _⟩,(hs hy).2⟩)
    touch hK hconv hne hKW hα hβ hf hi

/-- A closed ball of any preassigned radius that fits in the actual
exterior window is captured without replacing it by a smaller output ball. -/
theorem prescribed_window_closedBall {a q : E} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (s : Stage {a} univ) (p : S2) {Ω : Set E}
    (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hKW : closedBall q ρ ⊆ window s p α β \ s.carrier) :
    ∃ (t : Stage {a} univ)
      (_b : ActualPaidBlock Ω (window s p α β) s t α β),
      s.carrier ⊂ t.carrier ∧ closedBall q ρ ⊆ interior t.carrier := by
  exact prescribed_window_capture s p hΩ heΩ hα hβ
    (isCompact_closedBall q ρ) (convex_closedBall q ρ)
    ⟨q,mem_closedBall_self hρ⟩ hKW

/-- An unconditional original-n4 instance. The true face seed, its work
window, and a literal positive-radius exterior ball are chosen first.
Every subsequently prescribed compact convex kernel in that fixed window
is served. The final conjunct actually serves the displayed ball, so the
universal service assertion is not supported by an empty premise. -/
theorem original_prepaid_region {a : E} (ha : a ∈ euclideanInside)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ (f : FaceStage a) (q : E) (ρ : ℝ),
      0 < ρ ∧
      IsOpen (window f.s (sphereParameter f.i) α β \ f.s.carrier) ∧
      closedBall q ρ ⊆ window f.s (sphereParameter f.i) α β \ f.s.carrier ∧
      (∀ K : Set E, IsCompact K → Convex ℝ K → K.Nonempty →
        K ⊆ window f.s (sphereParameter f.i) α β \ f.s.carrier →
        ∃ (t : Stage {a} univ)
          (_b : ActualPaidBlock Ω (window f.s (sphereParameter f.i) α β) f.s t α β),
          f.s.carrier ⊂ t.carrier ∧ K ⊆ interior t.carrier) ∧
      ∃ (t : Stage {a} univ)
        (_b : ActualPaidBlock Ω (window f.s (sphereParameter f.i) α β) f.s t α β),
        f.s.carrier ⊂ t.carrier ∧ closedBall q ρ ⊆ interior t.carrier := by
  obtain ⟨f⟩ := original_face_seed ha
  obtain ⟨q,ρ,hρ,hball⟩ := exterior_window_ball f.s (sphereParameter f.i) hα hβ
  have hW := (window_geometry f.s (sphereParameter f.i) hα hβ).1
  obtain ⟨t,b,hstrict,hcapture⟩ := prescribed_window_closedBall hρ.le f.s
    (sphereParameter f.i) hΩ heΩ hα hβ hball
  refine ⟨f,q,ρ,hρ,hW.sdiff f.s.pl.isPolyhedron.isClosed,hball,?_,
    t,b,hstrict,hcapture⟩
  intro K hK hconv hne hKV
  exact prescribed_window_capture f.s (sphereParameter f.i) hΩ heΩ hα hβ
    hK hconv hne hKV

end RauzyN4.BingOriginalWindowConvexCapture

end -- source-local noncomputable section
end BingFrozenSource05

section BingFrozenSource06
/- BEGIN RauzyN4.BingOriginalPairedBoundaryAccess 9711651535326dc58cc02cdfcf357bee3b4d7b31793a93f31b19fa5c17083fe4 -/

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingOriginalPairedBoundaryAccess
open BingOriginalSphereRetraction BingActualPairedStage BingPrescribedOpenHit
open BingAnchoredPairedWindow BingNearestOuterAdvance
open R148ActualEuclideanBoundarySphere R148ActualSphereCompactification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

/-- The literal original interior has one small-path scale before all
endpoints. This transports the already proved original M0 theorem to the
same Euclidean coordinates used by the actual stage charts. -/
theorem original_small_paths :
    ∀ ε > 0, ∃ δ > 0, ∀ x ∈ euclideanInside, ∀ y ∈ euclideanInside,
      dist x y < δ → JoinedIn (euclideanInside ∩ ball x ε) x y := by
  intro ε hε
  let h := planeEuclideanHomeomorph
  have hc := R148ActualSphereSides.originalPlaneTile_isCompact
  have hf : UniformContinuousOn h (planeTranslate 0) :=
    hc.uniformContinuousOn_of_continuous h.continuous.continuousOn
  have hg : UniformContinuousOn h.symm (h '' planeTranslate 0) :=
    (hc.image h.continuous).uniformContinuousOn_of_continuous h.symm.continuous.continuousOn
  obtain ⟨η,hη,forward⟩ := (Metric.uniformContinuousOn_iff.mp hf) ε hε
  obtain ⟨ρ,hρ,paths⟩ :=
    R148ActualStoppingCellUniformOpenPaths.original_interior_uniform_small_paths η hη
  obtain ⟨δ,hδ,inverse⟩ := (Metric.uniformContinuousOn_iff.mp hg) ρ hρ
  refine ⟨δ,hδ,?_⟩
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩ huv
  have huC : u ∈ planeTranslate 0 := interior_subset hu
  have hvC : v ∈ planeTranslate 0 := interior_subset hv
  have source : dist u v < ρ := by
    simpa only [h,Homeomorph.symm_apply_apply] using
      inverse (h u) (mem_image_of_mem h huC) (h v) (mem_image_of_mem h hvC) huv
  apply ((paths u hu v hv source).map h.continuous).mono
  rintro z ⟨w,hw,rfl⟩
  exact ⟨mem_image_of_mem h hw.1,forward w (interior_subset hw.1) u huC hw.2⟩

/-- All inputs to the access scale are exposed. The anchor ball is a ball
in the fixed original interior; the inverse modulus is measured on the
fixed compact original tile; the path modulus is the original interior M0.
No clearance of the current carrier from the original boundary occurs. -/
structure AccessData {a : E} (s : Stage {a} univ) (α β : ℝ) where
  anchorRadius : ℝ
  inverseRadius : ℝ
  pathRadius : ℝ
  endpointRadius : ℝ
  anchor_pos : 0 < anchorRadius
  inverse_pos : 0 < inverseRadius
  path_pos : 0 < pathRadius
  endpoint_pos : 0 < endpointRadius
  anchor : ball a anchorRadius ⊆ euclideanInside
  inverse : ∀ x ∈ euclideanTile, ∀ y ∈ euclideanTile,
    dist x y < inverseRadius → dist (s.chart.symm x) (s.chart.symm y) < β/8
  formula : pathRadius = min (α/32) (min (inverseRadius/4) (anchorRadius/8))
  paths : ∀ x ∈ euclideanInside, ∀ y ∈ euclideanInside,
    dist x y < endpointRadius → JoinedIn (euclideanInside ∩ ball x pathRadius) x y

def AccessData.radius {a : E} {s : Stage {a} univ} {α β : ℝ}
    (C : AccessData s α β) : ℝ := min (C.endpointRadius/4) (C.anchorRadius/8)

theorem AccessData.radius_pos {a : E} {s : Stage {a} univ} {α β : ℝ}
    (C : AccessData s α β) : 0 < C.radius :=
  lt_min (by have := C.endpoint_pos; positivity) (by have := C.anchor_pos; positivity)

/-- The access radius is chosen before the original boundary point, its
requested final accuracy, or a frontier label. It uses original interior
M0 and the incoming inverse chart on the compact original tile. It does
not use the minimum clearance of the whole moving frontier from the
original boundary. Every sufficiently close frontier label has its
paired window accumulating on that prescribed boundary point. -/
theorem uniform_boundary_access_data {a : E} (s : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ C : AccessData s α β, ∀ q ∈ range e, ∀ p : S2,
      dist (s.chart p.val) q < C.radius → q ∈ closure (window s p α β) := by
  have haU : a ∈ euclideanInside := s.inside (interior_subset (s.core (mem_singleton a)))
  obtain ⟨R,hR,anchor⟩ := Metric.mem_nhds_iff.mp (euclideanInside_isOpen.mem_nhds haU)
  obtain ⟨b,hb,inverse⟩ := Metric.uniformContinuousOn_iff.mp
    (euclideanTile_isCompact.uniformContinuousOn_of_continuous s.chart.symm.continuous.continuousOn)
    (β/8) (by positivity)
  let r := min (α/32) (min (b/4) (R/8))
  have hr : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have ra : r ≤ α/32 := min_le_left ..
  have rb : r ≤ b/4 := (min_le_right ..).trans (min_le_left ..)
  have rR : r ≤ R/8 := (min_le_right ..).trans (min_le_right ..)
  obtain ⟨d,hd,paths⟩ := original_small_paths r hr
  let δ := min (d/4) (R/8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have dd : δ ≤ d/4 := min_le_left ..
  have dR : δ ≤ R/8 := min_le_right ..
  let C : AccessData s α β :=
    ⟨R,b,r,d,hR,hb,hr,hd,anchor,inverse,rfl,paths⟩
  refine ⟨C,?_⟩
  intro q hq p close
  change dist (s.chart p.val) q < δ at close
  let x := s.chart p.val
  have hxD : x ∈ s.carrier := s.pl.isPolyhedron.isClosed.frontier_subset
    (s.boundary.subset (mem_image_of_mem s.chart p.property))
  have hxU : x ∈ euclideanInside := s.inside hxD
  have hxT : x ∈ euclideanTile := interior_subset (euclideanInside_eq_interior ▸ hxU)
  have hqC : q ∈ closure euclideanInside := by
    rw [closureInside]
    exact euclideanTile_isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset hq)
  have qfar : R ≤ dist q a := by
    by_contra! h
    exact actualComplementPair.left_subset_compl (anchor h) (boundaryEmbedding_range.subset hq)
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hyB,hyU⟩ := _root_.mem_closure_iff.mp hqC
    (ball q (min ε δ)) isOpen_ball (mem_ball_self (lt_min hε hδ))
  have hyq : dist y q < δ := (mem_ball.mp hyB).trans_le (min_le_right ..)
  have hxy : dist x y < d := by
    have tri := dist_triangle_right x y q
    change dist x q < δ at close
    linarith
  obtain ⟨γ,hγ⟩ := paths x hxU y hyU hxy
  let T := ((euclideanInside \ {a}) ∩ ball x (α/8)) ∩ s.chart.symm ⁻¹' ball p.val (β/8)
  have trace : range γ ⊆ T := by
    rintro z ⟨t,rfl⟩
    obtain ⟨hU,hB⟩ := hγ t
    have hzx : dist (γ t) x < r := hB
    have away : γ t ∉ ({a} : Set E) := by
      intro eq
      have eq' : γ t = a := mem_singleton_iff.mp eq
      have dax : dist a x < r := eq' ▸ hzx
      have tri := dist_triangle q x a
      rw [dist_comm q x,dist_comm x a] at tri
      change dist x q < δ at close
      linarith
    refine ⟨⟨⟨hU,away⟩,show dist (γ t) x < α/8 by linarith⟩,?_⟩
    have hzT : γ t ∈ euclideanTile := interior_subset (euclideanInside_eq_interior ▸ hU)
    have hh := inverse (γ t) hzT x hxT (show dist (γ t) x < b by linarith)
    change dist (s.chart.symm (γ t)) p.val < β/8
    simpa only [x,s.chart.symm_apply_apply] using hh
  have xmem : x ∈ range γ := ⟨0,γ.source⟩
  have ymem : y ∈ range γ := ⟨1,γ.target⟩
  have inWindow : y ∈ window s p α β :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn xmem trace ymem
  exact ⟨y,inWindow,(dist_comm q y).trans_lt ((mem_ball.mp hyB).trans_le (min_le_left ..))⟩

/-- Existential scale wrapper for the completely exposed original access
data. The endpoint and path moduli remain available in the data theorem. -/
theorem uniform_boundary_access {a : E} (s : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ q ∈ range e, ∀ p : S2, dist (s.chart p.val) q < δ →
      q ∈ closure (window s p α β) := by
  obtain ⟨C,hC⟩ := uniform_boundary_access_data s hα hβ
  exact ⟨C.radius,C.radius_pos,hC⟩

/-- One actual paid successor brings a prescribed sufficiently accessible
original boundary point arbitrarily close to its carrier. The paid budgets
are fixed before the point and the final accuracy; the output retains the
old carrier and uses the source correction on the actual physical output. -/
theorem prescribed_boundary_accuracy {a : E} (s : Stage {a} univ)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ q ∈ range e, infDist q s.carrier < δ →
      ∀ η > 0, ∃ (p : S2) (t : Stage {a} univ)
        (_b : ActualPaidBlock Ω (window s p α β) s t α β),
        s.carrier ⊆ t.carrier ∧ infDist q t.carrier < η := by
  classical
  obtain ⟨δ,hδ,access⟩ := uniform_boundary_access s hα hβ
  refine ⟨δ,hδ,?_⟩
  intro q hq near η hη
  have hD : s.carrier.Nonempty := ⟨a,interior_subset (s.core (mem_singleton a))⟩
  have outside : q ∉ s.carrier := fun h => actualComplementPair.left_subset_compl
    (s.inside h) (boundaryEmbedding_range.subset hq)
  obtain ⟨x,hx,eq,_⟩ := nearest_frontier s.pl.isPolyhedron.isCompact hD outside
  obtain ⟨p,hp,px⟩ := s.boundary.symm.subset hx
  let label : S2 := ⟨p,hp⟩
  have acc : q ∈ closure (window s label α β) := access q hq label
    (by change dist (s.chart p) q < δ; rw [px,eq]; exact near)
  obtain ⟨y,hyB,hyW⟩ := _root_.mem_closure_iff.mp acc (ball q η) isOpen_ball (mem_ball_self hη)
  have hit : ∀ O ∈ ({ball q η} : Finset (Set E)), (O ∩ window s label α β).Nonempty := by
    intro O hO
    rw [Finset.mem_singleton] at hO
    exact hO ▸ ⟨y,hyB,hyW⟩
  obtain ⟨t,b,inc,served⟩ := serve_window s label hΩ heΩ hα hβ {ball q η} hit
  obtain ⟨z,hzB,hzI⟩ := served (ball q η) (Finset.mem_singleton.mpr rfl)
  refine ⟨label,t,b,inc,?_⟩
  exact (infDist_le_dist_of_mem (interior_subset hzI)).trans_lt
    ((dist_comm q z).trans_lt (mem_ball.mp hzB))

end RauzyN4.BingOriginalPairedBoundaryAccess

end -- source-local noncomputable section
end BingFrozenSource06

section BingFrozenSource07
/- BEGIN RauzyN4.BingFiniteBoundaryAccessBatch d3211524d3959dca534d25edef290967327235115c3de2394d987e19bb3ffd7e -/

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingFiniteBoundaryAccessBatch
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPrescribedOpenHit BingPaidAccessFamily BingFiniteAccessClasses
open BingNearestOuterAdvance BingOriginalPairedBoundaryAccess R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

/-- Original 0-ULC supplies access to a prescribed boundary point through one
fixed component of an already chosen physical ball. The buffer and the
path scale are fixed before the desired accuracy. -/
theorem closure_component_of_small_paths {x q : E} {V : Set E} {ρ d : ℝ}
    (hd : 0 < d) (hx : x ∈ euclideanInside)
    (hq : q ∈ closure euclideanInside) (buffer : ball x ρ ⊆ V)
    (paths : ∀ u ∈ euclideanInside, ∀ v ∈ euclideanInside,
      dist u v < d → JoinedIn (euclideanInside ∩ ball u ρ) u v)
    (near : dist x q < d/4) :
    q ∈ closure (connectedComponentIn (euclideanInside ∩ V) x) := by
  apply Metric.mem_closure_iff.mpr
  intro η hη
  obtain ⟨y,hyB,hyU⟩ := _root_.mem_closure_iff.mp hq
    (ball q (min η (d/4))) isOpen_ball (mem_ball_self (lt_min hη (by positivity)))
  have hyq : dist y q < d/4 := (mem_ball.mp hyB).trans_le (min_le_right ..)
  have hxy : dist x y < d := by
    have tri := dist_triangle_right x y q
    linarith
  obtain ⟨γ,hγ⟩ := paths x hx y hyU hxy
  have trace : range γ ⊆ euclideanInside ∩ V := by
    rintro z ⟨u,rfl⟩
    exact ⟨(hγ u).1,buffer (hγ u).2⟩
  have xmem : x ∈ range γ := ⟨0,γ.source⟩
  have ymem : y ∈ range γ := ⟨1,γ.target⟩
  have inside : y ∈ connectedComponentIn (euclideanInside ∩ V) x :=
    (isPreconnected_range γ.continuous).subset_connectedComponentIn xmem trace ymem
  exact ⟨y,inside,(dist_comm q y).trans_lt ((mem_ball.mp hyB).trans_le (min_le_left ..))⟩

/-- A common positive scale is fixed before the finite boundary sample and
before all requested final accuracies. Every accessible sample is brought
arbitrarily close to one actual successor carrier, with a single pair of
global budgets independent of the number of samples.

Physical balls covering a fixed compact part of the original tile are
colored first. Their intersections with the original
interior may be disconnected: the actual supports are the components that
meet the old carrier. Within one ball components are equal or disjoint;
within one color distinct balls are disjoint. Thus the finite-class bill
depends only on the ambient Besicovitch number. No clearance of the moving
frontier from the original boundary, or the shape of that frontier, is used
to select the scale. -/
theorem uniform_finite_boundary_accuracy {a : E} (s : Stage {a} univ)
    {Ω : Set E} (hΩ : IsOpen Ω) (heΩ : range e ⊆ Ω)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ (Q : Finset E), (Q : Set E) ⊆ range e →
      (∀ q ∈ Q, infDist q s.carrier < δ) → ∀ η > 0,
      ∃ (W : Set E) (t : Stage {a} univ) (_b : ActualPaidBlock Ω W s t α β),
        s.carrier ⊆ t.carrier ∧ ∀ q ∈ Q, infDist q t.carrier < η := by
  classical
  have haU : a ∈ euclideanInside := s.inside (interior_subset (s.core (mem_singleton a)))
  obtain ⟨R,hR,anchor⟩ := Metric.mem_nhds_iff.mp (euclideanInside_isOpen.mem_nhds haU)
  let F := euclideanTile ∩ (ball a (R/2))ᶜ
  have hF : IsCompact F := euclideanTile_isCompact.of_isClosed_subset
    (euclideanTile_isClosed.inter isOpen_ball.isClosed_compl) inter_subset_left
  obtain ⟨b,hb,inverse⟩ := Metric.uniformContinuousOn_iff.mp
    (euclideanTile_isCompact.uniformContinuousOn_of_continuous s.chart.symm.continuous.continuousOn)
    (β/8) (by positivity)
  obtain ⟨N,τ,hτ,hN⟩ := HasBesicovitchCovering.no_satelliteConfig (α := E)
  let D := min b (min α R)
  have hD : 0 < D := lt_min hb (lt_min hα hR)
  have Db : D ≤ b := min_le_left ..
  have Da : D ≤ α := (min_le_right ..).trans (min_le_left ..)
  have DR : D ≤ R := (min_le_right ..).trans (min_le_right ..)
  let r := D / (16*((N:ℝ)+1))
  have hr : 0 < r := by dsimp [r]; positivity
  have cert : r*(16*((N:ℝ)+1)) = D := div_mul_cancel₀ _ (by positivity)
  have nn : 0 ≤ (N:ℝ) := by positivity
  have rn : 0 ≤ r*(N:ℝ) := mul_nonneg hr.le nn
  have rR : r < R/4 := by nlinarith
  have costA : (N:ℝ)*(2*r) < α/2 := by nlinarith
  have costB : (N:ℝ)*(2*r) < b := by nlinarith
  let pack : Besicovitch.BallPackage F E :=
    ⟨Subtype.val,(fun _ => r),(fun _ => hr),r,(fun _ => le_rfl)⟩
  obtain ⟨L,dis,covered⟩ := Besicovitch.exist_disjoint_covering_families hτ hN pack
  let J := Σ k : Fin N, ↥(L k)
  let V (j : J) := ball j.2.val.val r
  have cover : F ⊆ ⋃ j : J, V j := by
    intro x hx
    have hh := covered ⟨⟨x,hx⟩,rfl⟩
    obtain ⟨k,hk⟩ := mem_iUnion.mp hh
    obtain ⟨u,hu⟩ := mem_iUnion.mp hk
    obtain ⟨hu,hxu⟩ := mem_iUnion.mp hu
    exact mem_iUnion.mpr ⟨⟨k,⟨u,hu⟩⟩,hxu⟩
  obtain ⟨ρ,hρ,buffer⟩ := lebesgue_number_lemma_of_metric hF (fun _ : J => isOpen_ball) cover
  obtain ⟨d,hd,paths⟩ := original_small_paths ρ hρ
  let δ := min (d/4) (R/8)
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have δd : δ ≤ d/4 := min_le_left ..
  have δR : δ ≤ R/8 := min_le_right ..
  refine ⟨δ,hδ,?_⟩
  intro Q boundary close η hη
  let I := ↥(Q : Set E)
  have qfar (q : E) (hq : q ∈ range e) : R ≤ dist q a := by
    by_contra! h
    exact actualComplementPair.left_subset_compl (anchor h) (boundaryEmbedding_range.subset hq)
  have pick (i : I) : ∃ x ∈ frontier s.carrier,
      x ∈ F ∧ dist x i.val = infDist i.val s.carrier := by
    have out : i.val ∉ s.carrier := fun hi => actualComplementPair.left_subset_compl
      (s.inside hi) (boundaryEmbedding_range.subset (boundary i.property))
    obtain ⟨x,hx,eq,_⟩ := nearest_frontier s.pl.isPolyhedron.isCompact
      ⟨a,interior_subset (s.core (mem_singleton a))⟩ out
    refine ⟨x,hx,⟨interior_subset (euclideanInside_eq_interior ▸
      s.inside (s.pl.isPolyhedron.isClosed.frontier_subset hx)),?_⟩,eq⟩
    intro hball
    have hxa : dist x a < R/2 := hball
    have near : dist x i.val < δ := eq.trans_lt (close i.val i.property)
    have far := qfar i.val (boundary i.property)
    have tri := dist_triangle i.val x a
    rw [dist_comm i.val x] at tri
    linarith
  choose x front xf xd using pick
  choose j shelter using fun i : I => buffer (x i) (xf i)
  let c (i : I) := (j i).1
  let z (i : I) : F := (j i).2.val
  have zL (i : I) : z i ∈ L (c i) := (j i).2.property
  let W (i : I) := connectedComponentIn (euclideanInside ∩ ball (z i).val r) (x i)
  let ALL := ⋃ i : I, W i
  have sub (i : I) : W i ⊆ euclideanInside ∩ ball (z i).val r := connectedComponentIn_subset _ _
  have safe (i : I) : W i ⊆ (euclideanInside ∩ univ) \ {a} := by
    intro y hy
    obtain ⟨hyU,hyB⟩ := sub i hy
    refine ⟨⟨hyU,mem_univ _⟩,?_⟩
    intro eq
    have eq' : y = a := mem_singleton_iff.mp eq
    have az : dist a (z i).val < r := eq' ▸ hyB
    have far : R/2 ≤ dist (z i).val a := not_lt.mp (z i).property.2
    rw [dist_comm a (z i).val] at az
    linarith
  have touch (i : I) : (W i ∩ s.carrier).Nonempty := by
    refine ⟨x i,mem_connectedComponentIn ⟨s.inside
      (s.pl.isPolyhedron.isClosed.frontier_subset (front i)),?_⟩,
      s.pl.isPolyhedron.isClosed.frontier_subset (front i)⟩
    exact shelter i (mem_ball_self hρ)
  have acc (i : I) : i.val ∈ closure (W i) := by
    have hq : i.val ∈ closure euclideanInside := by
      rw [closureInside]
      exact euclideanTile_isClosed.frontier_subset
        (boundaryEmbedding_range_eq_frontier.subset (boundary i.property))
    apply closure_component_of_small_paths hd
      (s.inside (s.pl.isPolyhedron.isClosed.frontier_subset (front i))) hq (shelter i) paths
    exact (xd i).trans_lt ((close i.val i.property).trans_le δd)
  have select (i : I) : ∃ y ∈ W i, dist y i.val < η := by
    obtain ⟨y,hyB,hyW⟩ := _root_.mem_closure_iff.mp (acc i)
      (ball i.val η) isOpen_ball (mem_ball_self hη)
    exact ⟨y,hyW,hyB⟩
  choose y yw yq using select
  have same (i k : I) (eq : c i = c k) : W i = W k ∨ Disjoint (W i) (W k) := by
    by_cases hz : z i = z k
    · by_cases he : W i = W k
      · exact Or.inl he
      · refine Or.inr (disjoint_left.mpr ?_)
        intro u hui huk
        apply he
        have eqV : euclideanInside ∩ ball (z i).val r = euclideanInside ∩ ball (z k).val r :=
          congrArg (fun t : F => euclideanInside ∩ ball t.val r) hz
        calc
          W i = connectedComponentIn (euclideanInside ∩ ball (z i).val r) u :=
            connectedComponentIn_eq hui
          _ = connectedComponentIn (euclideanInside ∩ ball (z k).val r) u :=
            congrArg (fun T : Set E => connectedComponentIn T u) eqV
          _ = W k := (connectedComponentIn_eq huk).symm
    · exact Or.inr (((dis (c i)) (zL i) (eq.symm ▸ zL k) hz).mono
        ((sub i).trans (inter_subset_right.trans ball_subset_closedBall))
        ((sub k).trans (inter_subset_right.trans ball_subset_closedBall)))
  have pair (i : I) (u : E) (hu : u ∈ W i) (v : E) (hv : v ∈ W i) : dist u v ≤ 2*r :=
    (dist_triangle_right u v (z i).val).trans
      (by linarith [mem_ball.mp (sub i hu).2,mem_ball.mp (sub i hv).2])
  obtain ⟨P,hP,fix,inc,served,bill⟩ := physical_classes s c W y
    (fun _ => (euclideanInside_isOpen.inter isOpen_ball).connectedComponentIn)
    (fun _ => isPreconnected_connectedComponentIn) safe touch yw same (by positivity) pair
  have allow : ALL ⊆ (euclideanInside ∩ univ) \ {a} := iUnion_subset safe
  have tile : ALL ⊆ euclideanTile := fun u hu =>
    interior_subset (euclideanInside_eq_interior ▸ (allow hu).1.1)
  have fix' : EqOn P.symm id ALLᶜ := fun u hu => P.symm_apply_eq.mpr (fix hu).symm
  have fw (u : E) : dist ((s.chart.trans P) u) (s.chart u) < α/2 :=
    (bill (s.chart u)).trans_lt costA
  have inv (v : E) : dist ((s.chart.trans P).symm v) (s.chart.symm v) < β/2 := by
    change dist (s.chart.symm (P.symm v)) (s.chart.symm v) < β/2
    by_cases hv : v ∈ ALL
    · have bd := bill (P.symm v)
      rw [P.apply_symm_apply,dist_comm] at bd
      exact (inverse _ (tile (stays P.symm fix' hv)) _ (tile hv)
        (bd.trans_lt costB)).trans (by linarith)
    · rw [fix' hv,id_eq,dist_self]
      exact half_pos hβ
  obtain ⟨t,paid,hp⟩ := charge_motion s hΩ heΩ allow P hP fix hα hβ fw inv
  have hC : t.carrier = P '' s.carrier := by rw [paid.carrier,hp]
  refine ⟨ALL,t,paid,hC.symm ▸ inc,?_⟩
  intro q hq
  let i : I := ⟨q,hq⟩
  have hy : y i ∈ t.carrier := hC.symm ▸ interior_subset (served i)
  exact (infDist_le_dist_of_mem hy).trans_lt ((dist_comm q (y i)).trans_lt (yq i))

end RauzyN4.BingFiniteBoundaryAccessBatch

end -- source-local noncomputable section
end BingFrozenSource07

section BingFrozenSource08
/- BEGIN RauzyN4.BingPrescribedPairedLabelRepair 6da4eb59b5d1f94c6bdd6b4481f092b6437992a6593cf135c4ca4aa28775e56f -/

noncomputable section
open Set Metric Topology Filter TopologicalSpace
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear

namespace RauzyN4.BingPrescribedPairedLabelRepair
open BingOriginalSphereRetraction BingActualPairedStage BingStableChartCorrection
open BingPrescribedOpenHit BingAnchoredPairedWindow BingOriginalPairedBoundaryAccess
open BingAttachedAccessDomain BingPairedOpenPocket
open BingGreedyChartChain (chart_solid)
open R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2600000

/-- A physical capture is followed by a source correction on its literal
output. The prescribed boundary point is arbitrarily close to one and the
same frontier label in both coordinate systems. The correction fixes the
source closed ball. No global inverse-label gain is asserted. -/
theorem paired_label_repair {a : E} (s : Stage {a} univ) (p₀ : S2)
    {q : E} (hq : q ∈ range e) {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (access : q ∈ closure (window s p₀ (α/4) (β/4)))
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ (t : Stage {a} univ) (p : S2) (P J : E ≃ₜ E),
      IsPLHomeomorphOn P univ univ ∧ IsPLHomeomorphOn J univ univ ∧
      EqOn P id (window s p₀ (α/4) (β/4))ᶜ ∧
      EqOn J id (closedBall (0:E) 1) ∧
      t.carrier = P '' s.carrier ∧ t.chart = J.symm.trans (s.chart.trans P) ∧
      s.carrier ⊆ t.carrier ∧
      (∀ x, dist (t.chart x) (s.chart x) < α) ∧
      (∀ y, dist (t.chart.symm y) (s.chart.symm y) < β) ∧
      dist q (t.chart p.val) < ε ∧ dist (t.chart.symm q) p.val < η := by
  classical
  let W := window s p₀ (α/4) (β/4)
  obtain ⟨hW,hWc,hxW,hWU,_,_,_,pairF,pairI⟩ :=
    window_geometry s p₀ (show 0 < α/4 by positivity) (show 0 < β/4 by positivity)
  have subsetSource : W ⊆ s.chart.symm ⁻¹' closedBall p₀.val (β/32) := by
    intro z hz
    have hh := (connectedComponentIn_subset _ _ hz).2
    change dist (s.chart.symm z) p₀.val < (β/4)/8 at hh
    change dist (s.chart.symm z) p₀.val ≤ β/32
    linarith
  have qSource : dist (s.chart.symm q) p₀.val ≤ β/32 :=
    (closure_minimal subsetSource (isClosed_closedBall.preimage s.chart.symm.continuous)) access
  have qOutside : q ∉ s.carrier := fun hh => actualComplementPair.left_subset_compl
    (s.inside hh) (boundaryEmbedding_range.subset hq)
  let N := ((ball q (α/16) ∩ ball q ε) ∩
    s.chart.symm ⁻¹' ball (s.chart.symm q) (β/32)) ∩ s.carrierᶜ
  have hN : IsOpen N := (((isOpen_ball.inter isOpen_ball).inter
    (isOpen_ball.preimage s.chart.symm.continuous)).inter s.pl.isPolyhedron.isClosed.isOpen_compl)
  have qN : q ∈ N := ⟨⟨⟨mem_ball_self (by positivity),mem_ball_self hε⟩,
    show dist (s.chart.symm q) (s.chart.symm q) < β/32 by
      simpa only [dist_self] using (show 0 < β/32 by positivity)⟩,qOutside⟩
  obtain ⟨ρ,hρ,shelter⟩ := Metric.mem_nhds_iff.mp (hN.mem_nhds qN)
  let B := ball q ρ
  obtain ⟨y,hyB,hyW⟩ := _root_.mem_closure_iff.mp access B isOpen_ball (mem_ball_self hρ)
  have touch : (W ∩ s.carrier).Nonempty := ⟨s.chart p₀.val,hxW,
    s.pl.isPolyhedron.isClosed.frontier_subset (s.boundary.subset (mem_image_of_mem s.chart p₀.property))⟩
  obtain ⟨P,hP,pFix,inc,capture⟩ := capture_point s hW hWc touch ⟨hyW,(shelter hyB).2⟩
  let L := s.chart.trans P
  have invFix : EqOn P.symm id Wᶜ := fun z hz => P.symm_apply_eq.mpr (pFix hz).symm
  have Lsource (z : E) (hz : z ∈ B) : dist (L.symm z) p₀.val < β/16 := by
    change dist (s.chart.symm (P.symm z)) p₀.val < β/16
    by_cases hzw : z ∈ W
    · have hpw := stays P.symm invFix hzw
      have hh := (connectedComponentIn_subset _ _ hpw).2
      change dist (s.chart.symm (P.symm z)) p₀.val < (β/4)/8 at hh
      linarith
    · rw [invFix hzw,id_eq]
      have hh : dist (s.chart.symm z) (s.chart.symm q) < β/32 := (shelter hz).1.2
      exact (dist_triangle _ (s.chart.symm q) _).trans_lt (by linarith)
  let C := L.symm '' B
  have hC : IsOpen C := L.symm.isOpenMap B isOpen_ball
  have cC : IsPreconnected C := (convex_ball q ρ).isPreconnected.image _ L.symm.continuous.continuousOn
  have imageB (z : E) (hz : z ∈ C) : L z ∈ B := by
    obtain ⟨v,hv,rfl⟩ := hz
    simpa only [L.apply_symm_apply] using hv
  have sourceC (z : E) (hz : z ∈ C) : dist z p₀.val < β/16 := by
    obtain ⟨v,hv,rfl⟩ := hz
    exact Lsource v hv
  have cp (u : E) (hu : u ∈ C) (v : E) (hv : v ∈ C) : dist u v < β/4 :=
    (dist_triangle_right u v p₀.val).trans_lt (by linarith [sourceC u hu,sourceC v hv])
  have ci (u : E) (hu : u ∈ C) (v : E) (hv : v ∈ C) : dist (L u) (L v) < α/4 := by
    have huf : dist (L u) q < α/16 := (shelter (imageB u hu)).1.1.1
    have hvf : dist (L v) q < α/16 := (shelter (imageB v hv)).1.1.1
    exact (dist_triangle_right (L u) (L v) q).trans_lt (by linarith)
  have solid : L '' closedBall (0:E) 1 = P '' s.carrier := by
    change (P ∘ s.chart) '' closedBall (0:E) 1 = _
    rw [image_comp,chart_solid s]
  have cy : L.symm y ∈ closedBall (0:E) 1 := by
    have hy : y ∈ L '' closedBall (0:E) 1 := solid.symm.subset (interior_subset capture)
    rwa [L.image_eq_preimage_symm] at hy
  have ctouch : (C ∩ closedBall (0:E) 1).Nonempty := ⟨L.symm y,⟨y,hyB,rfl⟩,cy⟩
  have cq : L.symm q ∈ C := ⟨q,mem_ball_self hρ,rfl⟩
  have cqout : L.symm q ∉ closedBall (0:E) 1 := by
    intro hm
    have hqD : q ∈ P '' s.carrier := solid.subset ⟨L.symm q,hm,L.apply_symm_apply q⟩
    have qW : q ∉ W := fun hw => actualComplementPair.left_subset_compl (hWU hw).1
      (boundaryEmbedding_range.subset hq)
    obtain ⟨z,hz,eq⟩ := hqD
    exact qOutside ((P.injective (eq.trans (pFix qW).symm)) ▸ hz)
  let V := connectedComponentIn (C \ closedBall (0:E) 1) (L.symm q)
  obtain ⟨p,hp,hpC,v,hv,ray⟩ :=
    component_access_ray isClosed_closedBall hC cC ctouch ⟨cq,cqout⟩
  have hpSphere : p ∈ sphere (0:E) 1 := by
    simpa only [frontier_closedBall (0:E) (by norm_num : (1:ℝ) ≠ 0)] using hp
  have hline : Continuous (fun t : ℝ => p+t • v) := continuous_const.add (continuous_id.smul continuous_const)
  have atZero : (0:ℝ) ∈ (fun t : ℝ => p+t • v) ⁻¹' ball p η := by
    simpa only [mem_preimage,zero_smul,add_zero] using mem_ball_self hη
  obtain ⟨r,hr,near⟩ := Metric.mem_nhds_iff.mp ((isOpen_ball.preimage hline).mem_nhds atZero)
  let t₀ := min (r/2) 1
  have ht₀ : 0 < t₀ := lt_min (half_pos hr) one_pos
  have ht₁ : t₀ ≤ 1 := min_le_right ..
  have htR : t₀ < r := (min_le_left ..).trans_lt (half_lt_self hr)
  let w := p+t₀ • v
  have hwV : w ∈ V := ray t₀ ⟨ht₀,ht₁⟩
  have hwp : dist w p < η := near (mem_ball_zero_iff.mpr (by
    simpa only [Real.norm_eq_abs,abs_of_pos ht₀] using htR))
  have hV : IsOpen V := (hC.sdiff isClosed_closedBall).connectedComponentIn
  have zV : L.symm q ∈ V := mem_connectedComponentIn ⟨cq,cqout⟩
  obtain ⟨J,hJ,jFix,jq⟩ := exists_isPLHomeomorphOn_map_point_eqOn_compl hV
    isPreconnected_connectedComponentIn zV hwV
  have subV : V ⊆ C \ closedBall (0:E) 1 := connectedComponentIn_subset _ _
  have jC : EqOn J id Cᶜ := fun z hz => jFix (fun hv' => hz (subV hv').1)
  have jBall : EqOn J id (closedBall (0:E) 1) := fun z hz => jFix (fun hv' => (subV hv').2 hz)
  have pU : EqOn P id ((euclideanInside ∩ univ) \ {a})ᶜ := pFix.mono
    (compl_subset_compl.mpr (fun z hz => ⟨⟨(hWU hz).1,mem_univ _⟩,(hWU hz).2⟩))
  let t := transferredStage s P J hP pU jBall
  have wF (u : E) (hu : u ∈ W) (v : E) (hv : v ∈ W) : dist u v < α/8 := by
    have hh := pairF u hu v hv
    linarith
  have wI (u : E) (hu : u ∈ W) (v : E) (hv : v ∈ W) :
      dist (s.chart.symm u) (s.chart.symm v) < β/8 := by
    have hh := pairI u hu v hv
    linarith
  have pBill := supported_pair_bill s.chart P pFix
    (show 0 < α/8 by positivity) (show 0 < β/8 by positivity) wF wI
  have jBill := supported_pair_bill L.symm J jC
    (show 0 < β/4 by positivity) (show 0 < α/4 by positivity) cp ci
  have fw (x : E) : dist (t.chart x) (s.chart x) < α := by
    have h₀ := pBill.1 x
    have h₁ : dist (t.chart x) (L x) < α/4 := jBill.2 x
    exact (dist_triangle _ (L x) _).trans_lt (by linarith)
  have iv (y : E) : dist (t.chart.symm y) (s.chart.symm y) < β := by
    have h₀ := pBill.2 y
    have h₁ : dist (t.chart.symm y) (L.symm y) < β/4 := jBill.1 y
    exact (dist_triangle _ (L.symm y) _).trans_lt (by linarith)
  have pfix : J.symm p = p := J.symm_apply_eq.mpr (jBall (sphere_subset_closedBall hpSphere)).symm
  have imageP : t.chart p = L p := by
    change L (J.symm p) = L p
    rw [pfix]
  have invQ : t.chart.symm q = w := jq
  refine ⟨t,⟨p,hpSphere⟩,P,J,hP,hJ,pFix,jBall,rfl,rfl,inc,fw,iv,?_,?_⟩
  · rw [imageP]
    exact (dist_comm q (L p)).trans_lt ((shelter (imageB p hpC)).1.1.2)
  · rw [invQ]
    exact hwp

/-- The original M0 producer selects a positive common access radius before
the prescribed boundary point and before both final errors. The successor
then actually repairs the two errors using the same source sphere point. -/
theorem uniform_prescribed_paired_accuracy {a : E} (s : Stage {a} univ)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ δ > 0, ∀ q ∈ range e, infDist q s.carrier < δ →
      ∀ ε > 0, ∀ η > 0, ∃ (t : Stage {a} univ) (p : S2),
        s.carrier ⊆ t.carrier ∧
        (∀ x, dist (t.chart x) (s.chart x) < α) ∧
        (∀ y, dist (t.chart.symm y) (s.chart.symm y) < β) ∧
        dist q (t.chart p.val) < ε ∧ dist (t.chart.symm q) p.val < η := by
  obtain ⟨δ,hδ,access⟩ := uniform_boundary_access s
    (show 0 < α/4 by positivity) (show 0 < β/4 by positivity)
  refine ⟨δ,hδ,?_⟩
  intro q hq near ε hε η hη
  have outside : q ∉ s.carrier := fun h => actualComplementPair.left_subset_compl
    (s.inside h) (boundaryEmbedding_range.subset hq)
  obtain ⟨x,hx,eq,_⟩ := BingNearestOuterAdvance.nearest_frontier s.pl.isPolyhedron.isCompact
    ⟨a,interior_subset (s.core (mem_singleton a))⟩ outside
  obtain ⟨p,hp,px⟩ := s.boundary.symm.subset hx
  have acc := access q hq (⟨p,hp⟩ : S2)
    (by change dist (s.chart p) q < δ; rw [px,eq]; exact near)
  obtain ⟨t,p',P,J,_,_,_,_,_,_,inc,fw,iv,fp,ip⟩ :=
    paired_label_repair s ⟨p,hp⟩ hq hα hβ acc hε hη
  exact ⟨t,p',inc,fw,iv,fp,ip⟩

end RauzyN4.BingPrescribedPairedLabelRepair

end -- source-local noncomputable section
end BingFrozenSource08

section BingFrozenSource09
/- BEGIN RauzyN4.BingGlobalPairedBoundaryBudget d4fe14772fb79b8469c1063999c216aaec8759473f9f7150731c4ea7924e1ce8 -/

noncomputable section
open Set Metric Topology Filter TopologicalSpace

namespace RauzyN4.BingGlobalPairedBoundaryBudget
open BingOriginalSphereRetraction BingActualPairedStage BingAnchoredPairedWindow
open BingPrescribedPairedLabelRepair R148ActualEuclideanBoundarySphere

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2200000

theorem inside_without_anchor {a : E} (ha : a ∈ euclideanInside) :
    IsPathConnected (euclideanInside \ {a}) := by
  let U : TopologicalSpace.Opens E := ⟨euclideanInside,euclideanInside_isOpen⟩
  let : ConnectedSpace U := Subtype.connectedSpace euclideanInside_isConnected
  let p : U := ⟨a,ha⟩
  have dim : 1 < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank']
    norm_num [E,Module.finrank_fin_fun]
  have punctured : IsPathConnected ({p}ᶜ : Set U) :=
    ChartedSpace.isPathConnected_compl_singleton (E := E) dim p
  have eq : (Subtype.val : U → E) '' ({p}ᶜ : Set U) = euclideanInside \ {a} := by
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      refine ⟨x.property,?_⟩
      intro h
      apply hx
      apply Subtype.ext
      exact mem_singleton_iff.mp h
    · rintro ⟨hz,hza⟩
      refine ⟨⟨z,hz⟩,?_,rfl⟩
      intro h
      apply hza
      exact congrArg (fun x : U => (x:E)) (mem_singleton_iff.mp h)
  rw [← eq]
  exact punctured.image continuous_subtype_val

theorem boundary_in_punctured_closure {a q : E} (ha : a ∈ euclideanInside)
    (hq : q ∈ range e) : q ∈ closure (euclideanInside \ {a}) := by
  have qcl : q ∈ closure euclideanInside := by
    rw [closureInside]
    exact euclideanTile_isClosed.frontier_subset (boundaryEmbedding_range_eq_frontier.subset hq)
  have neq : q ≠ a := fun h => actualComplementPair.left_subset_compl (h.symm ▸ ha)
    (boundaryEmbedding_range.subset hq)
  have pos : 0 < dist q a := dist_pos.mpr neq
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨y,hyB,hyU⟩ := _root_.mem_closure_iff.mp qcl
    (ball q (min ε (dist q a/2))) isOpen_ball (mem_ball_self (lt_min hε (half_pos pos)))
  refine ⟨y,⟨hyU,?_⟩,(dist_comm q y).trans_lt ((mem_ball.mp hyB).trans_le (min_le_left ..))⟩
  intro h
  have eq : y = a := mem_singleton_iff.mp h
  have small : dist y q < dist q a/2 := (mem_ball.mp hyB).trans_le (min_le_right ..)
  rw [eq,dist_comm a q] at small
  linarith

/-- A nonvacuous original instance: for every actual stage and fixed sphere
label, there are fixed positive global budgets such that its paired window
is the whole punctured original interior. The budgets are selected before
the boundary sample and its two final accuracies. They need not be small. -/
theorem global_window_budget {a : E} (s : Stage {a} univ) (p₀ : S2) :
    ∃ α > 0, ∃ β > 0,
      window s p₀ (α/4) (β/4) = euclideanInside \ {a} := by
  obtain ⟨R,hR,physical⟩ := euclideanTile_isCompact.isBounded.subset_ball_lt 0 (s.chart p₀.val)
  obtain ⟨r,hr,source⟩ :=
    (euclideanTile_isCompact.image s.chart.symm.continuous).isBounded.subset_ball_lt 0 p₀.val
  let α := 64*R
  let β := 64*r
  have hα : 0 < α := mul_pos (by norm_num) hR
  have hβ : 0 < β := mul_pos (by norm_num) hr
  refine ⟨α,hα,β,hβ,?_⟩
  let T := ((euclideanInside \ {a}) ∩ ball (s.chart p₀.val) ((α/4)/8)) ∩
    s.chart.symm ⁻¹' ball p₀.val ((β/4)/8)
  have eqT : T = euclideanInside \ {a} := by
    apply Subset.antisymm (fun _ h => h.1.1)
    intro z hz
    have hzT : z ∈ euclideanTile := interior_subset (euclideanInside_eq_interior ▸ hz.1)
    have fp : dist z (s.chart p₀.val) < R := physical hzT
    have ip : dist (s.chart.symm z) p₀.val < r := source (mem_image_of_mem s.chart.symm hzT)
    refine ⟨⟨hz,show dist z (s.chart p₀.val) < (α/4)/8 by dsimp [α]; linarith⟩,?_⟩
    change dist (s.chart.symm z) p₀.val < (β/4)/8
    dsimp [β]
    linarith
  have ha : a ∈ euclideanInside := s.inside (interior_subset (s.core (mem_singleton a)))
  have hx := s.boundary.subset (mem_image_of_mem s.chart p₀.property)
  have hm : s.chart p₀.val ∈ euclideanInside \ {a} :=
    ⟨s.inside (s.pl.isPolyhedron.isClosed.frontier_subset hx),fun h =>
      hx.2 ((mem_singleton_iff.mp h).symm ▸ s.core (mem_singleton a))⟩
  change connectedComponentIn T (s.chart p₀.val) = _
  rw [eqT]
  exact (inside_without_anchor ha).isConnected.isPreconnected.connectedComponentIn hm

/-- Every original boundary point, chosen after two fixed global budgets,
admits an actual monotone successor with one common sphere label realizing
arbitrarily small physical and inverse-coordinate errors. This is a finite
budget theorem; it does not assert summable budgets under iteration. -/
theorem original_common_label_accuracy {a : E} (s : Stage {a} univ) (p₀ : S2) :
    ∃ α > 0, ∃ β > 0, ∀ q ∈ range e, ∀ ε > 0, ∀ η > 0,
      ∃ (t : Stage {a} univ) (p : S2),
        s.carrier ⊆ t.carrier ∧
        (∀ x, dist (t.chart x) (s.chart x) < α) ∧
        (∀ y, dist (t.chart.symm y) (s.chart.symm y) < β) ∧
        dist q (t.chart p.val) < ε ∧ dist (t.chart.symm q) p.val < η := by
  obtain ⟨α,hα,β,hβ,eq⟩ := global_window_budget s p₀
  refine ⟨α,hα,β,hβ,?_⟩
  intro q hq ε hε η hη
  have ha : a ∈ euclideanInside := s.inside (interior_subset (s.core (mem_singleton a)))
  have access : q ∈ closure (window s p₀ (α/4) (β/4)) :=
    eq.symm ▸ boundary_in_punctured_closure ha hq
  obtain ⟨t,p,P,J,_,_,_,_,_,_,inc,fw,iv,fp,ip⟩ :=
    paired_label_repair s p₀ hq hα hβ access hε hη
  exact ⟨t,p,inc,fw,iv,fp,ip⟩

end RauzyN4.BingGlobalPairedBoundaryBudget

end -- source-local noncomputable section
end BingFrozenSource09

