import RauzyN4.R148ActualStoppingCellOpenCutPathControl
import RauzyN4.R148ActualStoppingCellUniformOpenPaths
import RauzyN4.ContinuousLoopSubdivision
import RauzyN4.BoundedLoopPathAlgebra

/-!
Actual fixed-basepoint loop replacement in a complete stopping-cell open cut.

The complete original path is subdivided by a genuine open-ball cover. Density
selects interior points at the breakpoints, actual open-cut connectors join the
old and new points, and the actual uniform interior-path theorem supplies the
new segments. Complete small difference loops are nullhomotopic in the same
open cut. Finite path algebra removes the intermediate connectors.

At every visit to the prescribed basepoint, the selected interior point is the
basepoint itself and its connector is constant. In particular both endpoints
are fixed. The two public theorems have only actual cells, the geometric
containment in P0, and an interior basepoint as inputs.

The theorem statements use the fixed original geometry and library.
No open-interior simple connectivity or global local-core zero is asserted.
-/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualStoppingCellOpenCutPi1Surjection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
set_option maxRecDepth 6000

private abbrev InteriorCarrier (blocks : OriginalStopping.Blocks) :=
  ↥(interior (OriginalStopping.planeCell blocks))

private abbrev OpenCutCarrier (blocks : OriginalStopping.Blocks)
    (P0 : Set stablePlane) :=
  ↥(OriginalStopping.planeCell blocks ∩ interior P0)

/-- The literal inclusion of the complete cell interior in its P0 open cut. -/
def originalStopping_planeCell_open_cut_inclusion
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (hCP : OriginalStopping.planeCell blocks ⊆ P0) :
    C(↥(interior (OriginalStopping.planeCell blocks)),
      ↥(OriginalStopping.planeCell blocks ∩ interior P0)) where
  toFun x := ⟨x.val, ⟨interior_subset x.property, interior_mono hCP x.property⟩⟩
  continuous_toFun := continuous_subtype_val.subtype_mk _

private theorem homotopic_of_difference_null
    {X : Type*} [TopologicalSpace X] {a b : X}
    (p q : Path a b)
    (h : (p.trans q.symm).Homotopic (Path.refl a)) : p.Homotopic q := by
  have he := congrArg
    (fun z : Path.Homotopic.Quotient a a =>
      z.trans (Path.Homotopic.Quotient.mk q))
    (Path.Homotopic.Quotient.eq.mpr h)
  apply Path.Homotopic.Quotient.eq.mp
  simpa only [Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_refl,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl, Path.Homotopic.Quotient.refl_trans] using he

private theorem concatPaths_homotopic
    {X : Type*} [TopologicalSpace X] (x : ℕ → X)
    (p q : ∀ i, Path (x i) (x (i + 1)))
    (h : ∀ i, (p i).Homotopic (q i)) (n : ℕ) :
    (AllLoopFill.concatPaths x p n).Homotopic (AllLoopFill.concatPaths x q n) := by
  induction n with
  | zero => exact Path.Homotopic.refl _
  | succ n ih => exact ih.hcomp (h n)

private theorem concatPaths_map
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    (x : ℕ → X) (p : ∀ i, Path (x i) (x (i + 1)))
    (f : C(X, Z)) (n : ℕ) :
    (AllLoopFill.concatPaths x p n).map f.continuous =
      AllLoopFill.concatPaths (fun i => f (x i))
        (fun i => (p i).map f.continuous) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change ((AllLoopFill.concatPaths x p n).trans (p n)).map f.continuous =
        (AllLoopFill.concatPaths (fun i => f (x i))
          (fun i => (p i).map f.continuous) n).trans ((p n).map f.continuous)
      rw [Path.map_trans, ih]

private theorem concatPaths_subdivision
    {X J : Type*} [TopologicalSpace X] {x y : X} {p : Path x y}
    {U : J → Set X} (D : LoopSubdivision.CoverSubdivision p.toContinuousMap U)
    (n : ℕ) :
    AllLoopFill.concatPaths (fun i => p (D.time i)) (fun i => D.piece i) n =
      (LoopSubdivision.concatenateTime D.time n).map p.continuous := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [AllLoopFill.concatPaths, LoopSubdivision.concatenateTime, Path.map_trans, ih]
      rfl

private structure NearInteriorDatum
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (hCP : OriginalStopping.planeCell blocks ⊆ P0)
    (a : OpenCutCarrier blocks P0) (ρ τ : ℝ) where
  point : InteriorCarrier blocks
  connector : Path a (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP point)
  point_near : dist (point : stablePlane) (a : stablePlane) < ρ
  connector_near : ∀ t, dist (connector t : stablePlane) (a : stablePlane) < τ

private theorem nearInteriorDatum_nonempty
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (hCP : OriginalStopping.planeCell blocks ⊆ P0)
    (a : OpenCutCarrier blocks P0) (ρ τ : ℝ) (hρ : 0 < ρ) (hτ : 0 < τ) :
    Nonempty (NearInteriorDatum blocks P0 hCP a ρ τ) := by
  obtain ⟨d, hd, hconnect⟩ :=
    RauzyN4.R148ActualStoppingCellOpenCutPathControl.originalStopping_planeCell_open_cut_controlled_connectors
      blocks P0 a.val a.property τ hτ
  have ha : a.val ∈ closure (interior (OriginalStopping.planeCell blocks)) := by
    rw [OriginalStopping.planeCell_regular_closed]
    exact a.property.1
  obtain ⟨q, hq, hqa⟩ := (Metric.mem_closure_iff.mp ha) (min ρ d) (lt_min hρ hd)
  have hqa' : dist q a.val < min ρ d := by
    rw [dist_comm]
    exact hqa
  let qO : InteriorCarrier blocks := ⟨q, hq⟩
  obtain ⟨c, hc⟩ := hconnect
    (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP qO)
    (hqa'.trans_le (min_le_right _ _))
  exact ⟨⟨qO, c, hqa'.trans_le (min_le_left _ _), hc⟩⟩

/-- Every actual loop in the complete cell open cut, based at an interior point,
has a representative in the complete interior with the same fixed basepoint. -/
theorem originalStopping_planeCell_open_cut_based_loop_replacement
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (hCP : OriginalStopping.planeCell blocks ⊆ P0)
    (b : ↥(interior (OriginalStopping.planeCell blocks)))
    (γ : Path
      (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP b)
      (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP b)) :
    ∃ β : Path b b, γ.Homotopic
      (β.map (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP).continuous) := by
  classical
  let ι := originalStopping_planeCell_open_cut_inclusion blocks P0 hCP
  let K : Set stablePlane := range (fun t : unitInterval => (γ t : stablePlane))
  have hK : IsCompact K :=
    isCompact_range (continuous_subtype_val.comp γ.continuous)
  have hKY : K ⊆ OriginalStopping.planeCell blocks ∩ interior P0 := by
    rintro z ⟨t, rfl⟩
    exact (γ t).property
  obtain ⟨σ, hσ, hnull⟩ :=
    RauzyN4.R148ActualStoppingCellOpenCutPathControl.originalStopping_planeCell_open_cut_compact_small_loops_null blocks P0 K hK hKY
  have hτ : 0 < σ / 8 := by linarith
  obtain ⟨κ, hκ, hsmall⟩ :=
    RauzyN4.R148ActualStoppingCellUniformOpenPaths.originalStopping_planeCell_interior_uniform_small_paths blocks (σ / 8) hτ
  let ρ : ℝ := min (σ / 16) (κ / 8)
  have hρ : 0 < ρ := lt_min (by linarith) (by linarith)
  have hρσ : ρ ≤ σ / 16 := min_le_left _ _
  have hρκ : ρ ≤ κ / 8 := min_le_right _ _
  let U : unitInterval → Set (OpenCutCarrier blocks P0) :=
    fun r => (Subtype.val : OpenCutCarrier blocks P0 → stablePlane) ⁻¹'
      Metric.ball (γ r : stablePlane) ρ
  have hU (r : unitInterval) : IsOpen (U r) :=
    Metric.isOpen_ball.preimage continuous_subtype_val
  have hcover (t : unitInterval) : ∃ r, γ t ∈ U r := by
    refine ⟨t, ?_⟩
    change dist (γ t : stablePlane) (γ t : stablePlane) < ρ
    simpa only [dist_self] using hρ
  let D : LoopSubdivision.CoverSubdivision γ.toContinuousMap U :=
    Classical.choice (LoopSubdivision.exists_subdivision γ.toContinuousMap U hU hcover)
  let a : ℕ → OpenCutCarrier blocks P0 := fun i => γ (D.time i)
  have haK (i : ℕ) : (a i : stablePlane) ∈ K := ⟨D.time i, rfl⟩
  have ha0 : a 0 = ι b := by
    change γ (D.time 0) = ι b
    rw [D.start, γ.source]
  have haN : a D.length = ι b := by
    change γ (D.time D.length) = ι b
    rw [D.terminal D.length le_rfl, γ.target]
  have hstartCenter (i : ℕ) :
      dist (a i : stablePlane) (γ (D.label i) : stablePlane) < ρ := by
    exact D.covers i (D.time i) ⟨le_rfl, D.monotone (Nat.le_succ i)⟩
  have hendCenter (i : ℕ) :
      dist (a (i + 1) : stablePlane) (γ (D.label i) : stablePlane) < ρ := by
    exact D.covers i (D.time (i + 1)) ⟨D.monotone (Nat.le_succ i), le_rfl⟩
  have hpieceNear (i : ℕ) (t : unitInterval) :
      dist (D.piece i t : stablePlane) (a i : stablePlane) < 2 * ρ := by
    have hp : dist (D.piece i t : stablePlane) (γ (D.label i) : stablePlane) < ρ :=
      D.piece_mem i t
    have ha := hstartCenter i
    have ht := dist_triangle_right (D.piece i t : stablePlane)
      (a i : stablePlane) (γ (D.label i) : stablePlane)
    linarith
  have hstep (i : ℕ) :
      dist (a i : stablePlane) (a (i + 1) : stablePlane) < 2 * ρ := by
    have hs := hstartCenter i
    have he := hendCenter i
    have ht := dist_triangle_right (a i : stablePlane)
      (a (i + 1) : stablePlane) (γ (D.label i) : stablePlane)
    linarith

  -- Choice is used only away from the given basepoint. Both terminal data are fixed.
  let chosen (z : OpenCutCarrier blocks P0) :
      NearInteriorDatum blocks P0 hCP z ρ (σ / 8) :=
    if hz : z = ι b then
      { point := b
        connector := (Path.refl (ι b)).cast hz rfl
        point_near := by
          have hzb : (z : stablePlane) = (b : stablePlane) :=
            congrArg (fun x : OpenCutCarrier blocks P0 => (x : stablePlane)) hz
          rw [hzb]
          simpa only [dist_self] using hρ
        connector_near := by
          intro t
          change dist (b : stablePlane) (z : stablePlane) < σ / 8
          have hzb : (z : stablePlane) = (b : stablePlane) :=
            congrArg (fun x : OpenCutCarrier blocks P0 => (x : stablePlane)) hz
          rw [hzb]
          simpa only [dist_self] using hτ }
    else Classical.choice (nearInteriorDatum_nonempty blocks P0 hCP z ρ (σ / 8) hρ hτ)
  let q : ℕ → InteriorCarrier blocks := fun i => (chosen (a i)).point
  let y : ℕ → OpenCutCarrier blocks P0 := fun i => ι (q i)
  let c : ∀ i, Path (a i) (y i) := fun i => (chosen (a i)).connector
  have hqNear (i : ℕ) : dist (q i : stablePlane) (a i : stablePlane) < ρ :=
    (chosen (a i)).point_near
  have hcNear (i : ℕ) (t : unitInterval) :
      dist (c i t : stablePlane) (a i : stablePlane) < σ / 8 :=
    (chosen (a i)).connector_near t
  have hq0 : q 0 = b := by
    simp only [q, chosen, dif_pos ha0]
  have hqN : q D.length = b := by
    simp only [q, chosen, dif_pos haN]
  have hy0 : ι b = y 0 := (congrArg ι hq0).symm
  have hyN : ι b = y D.length := (congrArg ι hqN).symm
  let c0 : Path (ι b) (ι b) := (c 0).cast ha0.symm hy0
  let cN : Path (ι b) (ι b) := (c D.length).cast haN.symm hyN
  have hc0 : c0 = Path.refl (ι b) := by
    apply Path.ext
    funext t
    change (chosen (a 0)).connector t = ι b
    rw [ha0]
    have hchosen : chosen (ι b) = _ := dif_pos (rfl : ι b = ι b)
    exact congrArg
      (fun datum : NearInteriorDatum blocks P0 hCP (ι b) ρ (σ / 8) =>
        datum.connector t) hchosen
  have hcN : cN = Path.refl (ι b) := by
    apply Path.ext
    funext t
    change (chosen (a D.length)).connector t = ι b
    rw [haN]
    have hchosen : chosen (ι b) = _ := dif_pos (rfl : ι b = ι b)
    exact congrArg
      (fun datum : NearInteriorDatum blocks P0 hCP (ι b) ρ (σ / 8) =>
        datum.connector t) hchosen
  have hpair (i : ℕ) : dist (q i : stablePlane) (q (i + 1) : stablePlane) < κ := by
    have h0 := hqNear i
    have h1 : dist (a (i + 1) : stablePlane) (q (i + 1) : stablePlane) < ρ := by
      rw [dist_comm]
      exact hqNear (i + 1)
    have ha := hstep i
    have ht0 := dist_triangle (q i : stablePlane) (a i : stablePlane)
      (q (i + 1) : stablePlane)
    have ht1 := dist_triangle (a i : stablePlane) (a (i + 1) : stablePlane)
      (q (i + 1) : stablePlane)
    linarith
  have hβexists (i : ℕ) :
      ∃ p : Path (q i) (q (i + 1)),
        ∀ t, dist (p t : stablePlane) (q i : stablePlane) < σ / 8 := by
    obtain ⟨p, hp⟩ := hsmall (q i : stablePlane) (q i).property
      (q (i + 1) : stablePlane) (q (i + 1)).property (hpair i)
    let pO : Path (q i) (q (i + 1)) :=
      { toFun := fun t => ⟨p t, (hp t).1⟩
        continuous_toFun := p.continuous.subtype_mk _
        source' := Subtype.ext p.source
        target' := Subtype.ext p.target }
    exact ⟨pO, fun t => Metric.mem_ball.mp (hp t).2⟩
  choose βpiece hβNear using hβexists
  let e : ∀ i, Path (y i) (y (i + 1)) := fun i => (βpiece i).map ι.continuous
  let w : ∀ i, Path (a i) (a (i + 1)) :=
    fun i => ((c i).trans (e i)).trans (c (i + 1)).symm
  let S (i : ℕ) : Set (OpenCutCarrier blocks P0) :=
    {z | dist (z : stablePlane) (a i : stablePlane) < σ}
  have hpieceS (i : ℕ) : range (D.piece i) ⊆ S i := by
    rintro z ⟨t, rfl⟩
    change dist (D.piece i t : stablePlane) (a i : stablePlane) < σ
    have hh := hpieceNear i t
    linarith
  have hcS (i : ℕ) : range (c i) ⊆ S i := by
    rintro z ⟨t, rfl⟩
    change dist (c i t : stablePlane) (a i : stablePlane) < σ
    have hh := hcNear i t
    linarith
  have heS (i : ℕ) : range (e i) ⊆ S i := by
    rintro z ⟨t, rfl⟩
    change dist (βpiece i t : stablePlane) (a i : stablePlane) < σ
    have hb := hβNear i t
    have hq := hqNear i
    have ht := dist_triangle (βpiece i t : stablePlane)
      (q i : stablePlane) (a i : stablePlane)
    linarith
  have hcNextS (i : ℕ) : range (c (i + 1)) ⊆ S i := by
    rintro z ⟨t, rfl⟩
    change dist (c (i + 1) t : stablePlane) (a i : stablePlane) < σ
    have hc := hcNear (i + 1) t
    have ha : dist (a (i + 1) : stablePlane) (a i : stablePlane) < 2 * ρ := by
      rw [dist_comm]
      exact hstep i
    have ht := dist_triangle (c (i + 1) t : stablePlane)
      (a (i + 1) : stablePlane) (a i : stablePlane)
    linarith
  have hwS (i : ℕ) : range (w i) ⊆ S i := by
    change range (((c i).trans (e i)).trans (c (i + 1)).symm) ⊆ S i
    rw [Path.trans_range, Path.trans_range, Path.symm_range]
    exact union_subset (union_subset (hcS i) (heS i)) (hcNextS i)
  have hreplace (i : ℕ) : (D.piece i).Homotopic (w i) := by
    let ℓ : Path (a i) (a i) := (D.piece i).trans (w i).symm
    have hℓS : range ℓ ⊆ S i := by
      change range ((D.piece i).trans (w i).symm) ⊆ S i
      rw [Path.trans_range, Path.symm_range]
      exact union_subset (hpieceS i) (hwS i)
    have hℓ : ℓ.Homotopic (Path.refl (a i)) :=
      hnull (a i : stablePlane) (haK i) ℓ (fun t => hℓS ⟨t, rfl⟩)
    exact homotopic_of_difference_null (D.piece i) (w i) hℓ
  have hprefix := concatPaths_homotopic a (fun i => D.piece i) w hreplace D.length
  have hfinite :
      (AllLoopFill.concatPaths a (fun i => D.piece i) D.length).Homotopic
        (((c 0).trans (AllLoopFill.concatPaths y e D.length)).trans (c D.length).symm) :=
    hprefix.trans (AllLoopFill.framed_concat a y c e D.length)
  let β : Path b b :=
    (AllLoopFill.concatPaths q βpiece D.length).cast hq0.symm hqN.symm
  have hmiddle :
      (AllLoopFill.concatPaths y e D.length).cast hy0 hyN = β.map ι.continuous := by
    have hm : AllLoopFill.concatPaths y e D.length =
        (AllLoopFill.concatPaths q βpiece D.length).map ι.continuous :=
      (concatPaths_map q βpiece ι D.length).symm
    rw [hm]
    apply Path.ext
    funext t
    rfl
  have hframe :
      (((c 0).trans (AllLoopFill.concatPaths y e D.length)).trans
        (c D.length).symm).cast ha0.symm haN.symm =
      ((c0.trans (β.map ι.continuous)).trans cN.symm) := by
    rw [Path.cast_trans _ _ ha0.symm hyN haN.symm,
      Path.cast_trans _ _ ha0.symm hy0 hyN,
      Path.cast_symm _ haN.symm hyN, hmiddle]
  have horiginal :
      (AllLoopFill.concatPaths a (fun i => D.piece i) D.length).cast
        ha0.symm haN.symm = D.reparametrize := by
    rw [concatPaths_subdivision D D.length]
    apply Path.ext
    funext t
    rfl
  have hbased := hfinite.pathCast ha0.symm haN.symm
  rw [horiginal, hframe, hc0, hcN, Path.refl_symm] at hbased
  have hfinish :
      (((Path.refl (ι b)).trans (β.map ι.continuous)).trans (Path.refl (ι b))).Homotopic
        (β.map ι.continuous) :=
    ((Path.Homotopic.refl_trans (β.map ι.continuous)).hcomp
      (Path.Homotopic.refl (Path.refl (ι b)))).trans
      (Path.Homotopic.trans_refl (β.map ι.continuous))
  exact ⟨β, (show γ.Homotopic D.reparametrize from ⟨D.original_homotopy⟩).trans
    (hbased.trans hfinish)⟩

/-- The actual interior inclusion induces a surjection of fundamental groups
at every prescribed interior basepoint. This does not assert the source is zero. -/
theorem originalStopping_planeCell_open_cut_pi1_surjective
    (blocks : OriginalStopping.Blocks) (P0 : Set stablePlane)
    (hCP : OriginalStopping.planeCell blocks ⊆ P0)
    (b : ↥(interior (OriginalStopping.planeCell blocks))) :
    Function.Surjective
      (FundamentalGroup.map
        (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP) b) := by
  intro g
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective g
  obtain ⟨β, hβ⟩ :=
    originalStopping_planeCell_open_cut_based_loop_replacement blocks P0 hCP b γ
  refine ⟨Path.Homotopic.Quotient.mk β, ?_⟩
  change (Path.Homotopic.Quotient.mk β).map
      (originalStopping_planeCell_open_cut_inclusion blocks P0 hCP) =
    Path.Homotopic.Quotient.mk γ
  rw [← Path.Homotopic.Quotient.mk_map]
  exact Path.Homotopic.Quotient.eq.mpr hβ.symm

end RauzyN4.R148ActualStoppingCellOpenCutPi1Surjection
