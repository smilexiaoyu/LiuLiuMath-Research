import RauzyN4.R148UnrestrictedMacroThreePairs

/-! Complete 32 macro-three contexts at every real height. A marked bit
records the original carry index and the target colour, including the body
itself. Half-open boundary inequalities retain the original endpoint rule. -/

noncomputable section

namespace RauzyN4.R148CompleteMacroContexts

open Set Coloured R148SteppedSurfaceProjection R148LiteralMacroVertexOracle
open R148OriginalStripTable R148UnrestrictedMacroThreePairs

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 96000
set_option maxHeartbeats 18000000

abbrev Context := Fin 32

def sourceColour : Context → Fin 4 := ![
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2, 2, 2, 3]

def leftEnd : Context → Z4 := ![
  ![0,0,0,0], ![1,-1,0,0], ![0,1,-1,0], ![1,0,-1,0],
  ![0,0,1,-1], ![1,-1,1,-1], ![0,-1,1,1], ![0,1,0,-1],
  ![1,0,0,-1], ![0,0,0,1], ![1,-1,0,1], ![1,1,-1,-1],
  ![0,1,-1,1], ![1,0,-1,1], ![0,0,1,0], ![1,-1,1,0],
  ![0,1,0,0], ![0,0,0,0], ![0,1,-1,0], ![-1,1,1,-1],
  ![0,0,1,-1], ![0,1,0,-1], ![0,0,0,1], ![0,1,-1,1],
  ![1,0,-1,1], ![0,0,1,0], ![0,0,0,0], ![0,0,1,-1],
  ![0,-1,1,1], ![0,1,0,-1], ![0,0,0,1], ![0,0,0,0]]

def rightEnd : Context → Z4 := ![
  ![1,-1,0,0], ![0,1,-1,0], ![1,0,-1,0], ![0,0,1,-1],
  ![1,-1,1,-1], ![0,-1,1,1], ![0,1,0,-1], ![1,0,0,-1],
  ![0,0,0,1], ![1,-1,0,1], ![1,1,-1,-1], ![0,1,-1,1],
  ![1,0,-1,1], ![0,0,1,0], ![1,-1,1,0], ![0,1,0,0],
  ![1,0,0,0], ![0,1,-1,0], ![-1,1,1,-1], ![0,0,1,-1],
  ![0,1,0,-1], ![0,0,0,1], ![0,1,-1,1], ![1,0,-1,1],
  ![0,0,1,0], ![0,1,0,0], ![0,0,1,-1], ![0,-1,1,1],
  ![0,1,0,-1], ![0,0,0,1], ![0,0,1,0], ![0,0,0,1]]

def contextMask : Context → ℕ := ![
  5444517900143586079338181716192914309120, 5444517879861176475686511292254252957696,
  5444517879861137790060288127720289730560, 5444517879861118447247174293653495349248,
  8967646404776111180711627456512, 8888418242261846843118117060608,
  3818125326358750582200029020160, 3818125175243023147963568226304,
  3818125099685159422049244810752, 1282819026041638202761330691584,
  15168425813408801265164357120, 15168425813336743671126429188,
  15166007961697795887753727492, 15164799035878181121139572228,
  5261259685708176358296157700, 309499528566655258701757956,
  309490083833690618922958340, 103808807055861217690528237804596251066368,
  103787539407928620350935571741496311808000, 92898503990977143178534311086835749617664,
  87453986120242127460944202696491293212672, 87453903043492390752586130755043645718528,
  341617111732139234546056267292592832512, 340287883736351900821514638348846628864,
  340287883736350691895695023719671930880, 5516815412209546313249323143405568,
  22393642284702743003631201490596144533733376, 22388197766831849531588730427483202665840640,
  87452568301227009023031797524978609422336, 87452568301227008871916070090742148628480,
  340282366931460989122815258514388156416, 87452568301216492426008328229148388491264]

def mark (c : Context) (k : Fin 37) (j : Fin 4) : Bool :=
  (contextMask c).testBit (k.val * 4 + j.val)

def rowProof (c : Context) (k : Fin 37) (j : Fin 4) : Prop :=
  let q := Kernel.carryVector k
  if mark c k j = true then
    Kernel.rank (sourceColour c,k,j) = 0 ∧
      nonnegativeTest (leftEnd c + q) = true ∧ nonnegativeTest (unitVec j - (rightEnd c + q)) = true
  else
    Kernel.rank (sourceColour c,k,j) ≠ 0 ∨
      nonnegativeTest (0-(rightEnd c + q)) = true ∨ nonnegativeTest ((leftEnd c + q)-unitVec j) = true

instance (c : Context) (k : Fin 37) (j : Fin 4) : Decidable (rowProof c k j) := by
  unfold rowProof
  dsimp only
  split <;> infer_instance

theorem all_context_rows : ∀ c k j, rowProof c k j := by decide

theorem interval_bounds_checked : ∀ c : Context,
    nonnegativeTest (leftEnd c) = true ∧ nonnegativeTest (unitVec (sourceColour c) - rightEnd c) = true ∧
      positiveTest (rightEnd c - leftEnd c) = true := by decide

def firstContext : Fin 4 → Context := ![0,17,26,31]

theorem first_context_checked : ∀ i : Fin 4,
    sourceColour (firstContext i) = i ∧ leftEnd (firstContext i) = 0 := by decide

theorem interval_successor_checked : ∀ c : Context, rightEnd c = unitVec (sourceColour c) ∨
    ∃ d : Context, sourceColour d = sourceColour c ∧ c.val < d.val ∧ leftEnd d = rightEnd c := by decide

theorem separation_checked : ∀ c d : Context, c ≠ d → sourceColour c = sourceColour d →
    nonnegativeTest (leftEnd c - rightEnd d) = true ∨ nonnegativeTest (leftEnd d - rightEnd c) = true := by
  decide

def InInterval (c : Context) (h : ℝ) : Prop := height (leftEnd c) ≤ h ∧ h < height (rightEnd c)

theorem interval_in_source (c : Context) (h : ℝ) (hh : InInterval c h) :
    0 ≤ h ∧ h < R148SteppedSurfaceProjection.weight (sourceColour c) := by
  have a := nonnegativeTest_sound (interval_bounds_checked c).1
  have bnd := nonnegativeTest_sound (interval_bounds_checked c).2.1
  rw [height_subtraction,height_unitVec] at bnd
  exact ⟨a.trans hh.1,by linarith [hh.2]⟩

theorem interval_left_mem (c : Context) : InInterval c (height (leftEnd c)) := by
  have hr := positiveTest_sound (interval_bounds_checked c).2.2
  rw [height_subtraction] at hr
  exact ⟨le_rfl,by linarith⟩

theorem intervals_cover (i : Fin 4) (h : ℝ) (hv : 0 ≤ h ∧ h < R148SteppedSurfaceProjection.weight i) :
    ∃ c : Context, sourceColour c = i ∧ InInterval c h := by
  classical
  let choices := (Finset.univ : Finset Context).filter
    fun c => sourceColour c = i ∧ height (leftEnd c) ≤ h
  have hfirst : firstContext i ∈ choices := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(first_context_checked i).1,?_⟩
    rw [(first_context_checked i).2,height_zero]
    exact hv.1
  obtain ⟨c,hc,hmax⟩ := Finset.exists_max_image choices (fun c => c.val) ⟨_,hfirst⟩
  obtain ⟨_,hsrc,hleft⟩ := Finset.mem_filter.mp hc
  refine ⟨c,hsrc,hleft,?_⟩
  rcases interval_successor_checked c with he | ⟨d,hd,hdc,hed⟩
  · rw [he,height_unitVec,hsrc]
    exact hv.2
  · by_contra hn
    have hnext : d ∈ choices := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,hd.trans hsrc,?_⟩
      rw [hed]
      exact le_of_not_gt hn
    exact (not_lt_of_ge (hmax d hnext)) hdc

theorem intervals_unique {c d : Context} {h : ℝ} (hs : sourceColour c = sourceColour d)
    (hc : InInterval c h) (hd : InInterval d h) : c = d := by
  by_contra ne
  rcases separation_checked c d ne hs with hcd | hdc
  · have sep := nonnegativeTest_sound hcd
    rw [height_subtraction] at sep
    linarith [hc.1,hd.2]
  · have sep := nonnegativeTest_sound hdc
    rw [height_subtraction] at sep
    linarith [hd.1,hc.2]

theorem mark_iff (c : Context) (k : Fin 37) (j : Fin 4) (h : ℝ) (hc : InInterval c h) :
    mark c k j = true ↔ Kernel.rank (sourceColour c,k,j) = 0 ∧
      0 ≤ h + height (Kernel.carryVector k) ∧ h + height (Kernel.carryVector k) < R148SteppedSurfaceProjection.weight j := by
  have cert := all_context_rows c k j
  cases hm : mark c k j with
  | true =>
    have cert' := cert
    simp only [rowProof,hm,if_pos] at cert'
    obtain ⟨rank,lb,ub⟩ := cert'
    have hl := nonnegativeTest_sound lb
    have hr := nonnegativeTest_sound ub
    rw [height_addition] at hl
    rw [height_subtraction,height_unitVec,height_addition] at hr
    exact ⟨fun _ => ⟨rank,by linarith [hc.1],by linarith [hc.2]⟩,fun _ => rfl⟩
  | false =>
    simp only [rowProof,hm,Bool.false_eq_true,if_false] at cert
    constructor
    · intro he
      contradiction
    · rintro ⟨rank,lb,ub⟩
      rcases cert with hn | hr | hl
      · exact (hn rank).elim
      · have hh := nonnegativeTest_sound hr
        rw [height_subtraction,height_zero,height_addition] at hh
        linarith [hc.2]
      · have hh := nonnegativeTest_sound hl
        rw [height_subtraction,height_addition,height_unitVec] at hh
        linarith [hc.1]

/-- Every compatible intersecting placement in the unbounded integer lattice
appears at the stored carry index, and every stored bit realizes the contact. -/
theorem entire_projected_context (c : Context) (h : ℝ) (hc : InInterval c h) (q : Z4) (j : Fin 4) :
    ((0 ≤ h + height q ∧ h + height q < R148SteppedSurfaceProjection.weight j) ∧
      ((P '' macroCarrier (0,sourceColour c) 3) ∩ (P '' macroCarrier (q,j) 3)).Nonempty) ↔
      ∃ k : Fin 37, Kernel.carryVector k = q ∧ mark c k j = true := by
  have hs := interval_in_source c h hc
  constructor
  · rintro ⟨hj,hm⟩
    obtain ⟨k,hk,hphys⟩ := (projected_iff_original_unrestricted _ _ _ h hs hj).mp hm
    subst q
    exact ⟨k,rfl,(mark_iff c k j h hc).mpr
      ⟨(Kernel.pair_nonempty_iff_rank_zero _).mp hphys,hj⟩⟩
  · rintro ⟨k,hk,hm⟩
    subst q
    obtain ⟨rank,hj⟩ := (mark_iff c k j h hc).mp hm
    exact ⟨hj,(projected_iff_original_unrestricted _ _ _ h hs hj).mpr
      ⟨k,rfl,(Kernel.pair_nonempty_iff_rank_zero _).mpr rank⟩⟩

end RauzyN4.R148CompleteMacroContexts
