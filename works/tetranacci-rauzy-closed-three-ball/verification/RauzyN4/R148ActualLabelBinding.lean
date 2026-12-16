import RauzyN4.R148CompleteLabelData

/-! Real complete-label occurrence and equal-rank separation across the
two infinite ambient tilings. The finite samples certify existence in
every height context and lift to any absolute central root of that context. -/
noncomputable section
open Set
namespace RauzyN4.R148ActualLabelBinding
open Coloured R148SteppedSurfaceProjection R148SteppedSurfaceHomeomorph R148LiteralMacroVertexOracle
open R148EqualDepthMacroTranslation R148AmbientMacroCover R148LiteralFrameRealization
open R148CubicalCellSemantics R148CubicalAtomPaths R148LiteralMaskSemantics
open R148CompleteMacroContexts R148MarkedNeighbourParents R148GlobalLabelContext
open R148CompleteLabelData
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 32000

def tags (L : List Neighbour) : Set Neighbour := ↑L.toFinset
@[simp] theorem mem_tags (L : List Neighbour) (p : Neighbour) : p ∈ tags L ↔ p ∈ L := by
  simp [tags]

theorem level_eq (b : Bool) : level b = depth b := by cases b <;> rfl
theorem self_carry : Kernel.carryVector 18 = 0 := by decide

theorem slot_mem (b : Bool) (p : Neighbour) (x : R4) (hx : Grid (atom x)) :
    (slotBits b p.1 p.2).testBit (key (atom x)) = true ↔ x ∈ macroCarrier (slotRoot p) (level b) := by
  rw [← bits_spec b p,level_eq]
  exact rawMask_spec _ _ _ hx

theorem root_mem (b : Bool) (c : Context) (x : R4) (hx : Grid (atom x)) :
    (rootBits b c).testBit (key (atom x)) = true ↔ x ∈ macroCarrier (0,sourceColour c) (level b) := by
  simpa only [rootBits,slotRoot,self_carry] using slot_mem b (18,sourceColour c) x hx

theorem selected_iff (c : Context) (p : Neighbour) : p ∈ selected c ↔ active c p = true := by
  obtain ⟨k,j⟩ := p
  simp [selected]

theorem full_mem (b : Bool) (c : Context) (L : List Neighbour) (x : R4) (hx : Grid (atom x)) :
    (full b c L).testBit (key (atom x)) = true ↔
      x ∈ macroCarrier (0,sourceColour c) (level b) ∧
      ∀ p ∈ L, x ∈ macroCarrier (slotRoot p) (level b) := by
  induction L with
  | nil => simpa [full] using root_mem b c x hx
  | cons a L ih =>
    change (_ &&& full b c L).testBit _ = true ↔ _
    rw [Nat.testBit_and,Bool.and_eq_true,slot_mem b a x hx,ih]
    simp only [List.forall_mem_cons]
    tauto

private theorem extra_mem (b : Bool) (c : Context) (L : List Neighbour) (x : R4) (hx : Grid (atom x)) :
    (extra b c L).testBit (key (atom x)) = true ↔
      ∃ p, active c p = true ∧ p ∉ L ∧ x ∈ macroCarrier (slotRoot p) (level b) := by
  rw [extra,R148RegisteredFrontierMasks.joinMasks_spec]
  constructor
  · rintro ⟨a,ha,hh⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs,hn⟩ := List.mem_filter.mp hp
    exact ⟨p,(selected_iff c p).mp hs,of_decide_eq_true hn,(slot_mem _ _ _ hx).mp hh⟩
  · rintro ⟨p,ha,hn,he⟩
    exact ⟨_,List.mem_map.mpr ⟨p,List.mem_filter.mpr
      ⟨(selected_iff c p).mpr ha,decide_eq_true hn⟩,rfl⟩,(slot_mem _ _ _ hx).mpr he⟩

private theorem bit_diff (m n k : ℕ) :
    (m ^^^ (m &&& n)).testBit k = true ↔ m.testBit k = true ∧ ¬ n.testBit k = true := by
  rw [Nat.testBit_xor,Nat.testBit_and]
  cases m.testBit k <;> cases n.testBit k <;> decide

theorem opened_mem (b : Bool) (c : Context) (L : List Neighbour)
    (ha : ∀ p ∈ L, active c p = true) (x : R4) (hx : Grid (atom x)) :
    (opened b c L).testBit (key (atom x)) = true ↔
      x ∈ macroCarrier (0,sourceColour c) (level b) ∧ localLabel b c x = tags L := by
  rw [opened,bit_diff,full_mem _ _ _ _ hx,extra_mem _ _ _ _ hx]
  constructor
  · rintro ⟨⟨hc,all⟩,none⟩
    refine ⟨hc,Subset.antisymm ?_ ?_⟩
    · intro p hp
      by_contra hn
      exact none ⟨p,hp.1,fun h => hn ((mem_tags L p).mpr h),hp.2⟩
    · intro p hp
      have hm := (mem_tags L p).mp hp
      exact ⟨ha p hm,all p hm⟩
  · rintro ⟨hc,he⟩
    refine ⟨⟨hc,?_⟩,?_⟩
    · intro p hp
      have hh : p ∈ localLabel b c x := he.symm ▸ (mem_tags L p).mpr hp
      exact hh.2
    · rintro ⟨p,act,no,mem⟩
      exact no ((mem_tags L p).mp (he ▸ (show p ∈ localLabel b c x from ⟨act,mem⟩)))

private theorem checks (c : Context) :
    (((entries c).all (sampleCheck c) = true ∧ coverage false c = true) ∧ coverage true c = true) ∧
     (entries c).all (fun r => (entries c).all (rankCheck r)) = true := by
  simpa only [checked,Bool.and_eq_true] using rows_checked c

private theorem sample_checks (c : Context) (r : Entry) (hr : r ∈ entries c) :
    (((r.slots.all (R148MarkedNeighbourParents.active c) = true) ∧
       (Grid r.oldPoint ∧ (opened false c r.slots).testBit (key r.oldPoint) = true)) ∧
       (Grid r.newPoint ∧ (opened true c r.slots).testBit (key r.newPoint) = true)) := by
  have h := List.all_eq_true.mp (checks c).1.1.1 r hr
  simpa only [sampleCheck,Bool.and_eq_true,decide_eq_true_eq] using h

theorem choose_row (b : Bool) (c : Context) (x : R4)
    (hx : x ∈ macroCarrier (0,sourceColour c) (level b)) :
    ∃ r ∈ entries c, localLabel b c x = tags r.slots := by
  have grid := central_grid b _ x (level_eq b ▸ hx)
  have hc : coverage b c = true := by cases b; exact (checks c).1.1.2; exact (checks c).1.2
  have bits : R148RegisteredFrontierMasks.joinMasks ((entries c).map fun r => opened b c r.slots) =
      rootBits b c := of_decide_eq_true hc
  have present := (root_mem b c x grid).mpr hx
  rw [← bits] at present
  obtain ⟨m,hm,hh⟩ := (R148RegisteredFrontierMasks.joinMasks_spec _ _).mp present
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨r,hr,((opened_mem _ _ _ (List.all_eq_true.mp (sample_checks c r hr).1.1) _ grid).mp hh).2⟩

theorem sample_at (b : Bool) (c : Context) (r : Entry) (hr : r ∈ entries c) :
    centre (sample b r) ∈ macroCarrier (0,sourceColour c) (level b) ∧
      localLabel b c (centre (sample b r)) = tags r.slots := by
  obtain ⟨⟨ha,h0⟩,h1⟩ := sample_checks c r hr
  have h : Grid (sample b r) ∧ (opened b c r.slots).testBit (key (sample b r)) = true := by
    cases b; exact h0; exact h1
  obtain ⟨grid,bit⟩ := h
  rw [← atom_centre (sample b r)] at grid bit
  exact (opened_mem _ _ _ (List.all_eq_true.mp ha) _ grid).mp bit

theorem no_equal_rank_nesting (c : Context) (r t : Entry) (hr : r ∈ entries c) (ht : t ∈ entries c)
    (eqn : 4-r.slots.toFinset.card = 4-t.slots.toFinset.card)
    (sub : tags r.slots ⊆ tags t.slots) : tags t.slots = tags r.slots := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp (checks c).2 r hr) t ht
  exact congrArg ((↑) : Finset Neighbour → Set Neighbour) (of_decide_eq_true h eqn sub)

theorem placement_injective (z : Z4) : Function.Injective (wPlacement z) := by
  have inj : Function.Injective Kernel.carryVector := by decide
  rintro ⟨k,j⟩ ⟨l,i⟩ h
  have eqn := congrArg Prod.fst h
  have et := congrArg Prod.snd h
  exact Prod.ext (inj (add_left_cancel eqn)) et

def absolute (z : Z4) (r : Entry) := wPlacement z '' tags r.slots

theorem absolute_rank (z : Z4) (r : Entry) :
    rank (absolute z r) = 4-r.slots.toFinset.card := by
  simp only [rank,absolute,Set.ncard_image_of_injective _ (placement_injective z),tags,Set.ncard_coe_finset]

theorem named_entry (b : Bool) (c : Context) (z : Z4) (hz : InInterval c (height z))
    (y : stablePlane) (hy : y ∈ body (level b) (z,sourceColour c)) :
    ∃ r ∈ entries c, name (level b) y = absolute z r := by
  have h : translateRoot z ((0 : Z4),sourceColour c) = (z,sourceColour c) := by simp [translateRoot]
  have hc := ((rebased_body (level b) z (0,sourceColour c) y).mp (h.symm ▸ hy)).2
  obtain ⟨r,hr,he⟩ := choose_row b c _ hc
  exact ⟨r,hr,(global_label b c z hz y hy).trans (congrArg (wPlacement z '' ·) he)⟩

theorem realized_entry (b : Bool) (c : Context) (z : Z4) (hz : InInterval c (height z))
    (r : Entry) (hr : r ∈ entries c) : ∃ y, name (level b) y = absolute z r := by
  let a := centre (sample b r)
  let t := latticeVec (linearIter z (level b))
  have ha := (sample_at b c r hr).1
  have eqt : a+t-t = a := by abel
  have zero : translateRoot z ((0 : Z4),sourceColour c) = (z,sourceColour c) := by simp [translateRoot]
  have raw : a+t ∈ macroCarrier (z,sourceColour c) (level b) := by
    rw [← zero,macroCarrier_translate_mem]
    exact eqt.symm ▸ ha
  have hv : ValidFacet z (sourceColour c) := interval_in_source c _ hz
  let w : surface := ⟨a+t,macroCarrier_subset_surface hv _ raw⟩
  let y := projectionHomeomorph w
  have rel : relativeLift (level b) z y = a := by
    change (projectionHomeomorph.symm (projectionHomeomorph w)).val-t = a
    rw [projectionHomeomorph.symm_apply_apply]
    exact eqt
  have hy : y ∈ body (level b) (z,sourceColour c) :=
    (mem_body_iff _ _ _).mpr ⟨hv,a+t,raw,rfl⟩
  refine ⟨y,?_⟩
  rw [global_label b c z hz y hy,rel,(sample_at b c r hr).2]
  rfl

theorem occurs (b : Bool) (y : stablePlane) : ∃ x, name 3 x = name (level b) y := by
  have h : y ∈ ⋃ s, body (level b) s := by rw [iUnion_body]; trivial
  obtain ⟨⟨z,i⟩,hs⟩ := mem_iUnion.mp h
  obtain ⟨c,hc,hz⟩ := intervals_cover i (height z) ((mem_body_iff _ _ _).mp hs).1
  obtain ⟨r,hr,he⟩ := named_entry b c z hz y (hc.symm ▸ hs)
  obtain ⟨x,hx⟩ := realized_entry false c z hz r hr
  exact ⟨x,hx.trans he.symm⟩

theorem sameRank (b : Bool) (d : ℕ) (i : Row d) (y : stablePlane)
    (hy : rank (name (level b) y) = d) (sub : i.val ⊆ name (level b) y) :
    name (level b) y = i.val := by
  obtain ⟨x,hx⟩ := i.property.1
  have h : x ∈ ⋃ s, body 3 s := by rw [iUnion_body]; trivial
  obtain ⟨⟨z,j⟩,hs⟩ := mem_iUnion.mp h
  have hs' : (z,j) ∈ i.val := hx ▸ (show (z,j) ∈ name 3 x from hs)
  have ht : y ∈ body (level b) (z,j) := sub hs'
  obtain ⟨c,hc,hz⟩ := intervals_cover j (height z) ((mem_body_iff _ _ _).mp hs).1
  obtain ⟨r,hr,er⟩ := named_entry false c z hz x (hc.symm ▸ hs)
  obtain ⟨t,ht',et⟩ := named_entry b c z hz y (hc.symm ▸ ht)
  have ei : i.val = absolute z r := hx.symm.trans er
  rw [ei,et] at sub
  have eqn : 4-r.slots.toFinset.card = 4-t.slots.toFinset.card := by
    rw [← absolute_rank z r,← absolute_rank z t,← ei,← et,hy,i.property.2]
  have ee := no_equal_rank_nesting c r t hr ht' eqn
    ((Set.image_subset_image_iff (placement_injective z)).mp sub)
  rw [et,ei]
  exact congrArg (wPlacement z '' ·) ee

end RauzyN4.R148ActualLabelBinding
