import RauzyN4.ColouredAddressSemantics

/-! Exact ordered two-colour contacts and their all-tail carry closure.
The integer carry certificate is used only after binding both digits to
actual original coloured preimages. -/
noncomputable section
open Set
namespace RauzyN4.Coloured
set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev PairState := Colour × Z4 × Colour

def pairSet (s : PairState) : Set R4 :=
  {x | x ∈ tile s.1 ∧ x-proj s.2.1 ∈ tile s.2.2}

def pairConfig (s : PairState) : Configuration (Fin 2) := ![(s.1,0),(s.2.2,s.2.1)]

def pairChild (s : PairState) (a b : Fin 7) : PairState :=
  (edgeTarget a,carryNext s.2.1 (edgeDigit b) (edgeDigit a),edgeTarget b)

def PairCompatible (s : PairState) (a b : Fin 7) : Prop :=
  edgeSource a=s.1 ∧ edgeSource b=s.2.2

instance (s : PairState) (a b : Fin 7) : Decidable (PairCompatible s a b) := by
  unfold PairCompatible
  infer_instance

theorem pairConfig_realization (s : PairState) : realization (pairConfig s)=pairSet s := by
  ext x
  simp [realization,pairConfig,pairSet,Fin.forall_fin_succ]

theorem zero_carry_same_digit (a : Bool) : carryNext (0 : Z4) a a=0 := by
  cases a <;> ext i <;> fin_cases i <;> simp [carryNext,mass]

theorem pairConfig_child (s : PairState) (a b : Fin 7) :
    childConfig (pairConfig s) ![a,b] 0=pairConfig (pairChild s a b) := by
  funext i
  fin_cases i <;> simp [childConfig,pairConfig,pairChild,zero_carry_same_digit]

theorem pairConfig_label (s : PairState) (a b : Fin 7) :
    childLabel (pairConfig s) ![a,b] 0=digitVector (edgeDigit a) := by
  simp [childLabel,pairConfig]

theorem digit_branch (a : Bool) : branchAffine (digitVector a)=digitMap a := by
  funext x
  simp only [branchAffine,proj_digitVector,digitMap]

theorem pair_reverse (s : PairState) (a b : Fin 7) (h : PairCompatible s a b) :
    digitMap (edgeDigit a) '' pairSet (pairChild s a b) ⊆ pairSet s := by
  have he : Compatible (pairConfig s) ![a,b] := by
    intro i
    fin_cases i
    · exact h.1
    · exact h.2
  have hh := child_to_parent (pairConfig s) ![a,b] 0 he
  rw [pairConfig_child,pairConfig_label,digit_branch,pairConfig_realization,pairConfig_realization] at hh
  exact hh

theorem pair_forward (s : PairState) {x : R4} (hx : x ∈ pairSet s) :
    ∃ a b : Fin 7,PairCompatible s a b ∧
      ∃ y ∈ pairSet (pairChild s a b),digitMap (edgeDigit a) y=x := by
  have hx' : x ∈ realization (pairConfig s) := by rwa [pairConfig_realization]
  obtain ⟨e,he,hx⟩ := parent_to_child (pairConfig s) 0 hx'
  have ee : e=![e 0,e 1] := by funext i; fin_cases i <;> rfl
  have ha := he 0
  have hb := he 1
  rw [ee,pairConfig_child,pairConfig_label,digit_branch,pairConfig_realization] at hx
  exact ⟨e 0,e 1,⟨ha,hb⟩,hx⟩

theorem pair_carry_identity (s : PairState) (a b : Fin 7) :
    proj s.2.1+(if edgeDigit b then (1:ℝ) else 0) • v=
      (if edgeDigit a then (1:ℝ) else 0) • v+H (proj (pairChild s a b).2.1) := by
  have h := congrArg proj (integer_child_identity s.2.1 0 (edgeDigit b) (edgeDigit a))
  simpa only [proj_add,proj_zero,zero_add,sub_zero,proj_integerM,proj_digitVector,pairChild] using h

/-- Every geometrically possible successor remains in the certified finite
carry set. Arbitrary graph edges without a real witness are not admitted. -/
theorem pair_child_carry_mem (s : PairState) (a b : Fin 7)
    (hs : s.2.1 ∈ binaryCarries) (hne : (pairSet (pairChild s a b)).Nonempty) :
    (pairChild s a b).2.1 ∈ binaryCarries := by
  obtain ⟨y,hy,hz⟩ := hne
  have hyT := tile_subset _ hy
  have hzT := tile_subset _ hz
  let da := cons (edgeDigit a) (chosenCode y)
  let db := cons (edgeDigit b) (chosenCode (y-proj (pairChild s a b).2.1))
  have he : originalCode da-originalCode db=proj s.2.1 := by
    dsimp only [da,db]
    rw [code_cons,code_cons,chosenCode_value hyT,chosenCode_value hzT]
    have hsub : H (y-proj (pairChild s a b).2.1)=H y-H (proj (pairChild s a b).2.1) := by
      simp [H,M_sub,P_sub]
    rw [hsub]
    calc
      _=((if edgeDigit a then (1:ℝ) else 0) • v+H (proj (pairChild s a b).2.1))-
        (if edgeDigit b then (1:ℝ) else 0) • v := by abel
      _=proj s.2.1 := by rw [← pair_carry_identity]; abel
  have hh := actual_binary_carry_mem hs he 1
  simpa only [intCarry,da,db,cons_zero,pairChild] using hh

theorem pairSet_compact (s : PairState) : IsCompact (pairSet s) :=
  (tile_compact s.1).of_isClosed_subset
    ((tile_compact s.1).isClosed.inter
      ((tile_compact s.2.2).isClosed.preimage (continuous_id.sub continuous_const)))
    (fun _ hx => hx.1)

theorem pairSet_plane (s : PairState) : pairSet s ⊆ stablePlane :=
  fun _ hx => originalTile_subset_plane (tile_subset _ hx.1)

end RauzyN4.Coloured
