import RauzyN4.ColouredRefinement

/-! Infinite seven-edge paths are bound to the original COLOURED return
pieces, not merely to the union tile. The first colour forces exactly that
many initial ones followed by zero. No finite cutoff is a semantic input. -/
noncomputable section
open Set
namespace RauzyN4.Coloured
set_option maxHeartbeats 3000000

/-- A zero source emits zero; a positive source decreases by one. -/
theorem edge_colour_balance : ∀ e : Fin 7,
    (edgeSource e).val=if edgeDigit e then (edgeTarget e).val+1 else 0 := by decide

theorem returnDigits_decomposition (m : ℕ) (d : Digits)
    (hones : ∀ n < m,d n=true) (hzero : d m=false) :
    d=returnDigits m (drop (m+1) d) := by
  induction m generalizing d with
  | zero =>
    funext n
    cases n with
    | zero => exact hzero
    | succ n => simp [returnDigits,drop,cons,Nat.add_comm]
  | succ m ih =>
    let tail := drop 1 d
    have hon : ∀ n < m,tail n=true := by
      intro n hn
      exact hones (1+n) (by omega)
    have hze : tail m=false := by simpa [tail,drop,Nat.add_comm] using hzero
    have he := ih tail hon hze
    have hd : d=cons true tail := by
      funext n
      cases n with
      | zero => exact hones 0 (by omega)
      | succ n => simp [tail,drop,cons,Nat.add_comm]
    have hdrop : drop (m+1) tail=drop (m+1+1) d := by
      funext n
      simp [tail,drop,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    conv_lhs => rw [hd]
    rw [he,hdrop]
    rfl

/-- The colour at every position up to the first return is forced. -/
theorem path_first_return (c : ℕ → Colour) (e : ℕ → Fin 7)
    (hs : ∀ n,edgeSource (e n)=c n) (ht : ∀ n,edgeTarget (e n)=c (n+1)) :
    (∀ n<(c 0).val,edgeDigit (e n)=true) ∧ edgeDigit (e (c 0).val)=false := by
  have hbal (n : ℕ) : (c n).val=if edgeDigit (e n) then (c (n+1)).val+1 else 0 := by
    simpa only [hs,ht] using edge_colour_balance (e n)
  have hcol (n : ℕ) (hn : n≤(c 0).val) : (c n).val=(c 0).val-n := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hc := ih (by omega)
      have hb := hbal n
      cases hd : edgeDigit (e n) <;> simp only [hd,Bool.false_eq_true,ite_false,ite_true] at hb
      · omega
      · omega
  constructor
  · intro n hn
    have hc := hcol n hn.le
    have hb := hbal n
    cases hd : edgeDigit (e n) <;> simp only [hd,Bool.false_eq_true,ite_false,ite_true] at hb
    · omega
    · rfl
  · have hc := hcol (c 0).val le_rfl
    have hb := hbal (c 0).val
    cases hd : edgeDigit (e (c 0).val) <;> simp only [hd,Bool.false_eq_true,ite_false,ite_true] at hb
    · rfl
    · omega

/-- Complete infinite path, evaluated by the unchanged original series. -/
theorem infinite_path_code_mem (c : ℕ → Colour) (e : ℕ → Fin 7)
    (hs : ∀ n,edgeSource (e n)=c n) (ht : ∀ n,edgeTarget (e n)=c (n+1)) :
    originalCode (fun n => edgeDigit (e n)) ∈ tile (c 0) := by
  let d : Digits := fun n => edgeDigit (e n)
  have hd : Admissible d := infinite_edge_path_admissible c e hs ht
  obtain ⟨hones,hzero⟩ := path_first_return c e hs ht
  have he := returnDigits_decomposition (c 0).val d hones hzero
  apply (tile_codes (c 0) _).mpr
  exact ⟨drop ((c 0).val+1) d,admissible_drop hd _,congrArg originalCode he.symm⟩

/-- The same colour theorem holds at every shifted tail, uniformly. -/
theorem infinite_path_tail_mem (c : ℕ → Colour) (e : ℕ → Fin 7)
    (hs : ∀ n,edgeSource (e n)=c n) (ht : ∀ n,edgeTarget (e n)=c (n+1)) (k : ℕ) :
    originalCode (drop k (fun n => edgeDigit (e n))) ∈ tile (c k) := by
  change originalCode (fun n => edgeDigit (e (k+n))) ∈ tile (c k)
  simpa only [Nat.add_zero] using infinite_path_code_mem
    (fun n => c (k+n)) (fun n => e (k+n)) (fun n => hs (k+n))
    (fun n => by simpa only [Nat.add_assoc] using ht (k+n))

/-- A finite exact recurrence now certifies coloured membership, including
all legal tails. This can discharge periodic exits in V4/V5 without assuming
that an abstract state's label already denotes the correct original set. -/
theorem finite_coloured_coding_witness {S : Type*} [Finite S]
    (p : S → R4) (next : S → S) (colour : S → Colour) (edge : S → Fin 7)
    (hs : ∀ s,edgeSource (edge s)=colour s)
    (ht : ∀ s,edgeTarget (edge s)=colour (next s))
    (hp : ∀ s,p s ∈ stablePlane)
    (he : ∀ s,p s=digitMap (edgeDigit (edge s)) (p (next s))) :
    ∀ s,p s ∈ tile (colour s) := by
  let d : S → Digits := fun s n => edgeDigit (edge ((next^[n]) s))
  have hd (s : S) : d s=cons (edgeDigit (edge s)) (d (next s)) := by
    funext n
    cases n with
    | zero => rfl
    | succ n => simp only [d,cons_succ,Function.iterate_succ_apply]
  let err : S → R4 := fun s => p s-originalCode (d s)
  have hstep (s : S) : err s=H (err (next s)) := by
    have hc : originalCode (d s)=digitMap (edgeDigit (edge s)) (originalCode (d (next s))) := by
      rw [hd,code_cons]
      rfl
    dsimp only [err]
    rw [he s,hc]
    simp only [digitMap,← iterate_sub 1]
    simp [H,M_sub,P_sub]
  have hzero : ∀ x ∈ range err,x=0 := by
    apply compact_H_postfixed_zero (Set.finite_range err).isCompact
    · rintro x ⟨s,rfl⟩
      exact stable_difference (hp s) (originalCode_mem_plane _)
    · rintro x ⟨s,rfl⟩
      exact ⟨err (next s),⟨next s,rfl⟩,hstep s⟩
  intro s
  have hval : p s=originalCode (d s) := sub_eq_zero.mp (hzero _ ⟨s,rfl⟩)
  rw [hval]
  exact infinite_path_code_mem (fun n => colour ((next^[n]) s))
    (fun n => edge ((next^[n]) s)) (fun n => hs _)
    (fun n => by simpa only [Function.iterate_succ_apply'] using ht ((next^[n]) s))

end RauzyN4.Coloured
