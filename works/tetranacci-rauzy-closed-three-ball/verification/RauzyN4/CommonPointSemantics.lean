import RauzyN4.CommonPointData

/-! Both positive and negative finite certificates are interpreted as
statements about complete ORIGINAL multiple-colour intersections. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
open Data
set_option maxHeartbeats 4000000

def contact (s : Data.StateId) : Set R4 := realize (config s)
def stepMap (e : RowId) : R4 → R4 := branchAffine (integerM (rowShift e))

theorem contact_compact (s : Data.StateId) : IsCompact (contact s) :=
  realize_compact _ (config_nonempty s)

theorem contact_plane (s : Data.StateId) : contact s ⊆ stablePlane := fun _ h => h.1

/-- The finite graph carries exact set equality, with no pairwise nonempty
shortcut and no premise that the target states already have the claimed type. -/
theorem contact_graph (s : Data.StateId) :
    contact s=⋃ e ∈ outgoing s,stepMap e '' contact (rowTarget e) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨T,hT,hy⟩ := children_forward (config s) hx
    have hv := actual_child_viable (config_carries s) hT hy
    obtain ⟨e,he,heT⟩ := Data.complete s T hT hv
    have hm : x ∈ H '' realize (rowRaw e) := by
      refine ⟨G x,?_,?_⟩
      · rwa [heT]
      · rw [H_G,P_eq_self hx.1]
    rw [normalize_child (rowShift e) (row_normalization e)] at hm
    exact mem_iUnion₂.mpr ⟨e,he,hm⟩
  · intro x hx
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    change x ∈ branchAffine (integerM (rowShift e)) '' realize (config (rowTarget e)) at hx
    rw [← normalize_child (rowShift e) (row_normalization e)] at hx
    obtain ⟨y,hy,rfl⟩ := hx
    exact children_reverse _ (outgoing_child s e he) hy

/-- A decreasing rank rejects the complete infinite-tail original set. -/
theorem contact_empty_of_rank (s : Data.StateId) (hs : 0 < Data.rank s) : contact s=∅ := by
  have aux : ∀ n : ℕ,∀ t : Data.StateId,Data.rank t=n → 0<n → contact t=∅ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro t ht hn
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rw [contact_graph] at hx
      obtain ⟨e,he,y,hy,hxy⟩ := mem_iUnion₂.mp hx
      obtain ⟨hp,hl⟩ := Data.rank_decreases t (by omega) e he
      have hzero := ih (Data.rank (rowTarget e)) (by omega) (rowTarget e) rfl hp
      rw [hzero] at hy
      exact hy.elim
  exact aux (Data.rank s) s rfl hs

def bankPoint (b : BankId) : R4 := Kernel.rationalPoint (bankNum b)

theorem bankPoint_mem (b : BankId) : bankPoint b ∈ tile (bankColour b) := by
  apply finite_coloured_coding_witness bankPoint bankNext bankColour bankEdge bank_source bank_target
  · exact fun b => Kernel.rationalPoint_plane _
  · intro b
    exact Kernel.rationalPoint_step (bank_recurrence b)

theorem rationalPoint_difference (p q : Z4) :
    Kernel.rationalPoint (p-(3:ℤ) • q)=Kernel.rationalPoint p-proj q := by
  unfold Kernel.rationalPoint
  rw [proj_sub,Kernel.proj_zsmul,smul_sub,smul_smul]
  norm_num [Kernel.witnessDenominator]

def contactPoint (s : Data.StateId) : R4 := Kernel.rationalPoint (pointNum s)

private theorem forall₂_mem_left {α β : Type*} {R : α → β → Prop}
    {A : List α} {B : List β} (h : List.Forall₂ R A B) {a : α} (ha : a ∈ A) :
    ∃ b ∈ B,R a b := by
  induction h with
  | nil => simp at ha
  | @cons a' b A B hr hrel ih =>
    rcases List.mem_cons.mp ha with rfl|ha
    · exact ⟨b,by simp,hr⟩
    · obtain ⟨b',hb',hr'⟩ := ih ha
      exact ⟨b',List.mem_cons_of_mem b hb',hr'⟩

/-- A numerical rational point is accepted only after every original colour
has its own verified seven-edge infinite coding recurrence. -/
theorem contactPoint_mem (s : Data.StateId) (hs : Data.rank s=0) : contactPoint s ∈ contact s := by
  refine ⟨Kernel.rationalPoint_plane _,?_⟩
  intro p hp
  obtain ⟨b,_,hc,hnum⟩ := forall₂_mem_left (point_slots s hs) hp
  have h := bankPoint_mem b
  change Kernel.rationalPoint (bankNum b) ∈ tile (bankColour b) at h
  rw [hc,hnum,rationalPoint_difference] at h
  exact h

theorem original_common_point_nonempty_iff (s : Data.StateId) :
    (contact s).Nonempty ↔ Data.rank s=0 := by
  constructor
  · intro h
    by_contra hn
    rw [contact_empty_of_rank s (Nat.pos_of_ne_zero hn)] at h
    exact not_nonempty_empty h
  · exact fun hs => ⟨contactPoint s,contactPoint_mem s hs⟩

end RauzyN4.Coloured.Common
