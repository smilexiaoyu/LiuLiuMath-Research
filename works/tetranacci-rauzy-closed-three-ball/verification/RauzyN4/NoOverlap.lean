import RauzyN4.CarryConsequences
import RauzyN4.FiniteWords

/-! Different original lattice translates have disjoint RELATIVE interiors.
The proof uses dense finite addresses and the proved full-tail exclusion. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

theorem finite_address_exclusive {q : Z4} {d e : Digits} {n : ℕ}
    (hq : IsA3 q) (hd : Admissible d) (he : Admissible e) (hz : TailZero n d)
    (hh : originalCode e-originalCode d=latticeVec q) : q=0 := by
  by_contra hn
  have hc : Contact q := ⟨originalCode e,⟨e,he,rfl⟩,originalCode d,⟨d,hd,rfl⟩,hh⟩
  have hq' := neighbor_mem_eighteen ⟨hq,hn,hc⟩
  have hp : originalCode e-originalCode d=P (latticeVec q) := by
    rw [P_eq_self (latticeVec_mem hq)]
    exact hh
  exact no_seven_zeros hq' hp n (fun k _ => hz (n+k) (by omega))

def truncate (n : ℕ) (d : Digits) : Digits := fun k => if k<n then d k else false

theorem truncate_tail (n : ℕ) (d : Digits) : TailZero n (truncate n d) := by
  intro k hk
  simp [truncate,show ¬k<n by omega]

theorem truncate_admissible {d : Digits} (hd : Admissible d) (n : ℕ) : Admissible (truncate n d) := by
  intro k h0 h1 h2
  by_cases h3 : k+3<n
  · have hk0 : k<n := by omega
    have hk1 : k+1<n := by omega
    have hk2 : k+2<n := by omega
    simp only [truncate,hk0,hk1,hk2,h3,ite_true] at h0 h1 h2 ⊢
    exact hd k h0 h1 h2
  · simp [truncate,h3]

theorem truncate_code (n : ℕ) (d : Digits) : originalCode (truncate n d)=originalPartial d n := by
  rw [code_eq_partial_of_tailZero (truncate_tail n d)]
  apply Finset.sum_congr rfl
  intro k hk
  simp [originalTerm,truncate,Finset.mem_range.mp hk]

theorem truncated_codes_tendsto (d : Digits) :
    Tendsto (fun n => originalCode (truncate n d)) atTop (𝓝 (originalCode d)) := by
  simp only [truncate_code]
  exact partial_tendsto d

theorem finite_code_not_translated {q : Z4} {d : Digits} {n : ℕ}
    (hq : IsA3 q) (hn : q ≠ 0) (hd : Admissible d) (hz : TailZero n d) :
    originalCode d ∉ translatedTile q := by
  rintro ⟨e,he,hh⟩
  have heq : originalCode e-originalCode d=latticeVec (-q) := by
    rw [hh]
    ext i
    simp [latticeVec]
  have hzero := finite_address_exclusive (IsA3_neg hq) hd he hz heq
  exact hn (neg_eq_zero.mp hzero)

def planeTranslate (q : Z4) : Set stablePlane := {x | (x : R4) ∈ translatedTile q}

def planeCode (d : Digits) : stablePlane := ⟨originalCode d,originalCode_mem_plane d⟩

theorem planeTranslate_isClosed (q : Z4) : IsClosed (planeTranslate q) :=
  originalTile_isClosed.preimage (continuous_subtype_val.sub continuous_const)

@[simp] theorem translatedTile_zero : translatedTile 0=originalTile := by
  ext x
  simp [translatedTile]

theorem truncated_planeCodes_tendsto (d : Digits) :
    Tendsto (fun n => planeCode (truncate n d)) atTop (𝓝 (planeCode d)) := by
  apply tendsto_subtype_rng.mpr
  exact truncated_codes_tendsto d

theorem original_translates_avoid_interior {q r : Z4}
    (hq : IsA3 q) (hr : IsA3 r) (hne : q ≠ r) :
    Disjoint (planeTranslate q) (interior (planeTranslate r)) := by
  rw [Set.disjoint_left]
  intro x hx hxi
  obtain ⟨d,hd,he⟩ := hx
  let seq : ℕ → stablePlane := fun n => ⟨originalCode (truncate n d)+latticeVec q,by
    change total (originalCode (truncate n d)+latticeVec q)=0
    rw [total_add,originalCode_mem_plane _,latticeVec_mem hq,add_zero]⟩
  have ht : Tendsto seq atTop (𝓝 x) := by
    apply tendsto_subtype_rng.mpr
    have hh := (truncated_codes_tendsto d).add_const (latticeVec q)
    have hp : originalCode d+latticeVec q=(x : R4) := by rw [he]; abel
    simpa only [hp] using hh
  obtain ⟨n,hn⟩ := (ht.eventually (isOpen_interior.mem_nhds hxi)).exists
  have hm : originalCode (truncate n d) ∈ translatedTile (r-q) := by
    have hs' : seq n ∈ planeTranslate r := interior_subset hn
    have ht' : (seq n : R4)-latticeVec r ∈ originalTile := hs'
    change originalCode (truncate n d)-latticeVec (r-q) ∈ originalTile
    have hid : originalCode (truncate n d)-latticeVec (r-q)=(seq n : R4)-latticeVec r := by
      rw [latticeVec_sub]
      dsimp [seq]
      abel
    rwa [hid]
  exact finite_code_not_translated (IsA3_sub hr hq) (sub_ne_zero.mpr hne.symm)
    (truncate_admissible hd n) (truncate_tail n d) hm

theorem original_translate_interiors_disjoint {q r : Z4}
    (hq : IsA3 q) (hr : IsA3 r) (hne : q ≠ r) :
    Disjoint (interior (planeTranslate q)) (interior (planeTranslate r)) :=
  (original_translates_avoid_interior hq hr hne).mono_left interior_subset

end RauzyN4
