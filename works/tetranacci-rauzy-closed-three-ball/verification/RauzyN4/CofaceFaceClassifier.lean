import RauzyN4.CofaceMaskGeometry
import RauzyN4.CofaceCarrierTable

/-! Sound complete face classifiers. Rejected masks have explicit original
empty-intersection certificates; a missing table entry is NEVER a rejection.
A finite boolean test covers every subset mask, including all negative cases. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces
open Data
set_option maxHeartbeats 4000000

structure KnownRow where
  id : Fin 1220
  value : Row
  binding : Table.row id=value

inductive EmptyReason where
  | pair (p q : Placement)
  | common (s : StateId) (b : Z4)

def EmptyReason.check (R : EmptyReason) (L : Cells) : Bool := match R with
  | .pair p q => decide (p ∈ fullFamily L ∧ q ∈ fullFamily L ∧ q.2-p.2 ∈ binaryCarries ∧
      0<Kernel.rank (pairId p q))
  | .common s b => decide (SamePlacements (fullFamily L) (translated b (config s)) ∧ 0<Data.rank s)

theorem EmptyReason.sound (R : EmptyReason) (L : Cells) (h : R.check L=true) : joint L=∅ := by
  cases R with
  | pair p q =>
    have hh : p ∈ fullFamily L ∧ q ∈ fullFamily L ∧ q.2-p.2 ∈ binaryCarries ∧
        0<Kernel.rank (pairId p q) := of_decide_eq_true h
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hx' : x ∈ realize (fullFamily L) := by rwa [← joint_eq_family]
    have hz := actual_pair_rank hx' hh.1 hh.2.1 hh.2.2.1
    rw [hz] at hh
    omega
  | common s b =>
    have hh : SamePlacements (fullFamily L) (translated b (config s)) ∧ 0<Data.rank s := of_decide_eq_true h
    rw [joint_normalization hh.1,contact_empty_of_rank s hh.2,image_empty]

abbrev Good := ℕ × KnownRow × Z4
abbrev Bad := ℕ × EmptyReason

def goodCheck (L : Cells) (g : Good) : Prop :=
  sameCells (select L g.1) (shiftCells g.2.2 g.2.1.value.members)
instance (L : Cells) (g : Good) : Decidable (goodCheck L g) := by unfold goodCheck; infer_instance

def packed : List ℕ → ℕ
  | [] => 0
  | k::L => (2^k) ||| packed L

theorem packed_mem (L : List ℕ) (m : ℕ) : (packed L).testBit m=true ↔ m ∈ L := by
  induction L with
  | nil => simp [packed]
  | cons k L ih =>
    simp only [packed,Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,decide_eq_true_eq,ih,List.mem_cons]
    constructor
    · rintro (h|h)
      · exact Or.inl h.symm
      · exact Or.inr h
    · rintro (h|h)
      · exact Or.inl h.symm
      · exact Or.inr h

def covered (gs : ℕ) (bs : List ℕ) (m : ℕ) : Bool :=
  (m==0 || gs.testBit m) || bs.any (fun b => (b &&& m)==b)

structure Classifier (L : Cells) where
  good : List Good
  bad : List Bad
  good_correct : ∀ g ∈ good,goodCheck L g
  bad_correct : ∀ b ∈ bad,b.2.check (select L b.1)=true
  goodBits : ℕ
  badMasks : List ℕ
  goodBits_ok : goodBits=packed (good.map (fun g => g.1))
  badMasks_ok : badMasks=bad.map (fun b => b.1)
  complete : ((List.range (2^L.length)).all (covered goodBits badMasks))=true

namespace Classifier
variable {L : Cells} (C : Classifier L)

theorem positive_joint (g : Good) (hg : g ∈ C.good) :
    joint (select L g.1)=vectorTranslate (proj g.2.2) '' contact g.2.1.value.common := by
  rw [joint_same (C.good_correct g hg),joint_shift,g.2.1.value.full_joint]

theorem positive_nonempty (g : Good) (hg : g ∈ C.good) : (joint (select L g.1)).Nonempty := by
  rw [positive_joint C g hg,image_nonempty]
  exact (original_common_point_nonempty_iff _).mpr g.2.1.value.live

/-- Entire intersections are classified, not just one selected witness. -/
theorem mask_classified {m : ℕ} (hm : m<2^L.length) (hn : m ≠ 0)
    (hpos : (joint (select L m)).Nonempty) :
    ∃ g ∈ C.good,g.1=m ∧ goodCheck L g := by
  have h := List.all_eq_true.mp C.complete m (List.mem_range.mpr hm)
  have hor := (Bool.or_eq_true _ _).mp h
  rcases hor with h|h
  · rcases (Bool.or_eq_true _ _).mp h with hz|hgood
    · have hm0 : m=0 := by simpa using hz
      exact (hn hm0).elim
    · rw [C.goodBits_ok,packed_mem] at hgood
      obtain ⟨g,hg,he⟩ := List.mem_map.mp hgood
      exact ⟨g,hg,by simpa using he,C.good_correct g hg⟩
  · obtain ⟨k,hk,hsub⟩ := List.any_eq_true.mp h
    rw [C.badMasks_ok] at hk
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hk
    have hs : b.1 &&& m=b.1 := by simpa using hsub
    obtain ⟨x,hx⟩ := hpos
    have hbmem := joint_antitone (select_bit_subset L hs) hx
    rw [EmptyReason.sound b.2 _ (C.bad_correct b hb)] at hbmem
    exact (notMem_empty x hbmem).elim

/-- Every nonempty positive subfamily, whether or not ordered like L, has an
exact translation to a certified table row. No distinctness assumption is needed. -/
theorem subfamily_classified (C : Classifier L) (A : Cells) (hA : A ≠ []) (hsub : ∀ c ∈ A,c ∈ L)
    (hpos : (joint A).Nonempty) :
    ∃ i : Fin 1220,∃ b : Z4,sameCells A (shiftCells b (Table.row i).members) := by
  let m := encode L A
  have he := select_encode_same L A hsub
  have hm : m ≠ 0 := by
    intro hm
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil A hA
    have hz := congrArg (fun S : Finset Cell => c ∈ S) he
    simp only [List.mem_toFinset] at hz
    have hcs : c ∈ select L m := Iff.mp (Iff.of_eq hz) hc
    rw [hm,select_zero] at hcs
    exact List.not_mem_nil hcs
  have hp : (joint (select L m)).Nonempty := by rwa [← joint_same he]
  obtain ⟨g,hg,hgm,hgcheck⟩ := C.mask_classified (encode_bound L A) hm hp
  refine ⟨g.2.1.id,g.2.2,?_⟩
  rw [g.2.1.binding]
  have hh : sameCells (select L m) (shiftCells g.2.2 g.2.1.value.members) := by
    simpa only [goodCheck,hgm] using hgcheck
  exact he.trans hh

end Classifier
end RauzyN4.Coloured.Common.Cofaces.Faces
