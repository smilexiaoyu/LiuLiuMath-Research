import RauzyN4.CofaceCarrierCertificates

/-! Exhaustive subset masks and exact common translations for original coface
families. This layer supplies semantics; finite masks are never treated as
geometric common-point witnesses. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.Faces
set_option maxHeartbeats 3000000

def select : Cells → ℕ → Cells
  | [],_ => []
  | c::L,m => if m.testBit 0 then c::select L (m/2) else select L (m/2)

@[simp] theorem select_zero (L : Cells) : select L 0=[] := by
  induction L with
  | nil => rfl
  | cons c L ih => simpa [select] using ih

theorem select_subset (L : Cells) (m : ℕ) : ∀ c ∈ select L m,c ∈ L := by
  induction L generalizing m with
  | nil => simp [select]
  | cons c L ih =>
    intro x hx
    simp only [select] at hx
    split_ifs at hx with h
    · rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem c (ih _ x hx)
    · exact List.mem_cons_of_mem c (ih _ x hx)

theorem select_mono (L : Cells) {m n : ℕ} (h : ∀ i,m.testBit i=true → n.testBit i=true) :
    ∀ c ∈ select L m,c ∈ select L n := by
  induction L generalizing m n with
  | nil => simp [select]
  | cons c L ih =>
    have ht : ∀ i,(m/2).testBit i=true → (n/2).testBit i=true := by
      intro i hi
      rw [Nat.testBit_div_two] at hi ⊢
      exact h _ hi
    intro x hx
    by_cases hm : m.testBit 0=true
    · have hn := h 0 hm
      simp only [select,hm,hn,ite_true] at hx ⊢
      rcases List.mem_cons.mp hx with rfl|hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem c (ih ht x hx)
    · simp only [select,hm,ite_false] at hx
      by_cases hn : n.testBit 0=true
      · simp only [select,hn,ite_true]
        exact List.mem_cons_of_mem c (ih ht x hx)
      · simpa [select,hn] using ih ht x hx

theorem select_bit_subset (L : Cells) {m n : ℕ} (h : m &&& n=m) :
    ∀ c ∈ select L m,c ∈ select L n := by
  apply select_mono
  intro i hi
  have he := congrArg (fun k : ℕ => k.testBit i) h
  rw [Nat.testBit_and,hi] at he
  simpa using he

def encode : Cells → Cells → ℕ
  | [],_ => 0
  | c::L,A => (if c ∈ A then 1 else 0)+2*encode L A

theorem encode_bound (L A : Cells) : encode L A<2^L.length := by
  induction L with
  | nil => simp [encode]
  | cons c L ih =>
    simp only [encode,List.length_cons,pow_succ]
    split_ifs <;> omega

theorem select_encode (L A : Cells) : select L (encode L A)=L.filter (fun c => decide (c ∈ A)) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    by_cases hc : c ∈ A
    · have hdiv : (1+2*encode L A)/2=encode L A := by omega
      simp [encode,select,hc,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod,hdiv,ih]
    · have hdiv : (0+2*encode L A)/2=encode L A := by omega
      simp [encode,select,hc,Nat.testBit_zero,Nat.add_mod,Nat.mul_mod,hdiv,ih]

theorem select_encode_same (L A : Cells) (h : ∀ c ∈ A,c ∈ L) : sameCells A (select L (encode L A)) := by
  rw [select_encode]
  apply Finset.ext
  intro c
  simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
  exact ⟨fun hc => ⟨h c hc,hc⟩,fun hc => hc.2⟩

theorem joint_same {A B : Cells} (h : sameCells A B) : joint A=joint B := by
  have hm (c : Cell) : c ∈ A ↔ c ∈ B := by
    simpa only [List.mem_toFinset] using Iff.of_eq (congrArg (fun S : Finset Cell => c ∈ S) h)
  ext x
  simp only [joint,mem_setOf_eq,hm]

theorem joint_antitone {A B : Cells} (h : ∀ c ∈ A,c ∈ B) : joint B ⊆ joint A :=
  fun _ hx => ⟨hx.1,fun c hc => hx.2 c (h c hc)⟩

def shiftCells (b : Z4) (L : Cells) : Cells := L.map (fun c => (c.1,b+c.2))

theorem shifted_family (b : Z4) (L : Cells) : fullFamily (shiftCells b L)=translated b (fullFamily L) := by
  induction L with
  | nil => rfl
  | cons c L ih =>
    simp only [shiftCells,List.map_cons,fullFamily,List.flatMap_cons] at ih ⊢
    rw [ih]
    simp only [translated,List.map_append,List.map_map,Function.comp_def]
    congr 1
    apply List.map_congr_left
    intro p hp
    simp only [add_assoc]

theorem joint_shift (b : Z4) (L : Cells) :
    joint (shiftCells b L)=vectorTranslate (proj b) '' joint L := by
  rw [joint_eq_family,shifted_family,realize_translated,joint_eq_family]

theorem shifted_joint_nonempty (b : Z4) (L : Cells) :
    (joint (shiftCells b L)).Nonempty ↔ (joint L).Nonempty := by
  rw [joint_shift,Set.image_nonempty]

end RauzyN4.Coloured.Common.Cofaces.Faces
