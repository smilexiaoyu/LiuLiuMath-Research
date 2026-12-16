import RauzyN4.OriginalCofaceExactStrata

/-! Finite checkable exact-stratum decisions. Nonempty joints do not suffice:
point joints require maximality, while arc joints must escape every excluded
member. The checker uses the complete original full-tail joint classifier. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata
open Faces
set_option autoImplicit false
set_option maxHeartbeats 10000000
variable {L : Cells} (C : Classifier L)

theorem joint_subfamily_good (A : Cells) (hne : A ≠ [])
    (hsub : ∀ c ∈ A, c ∈ L) (hp : (joint A).Nonempty) :
    ∃ g ∈ C.good, g.1 = encode L A ∧
      joint A = vectorTranslate (proj g.2.2) '' contact g.2.1.value.common := by
  let m := encode L A
  have he := select_encode_same L A hsub
  have hm : m ≠ 0 := by
    intro hm
    obtain ⟨c,hc⟩ := List.exists_mem_of_ne_nil A hne
    have hc' := (Faces.same_mem he c).mp hc
    rw [show encode L A = 0 from hm,select_zero] at hc'
    exact List.not_mem_nil hc'
  have hp' : (joint (select L m)).Nonempty := by rwa [← joint_same he]
  obtain ⟨g,hg,hgm,_⟩ := C.mask_classified (encode_bound L A) hm hp'
  refine ⟨g,hg,hgm,?_⟩
  rw [joint_same he,← hgm]
  exact C.positive_joint g hg

def finiteExtensions (A : Cells) : Prop :=
  ∀ c ∈ L, c ∉ A → ∀ g ∈ C.good,
    g.1 = encode L (c :: A) → g.2.1.value.common ∈ Data.singletonIds
instance (A : Cells) : Decidable (finiteExtensions C A) := by
  unfold finiteExtensions; infer_instance

def noExtensions (A : Cells) : Prop :=
  ∀ c ∈ L, c ∉ A → ∀ g ∈ C.good, g.1 ≠ encode L (c :: A)
instance (A : Cells) : Decidable (noExtensions C A) := by
  unfold noExtensions; infer_instance

theorem finiteExtensions_sound (A : Cells) (hsub : ∀ c ∈ A, c ∈ L)
    (hf : finiteExtensions C A) :
    ∀ c ∈ L, c ∉ A → (joint (c :: A)).Finite := by
  intro c hc hca
  by_cases hp : (joint (c :: A)).Nonempty
  · have hs : ∀ d ∈ c :: A, d ∈ L := by
      intro d hd; rcases List.mem_cons.mp hd with rfl | hd
      · exact hc
      · exact hsub d hd
    obtain ⟨g,hg,he,hj⟩ := joint_subfamily_good C (c :: A) (by simp) hs hp
    rw [hj,contact_singleton (hf c hc hca g hg he),image_singleton]
    exact finite_singleton _
  · rw [Set.not_nonempty_iff_eq_empty.mp hp]
    exact finite_empty

theorem noExtensions_sound (A : Cells) (hsub : ∀ c ∈ A, c ∈ L)
    (hf : noExtensions C A) :
    ∀ c ∈ L, c ∉ A → joint (c :: A) = ∅ := by
  intro c hc hca
  apply Set.not_nonempty_iff_eq_empty.mp
  intro hp
  have hs : ∀ d ∈ c :: A, d ∈ L := by
    intro d hd; rcases List.mem_cons.mp hd with rfl | hd
    · exact hc
    · exact hsub d hd
  obtain ⟨g,hg,he,_⟩ := joint_subfamily_good C (c :: A) (by simp) hs hp
  exact hf c hc hca g hg he

inductive Verdict where
  | small
  | arc (a : ArcData.ArcId)
  | maximal
  | absorbed (c : Cell) (mask : ℕ)

def Verdict.accepted : Verdict → Bool
  | .arc _ => true
  | .maximal => true
  | _ => false

def checkVerdict (g : Good) : Verdict → Bool
  | .small => decide ((select L g.1).length ≤ 1)
  | .arc a => decide (g.2.1.value.common = ArcData.arcId a ∧ finiteExtensions C (select L g.1))
  | .maximal => decide (noExtensions C (select L g.1))
  | .absorbed c m => decide (g.2.1.value.common ∈ Data.singletonIds ∧
      c ∈ L ∧ c ∉ select L g.1 ∧
      ∃ h ∈ C.good, h.1 = m ∧ sameCells (c :: select L g.1) (select L m))

theorem checkVerdict_sound (g : Good) (hg : g ∈ C.good) (v : Verdict)
    (hv : checkVerdict C g v = true) (hp : 2 ≤ (select L g.1).length) :
    (exactStratum L (select L g.1)).Nonempty ↔ v.accepted = true := by
  cases v with
  | small =>
    have h : (select L g.1).length ≤ 1 := of_decide_eq_true hv
    omega
  | arc a =>
    have h : g.2.1.value.common = ArcData.arcId a ∧
        finiteExtensions C (select L g.1) := of_decide_eq_true hv
    have hi := row_joint_infinite (select L g.1) g.2.1 g.2.2 (C.good_correct g hg) a h.1
    exact iff_of_true
      (exactStratum_nonempty_of_infinite L _ hi
        (finiteExtensions_sound C _ (select_subset L g.1) h.2)) rfl
  | maximal =>
    have h : noExtensions C (select L g.1) := of_decide_eq_true hv
    exact iff_of_true
      (exactStratum_nonempty_of_no_extension L _ (C.positive_nonempty g hg)
        (noExtensions_sound C _ (select_subset L g.1) h)) rfl
  | absorbed c m =>
    have h : g.2.1.value.common ∈ Data.singletonIds ∧ c ∈ L ∧
        c ∉ select L g.1 ∧ ∃ h ∈ C.good, h.1 = m ∧
          sameCells (c :: select L g.1) (select L m) := of_decide_eq_true hv
    obtain ⟨h',hh',hm,hs⟩ := h.2.2.2
    have hpos : (joint (c :: select L g.1)).Nonempty := by
      rw [joint_same hs,← hm]
      exact C.positive_nonempty h' hh'
    have hempty := exactStratum_empty_of_singleton_extension L (select L g.1) _
      (row_joint_singleton _ g.2.1 g.2.2 (C.good_correct g hg) h.1)
      c h.2.1 h.2.2.1 hpos
    rw [hempty]
    simp [Verdict.accepted]

structure ProperPlan where
  verdict : ℕ → Verdict
  checked : (C.good.all (fun g => checkVerdict C g (verdict g.1))) = true

def ProperPlan.accepts (P : ProperPlan C) (m : ℕ) : Bool :=
  C.good.any (fun g => (g.1 == m) && (P.verdict m).accepted)

theorem ProperPlan.sound_complete (P : ProperPlan C) (m : ℕ)
    (hm : m < 2^L.length) (hp : 2 ≤ (select L m).length) :
    (exactStratum L (select L m)).Nonempty ↔ P.accepts C m = true := by
  constructor
  · intro h
    have hm0 : m ≠ 0 := by
      intro he; rw [he,select_zero] at hp; simp at hp
    obtain ⟨g,hg,he,_⟩ := C.mask_classified hm hm0
      (h.mono (exactStratum_subset_joint L (select L m)))
    have hv := List.all_eq_true.mp P.checked g hg
    have hh := (checkVerdict_sound C g hg (P.verdict g.1) hv (by rwa [he])).mp
      (by rwa [he])
    apply List.any_eq_true.mpr
    exact ⟨g,hg,by simp only [he,beq_self_eq_true,Bool.true_and] at hh ⊢; exact hh⟩
  · intro h
    obtain ⟨g,hg,hg'⟩ := List.any_eq_true.mp h
    obtain ⟨he,hv⟩ := (Bool.and_eq_true _ _).mp hg'
    have he : g.1 = m := by simpa using he
    have hc := List.all_eq_true.mp P.checked g hg
    have hh := (checkVerdict_sound C g hg (P.verdict g.1) hc (by rwa [he])).mpr
      (by rwa [he])
    rwa [he] at hh

end RauzyN4.Coloured.Common.Cofaces.ExactStrata
