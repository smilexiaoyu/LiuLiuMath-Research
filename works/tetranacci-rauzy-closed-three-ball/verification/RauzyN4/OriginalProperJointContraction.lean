import RauzyN4.OriginalNerveCertificates
import RauzyN4.ColouredArcHomeomorphs
import Mathlib.Analysis.Convex.Contractible

/-! Every proper positive original child intersection in the atlas is an
actual point or a complete original arc. No contractibility of a single
parent carrier is assumed. The finite checker and full intersection equality
are separate, so a mere selected common point cannot certify this result. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ProperJoints
open Faces
set_option maxHeartbeats 4000000

inductive Kind where
  | single
  | point
  | arc (a : ArcData.ArcId)

def checkKind (L : Cells) (g : Good) : Kind → Bool
  | .single => decide ((select L g.1).length ≤ 1)
  | .point => decide (g.2.1.value.common ∈ Common.Data.singletonIds)
  | .arc a => decide (g.2.1.value.common=ArcData.arcId a)

theorem kind_sound (L : Cells) (g : Good) (k : Kind) (hk : checkKind L g k=true)
    (hproper : 2 ≤ (select L g.1).length) : ContractibleSpace (contact g.2.1.value.common) := by
  cases k with
  | single => have hh : (select L g.1).length ≤ 1 := of_decide_eq_true hk;omega
  | point =>
    have hh : g.2.1.value.common ∈ Common.Data.singletonIds := of_decide_eq_true hk
    rw [contact_singleton hh]
    infer_instance
  | arc a =>
    have he : g.2.1.value.common=ArcData.arcId a := of_decide_eq_true hk
    rw [he]
    letI : ContractibleSpace ReversingZipper.Interval :=
      (convex_Icc (0:ℝ) 1).contractibleSpace ⟨0,by simp⟩
    exact (ArcGeometry.originalArcHomeomorph a).symm.toHomotopyEquiv.contractibleSpace

def check : Cells → List Good → List Kind → Bool
  | _,[],[] => true
  | L,g::gs,k::ks => checkKind L g k && check L gs ks
  | _,_,_ => false

theorem check_sound (L : Cells) (gs : List Good) (ks : List Kind) (h : check L gs ks=true) :
    ∀ g∈gs,2 ≤ (select L g.1).length → ContractibleSpace (contact g.2.1.value.common) := by
  induction gs generalizing ks with
  | nil => simp
  | cons g gs ih =>
    cases ks with
    | nil => simp [check] at h
    | cons k ks =>
      obtain ⟨hk,ht⟩ := (Bool.and_eq_true _ _).mp h
      intro a ha hp
      rcases List.mem_cons.mp ha with rfl|ha
      · exact kind_sound L a k hk hp
      · exact ih ks ht a ha hp

structure Data (L : Cells) where
  classifier : Classifier L
  kinds : List Kind
  checked : check L classifier.good kinds=true

variable {L : Cells} (D : Data L)

include D
/-- A complete proper joint, with original geometry unchanged, is contractible. -/
theorem original_joint_contractible (m : ℕ) (hm0 : 0 < m) (hm : m < 2^L.length)
    (hp : 2 ≤ (select L m).length) (hne : (joint (select L m)).Nonempty) :
    ContractibleSpace (joint (select L m)) := by
  obtain ⟨g,hg,he,_⟩ := D.classifier.mask_classified hm (Nat.ne_of_gt hm0) hne
  have hlen : 2 ≤ (select L g.1).length := by rwa [he]
  have hc := check_sound L D.classifier.good D.kinds D.checked g hg hlen
  rw [← he,D.classifier.positive_joint g hg]
  letI := hc
  let e := (Homeomorph.addLeft (proj g.2.2)).isEmbedding.homeomorphImage (contact g.2.1.value.common)
  exact e.symm.toHomotopyEquiv.contractibleSpace

end RauzyN4.Coloured.Common.Cofaces.ProperJoints
