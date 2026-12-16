import RauzyN4.OriginalProperJointContractionTable
import Mathlib.Topology.TietzeExtension

/-! Exact absolute-extensor structures on original points, complete original
arcs, and their affine images. Contractibility alone is not used as an
extension criterion. The interval is an explicit retract of the real line. -/
noncomputable section
open Set Topology
namespace RauzyN4.ExtensorModels
universe u v w
set_option maxHeartbeats 4000000

theorem homeomorph_transfer {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    (e : X ≃ₜ Y) [TietzeExtension.{u,w} Y] : TietzeExtension.{u,v} X := by
  apply TietzeExtension.of_retract (e : C(X,Y)) (e.symm : C(Y,X))
  apply ContinuousMap.ext
  intro x
  exact e.symm_apply_apply x

theorem singleton_tietze {X : Type v} [TopologicalSpace X] [Nonempty X] [Subsingleton X] :
    TietzeExtension.{u,v} X where
  exists_restrict_eq' A _ f := by
    refine ⟨ContinuousMap.const _ (Classical.arbitrary X),?_⟩
    apply ContinuousMap.ext
    intro a
    exact Subsingleton.elim _ _

def intervalClamp : C(ℝ,unitInterval) where
  toFun x := ⟨max 0 (min 1 x),le_max_left _ _,by
    exact max_le (by norm_num) (min_le_left _ _)⟩
  continuous_toFun := (continuous_const.max (continuous_const.min continuous_id)).subtype_mk _

theorem interval_tietze : TietzeExtension.{u,0} unitInterval := by
  apply TietzeExtension.of_retract (⟨Subtype.val,continuous_subtype_val⟩ : C(unitInterval,ℝ)) intervalClamp
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact max_eq_right (x.property.1.trans_eq (min_eq_right x.property.2).symm) |>.trans (min_eq_right x.property.2)

def affineImageHomeomorph (K : Set R4) (hK : K ⊆ stablePlane) (l : Z4) :
    K ≃ₜ branchAffine l '' K where
  toFun x := ⟨branchAffine l x.val,⟨x.val,x.property,rfl⟩⟩
  invFun y := ⟨G (y.val-proj l),by
    obtain ⟨x,hx,he⟩ := y.property
    have h : G (y.val-proj l)=x := by
      rw [← he]
      change G (proj l+H x-proj l)=x
      rw [add_sub_cancel_left,G_H,P_eq_self (hK hx)]
    rw [h]
    exact hx⟩
  left_inv := by
    intro x
    apply Subtype.ext
    change G (proj l+H x.val-proj l)=x.val
    rw [add_sub_cancel_left,G_H,P_eq_self (hK x.property)]
  right_inv := by
    intro y
    apply Subtype.ext
    change branchAffine l (G (y.val-proj l))=y.val
    obtain ⟨x,hx,he⟩ := y.property
    rw [← he]
    change branchAffine l (G (proj l+H x-proj l))=branchAffine l x
    rw [add_sub_cancel_left,G_H,P_eq_self (hK hx)]
  continuous_toFun := ((continuous_const.add (continuous_H.comp continuous_subtype_val))).subtype_mk _
  continuous_invFun := (continuous_G.comp (continuous_subtype_val.sub continuous_const)).subtype_mk _

end RauzyN4.ExtensorModels

namespace RauzyN4.Coloured.Common.Cofaces.ProperJoints
open Faces
universe u
set_option maxHeartbeats 4000000

theorem kind_tietze (L : Cells) (g : Good) (k : Kind) (hk : checkKind L g k=true)
    (hproper : 2 ≤ (select L g.1).length) : TietzeExtension.{u,0} (contact g.2.1.value.common) := by
  cases k with
  | single => have hh : (select L g.1).length ≤ 1 := of_decide_eq_true hk;omega
  | point =>
    have hh : g.2.1.value.common ∈ Common.Data.singletonIds := of_decide_eq_true hk
    rw [contact_singleton hh]
    exact ExtensorModels.singleton_tietze
  | arc a =>
    have he : g.2.1.value.common=ArcData.arcId a := of_decide_eq_true hk
    rw [he]
    letI : TietzeExtension.{u,0} ReversingZipper.Interval := ExtensorModels.interval_tietze
    exact ExtensorModels.homeomorph_transfer (ArcGeometry.originalArcHomeomorph a).symm

theorem checked_tietze (L : Cells) (gs : List Good) (ks : List Kind) (h : check L gs ks=true) :
    ∀ g∈gs,2 ≤ (select L g.1).length → TietzeExtension.{u,0} (contact g.2.1.value.common) := by
  induction gs generalizing ks with
  | nil => simp
  | cons g gs ih =>
    cases ks with
    | nil => simp [check] at h
    | cons k ks =>
      obtain ⟨hk,ht⟩ := (Bool.and_eq_true _ _).mp h
      intro a ha hp
      rcases List.mem_cons.mp ha with rfl|ha
      · exact kind_tietze L a k hk hp
      · exact ih ks ht a ha hp

variable {L : Cells} (D : Data L)
include D

theorem original_joint_tietze (m : ℕ) (hm0 : 0 < m) (hm : m < 2^L.length)
    (hp : 2 ≤ (select L m).length) (hne : (joint (select L m)).Nonempty) :
    TietzeExtension.{u,0} (joint (select L m)) := by
  obtain ⟨g,hg,he,_⟩ := D.classifier.mask_classified hm (Nat.ne_of_gt hm0) hne
  have hlen : 2 ≤ (select L g.1).length := by rwa [he]
  have hc := checked_tietze L D.classifier.good D.kinds D.checked g hg hlen
  rw [← he,D.classifier.positive_joint g hg]
  letI := hc
  let e := (Homeomorph.addLeft (proj g.2.2)).isEmbedding.homeomorphImage (contact g.2.1.value.common)
  exact ExtensorModels.homeomorph_transfer e.symm

end RauzyN4.Coloured.Common.Cofaces.ProperJoints
