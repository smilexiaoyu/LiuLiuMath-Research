import RauzyN4.R148DiskTraceContractions
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Topology.TietzeExtension

/-! A disk cut retaining the whole open disk is convex in the ORIGINAL
coordinates even when arbitrary rim points have been removed. Hence a
retraction onto an interval seam gives a seam-fixed homotopy in the same
cut. No collar, NDR, or extension operator is assumed. -/
noncomputable section
open Set Topology
namespace RauzyN4.R148ConvexTraceRelativeHomotopy
open R148ActualRecursiveOpenPortPieceContractions R148DiskTraceContractions
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- Whole open interval retained; either, both, or neither endpoint may remain. -/
theorem interval_sandwich_ordConnected (T : Set ℝ)
    (hlo : Ioo (0:ℝ) 1 ⊆ T) (hhi : T ⊆ Icc (0:ℝ) 1) : OrdConnected T := by
  constructor
  intro x hx y hy z hz
  have hz0 : 0 ≤ z := (hhi hx).1.trans hz.1
  have hz1 : z ≤ 1 := hz.2.trans (hhi hy).2
  by_cases h0 : z = 0
  · have he : x = z := le_antisymm hz.1 (by linarith [(hhi hx).1])
    exact he ▸ hx
  by_cases h1 : z = 1
  · have he : y = z := le_antisymm (by linarith [(hhi hy).2]) hz.2
    exact he ▸ hy
  exact hlo ⟨lt_of_le_of_ne hz0 (Ne.symm h0),lt_of_le_of_ne hz1 h1⟩

/-- Tietze is applied to a REAL interval coordinate on the exact closed seam. -/
theorem interval_seam_retraction {X : Type} [TopologicalSpace X] [NormalSpace X]
    (A : Set X) (hA : IsClosed A) (T : Set ℝ) (hT : OrdConnected T)
    (hn : T.Nonempty) (e : ↥T ≃ₜ ↥A) :
    ∃ r : C(X,↥A), ∀ a : ↥A, r a.val = a := by
  letI := hT
  let f : C(↥A,ℝ) := ⟨fun a => (e.symm a : ℝ),
    continuous_subtype_val.comp e.symm.continuous⟩
  obtain ⟨g,hg,he⟩ := f.exists_restrict_eq_forall_mem_of_closed
    (fun a => (e.symm a).property) hn hA
  refine ⟨⟨fun x => e ⟨g x,hg x⟩,
    e.continuous.comp (g.continuous.subtype_mk _)⟩,?_⟩
  intro a
  have hv : g a.val = (e.symm a : ℝ) := congrArg (fun k : C(↥A,ℝ) => k a) he
  change e ⟨g a.val,hg a.val⟩ = a
  exact (congrArg e (Subtype.ext hv)).trans (e.apply_symm_apply a)

def flatDomain (S : Set ↥ModelDisk) : Set ModelPlane := Subtype.val '' S

/-- Strict convexity rules out a segment running along deleted rim points. -/
theorem flatDomain_convex (S : Set ↥ModelDisk) (hS : modelOpenDisk ⊆ S) :
    Convex ℝ (flatDomain S) := by
  apply convex_iff_pairwise_pos.mpr
  rintro x ⟨u,hu,rfl⟩ y ⟨v,hv,rfl⟩ hne a b ha hb hab
  have hi : a • (u:ModelPlane) + b • (v:ModelPlane) ∈
      interior (Metric.closedBall (0:ModelPlane) 1) :=
    (strictConvex_closedBall ℝ (0:ModelPlane) 1) u.property v.property hne ha hb hab
  rw [interior_closedBall _ (by norm_num : (1:ℝ) ≠ 0)] at hi
  exact ⟨⟨_,Metric.ball_subset_closedBall hi⟩,hS hi,rfl⟩

def flatTraceHomeomorph {X : Type} [TopologicalSpace X] (K U : Set X)
    (E : ↥ModelDisk ≃ₜ ↥K) :
    ↥(K ∩ U) ≃ₜ ↥(flatDomain (traceDomain E U)) :=
  (traceHomeomorph E U).symm.trans
    (Topology.IsEmbedding.subtypeVal.homeomorphImage (traceDomain E U))

/-- Interpolation in proved convex coordinates; all fixed values remain fixed. -/
def coordinateHomotopy {X : Type} [TopologicalSpace X]
    (D : Set ModelPlane) (hD : Convex ℝ D) (e : X ≃ₜ ↥D) (r : C(X,X)) :
    (ContinuousMap.id X).Homotopy r where
  toFun tx := e.symm ⟨(1-(tx.1:ℝ)) • (e tx.2 : ModelPlane) +
      (tx.1:ℝ) • (e (r tx.2) : ModelPlane),
    hD (e tx.2).property (e (r tx.2)).property
      (sub_nonneg.mpr tx.1.property.2) tx.1.property.1 (sub_add_cancel _ _)⟩
  continuous_toFun := by fun_prop
  map_zero_left x := by
    change e.symm ⟨_,_⟩ = x
    convert e.symm_apply_apply x using 1 <;> congr 1 <;> ext <;> simp
  map_one_left x := by
    change e.symm ⟨_,_⟩ = r x
    convert e.symm_apply_apply (r x) using 1 <;> congr 1 <;> ext <;> simp

theorem coordinateHomotopy_fixed {X : Type} [TopologicalSpace X]
    (D : Set ModelPlane) (hD : Convex ℝ D) (e : X ≃ₜ ↥D) (r : C(X,X))
    (x : X) (hx : r x = x) (t : unitInterval) :
    coordinateHomotopy D hD e r (t,x) = x := by
  change e.symm ⟨(1-(t:ℝ)) • (e x:ModelPlane) + (t:ℝ) • (e (r x):ModelPlane),_⟩ = x
  trans e.symm (e x)
  · apply congrArg e.symm
    apply Subtype.ext
    simp only [hx,←add_smul,sub_add_cancel,one_smul]
  · exact e.symm_apply_apply x

end RauzyN4.R148ConvexTraceRelativeHomotopy
