import RauzyN4.OriginalRootANRFinal
import RauzyN4.IntrinsicRootCircles
import RauzyN4.FiniteClosedPasting
import Mathlib.Topology.Homotopy.Equiv

/-! The original-boundary half of R148, Lemma 9.1. The already proved
absolute extensions of the twelve unchanged roots give relative homotopies
which paste on the ENTIRE actual boundary. No root disk, boundary ANR,
nerve theorem, boundary sphere or deleted-member H1 is assumed. -/
noncomputable section
open Set Topology unitInterval
namespace RauzyN4.BoundaryComparison
set_option maxHeartbeats 5000000
attribute [local fun_prop] boundaryVal_continuous

/-- The entire union of the actual relative frontiers of the twelve roots. -/
def seam : Set BoundarySpace := ⋃ r : Fin 12, frontier (boundaryFace r)

theorem seam_closed : IsClosed seam :=
  isClosed_iUnion_of_finite (fun _ => isClosed_frontier)

theorem overlap_mem_seam {r s : Fin 12} (hrs : r ≠ s)
    {x : BoundarySpace} (hr : x ∈ boundaryFace r) (hs : x ∈ boundaryFace s) :
    x ∈ seam := by
  apply mem_iUnion.mpr
  refine ⟨r, ?_⟩
  rw [frontier, (boundaryFace_isClosed r).closure_eq]
  exact ⟨hr, fun hi => Set.disjoint_left.mp
    (boundaryFaces_avoid_interior hrs.symm) hs hi⟩

/-- Exact root-membership preservation, for all points of every full root. -/
def RespectsFaces (f : C(BoundarySpace, BoundarySpace)) : Prop :=
  ∀ r : Fin 12, ∀ x ∈ boundaryFace r, f x ∈ boundaryFace r

theorem root_absolute_retraction (r : Fin 12) :
    ∃ q : C(R4, rootContact r), ∀ x : rootContact r, q x.val = x := by
  obtain ⟨q, hq⟩ := OriginalExtensor.original_root_absolute_extension r
    (rootContact r) (rootContact_isCompact r).isClosed (ContinuousMap.id _)
  exact ⟨q, fun x => congrArg (fun f : C(rootContact r, rootContact r) => f x) hq⟩

def rootRetraction (r : Fin 12) : C(R4, rootContact r) :=
  Classical.choose (root_absolute_retraction r)

@[simp] theorem rootRetraction_fixed (r : Fin 12) (x : rootContact r) :
    rootRetraction r x.val = x := Classical.choose_spec (root_absolute_retraction r) x

def rootInclusion (r : Fin 12) : C(rootContact r, BoundarySpace) where
  toFun x := liftRootPoint r x.val x.property
  continuous_toFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem rootInclusion_point (r : Fin 12) (x : BoundarySpace)
    (hx : x ∈ boundaryFace r) :
    rootInclusion r ⟨boundaryVal x, hx⟩ = x := by
  apply boundaryVal_embedding.injective
  rfl

/-- Retraction of linear interpolation is used only inside one full root.
On a common seam where the two maps agree it fixes that common value. -/
def blend (r : Fin 12) (f g : C(BoundarySpace, BoundarySpace)) :
    C(I × BoundarySpace, BoundarySpace) :=
  (rootInclusion r).comp ((rootRetraction r).comp
    ⟨fun tx => (1 - (tx.1 : ℝ)) • boundaryVal (f tx.2) +
      (tx.1 : ℝ) • boundaryVal (g tx.2), by fun_prop⟩)

theorem blend_mem (r : Fin 12) (f g : C(BoundarySpace, BoundarySpace))
    (tx : I × BoundarySpace) : blend r f g tx ∈ boundaryFace r :=
  (rootRetraction r _).property

theorem blend_zero (r : Fin 12) (f g : C(BoundarySpace, BoundarySpace))
    (x : BoundarySpace) (hx : f x ∈ boundaryFace r) :
    blend r f g (0,x) = f x := by
  change rootInclusion r (rootRetraction r
    ((1 - (0 : ℝ)) • boundaryVal (f x) + (0 : ℝ) • boundaryVal (g x))) = f x
  simp only [sub_zero, one_smul, zero_smul, add_zero]
  rw [rootRetraction_fixed r ⟨boundaryVal (f x), hx⟩]
  exact rootInclusion_point r (f x) hx

theorem blend_one (r : Fin 12) (f g : C(BoundarySpace, BoundarySpace))
    (x : BoundarySpace) (hx : g x ∈ boundaryFace r) :
    blend r f g (1,x) = g x := by
  change rootInclusion r (rootRetraction r
    ((1 - (1 : ℝ)) • boundaryVal (f x) + (1 : ℝ) • boundaryVal (g x))) = g x
  simp only [sub_self, one_smul, zero_smul, zero_add]
  rw [rootRetraction_fixed r ⟨boundaryVal (g x), hx⟩]
  exact rootInclusion_point r (g x) hx

theorem blend_fixed (r : Fin 12) (f g : C(BoundarySpace, BoundarySpace))
    (t : I) (x : BoundarySpace) (hx : f x ∈ boundaryFace r) (he : f x = g x) :
    blend r f g (t,x) = f x := by
  change rootInclusion r (rootRetraction r
    ((1 - (t : ℝ)) • boundaryVal (f x) + (t : ℝ) • boundaryVal (g x))) = f x
  rw [← he, ← add_smul, sub_add_cancel, one_smul,
    rootRetraction_fixed r ⟨boundaryVal (f x), hx⟩]
  exact rootInclusion_point r (f x) hx

/-- A homotopy on the ENTIRE original boundary, preserving every original
root and fixing the entire original seam, not just the fourteen vertices. -/
theorem original_boundary_relative_homotopy
    (f g : C(BoundarySpace, BoundarySpace))
    (hf : RespectsFaces f) (hg : RespectsFaces g) (he : Set.EqOn f g seam) :
    ∃ H : f.Homotopy g,
      (∀ (t : I) (r : Fin 12) (x : BoundarySpace), x ∈ boundaryFace r →
        H (t,x) ∈ boundaryFace r) ∧
      (∀ (t : I) (x : BoundarySpace), x ∈ seam → H (t,x) = f x) := by
  let D : Fin 12 → Set (I × BoundarySpace) := fun r => Prod.snd ⁻¹' boundaryFace r
  have hD : ∀ r, IsClosed (D r) := fun r =>
    (boundaryFace_isClosed r).preimage continuous_snd
  have hc : (⋃ r, D r) = univ := by
    apply eq_univ_iff_forall.mpr
    intro tx
    obtain ⟨r, hr⟩ := boundaryFace_cover tx.2
    exact mem_iUnion.mpr ⟨r, hr⟩
  let maps : ∀ r, C(D r, BoundarySpace) := fun r => (blend r f g).restrict (D r)
  have agree : ∀ r s tx (hr : tx ∈ D r) (hs : tx ∈ D s),
      maps r ⟨tx,hr⟩ = maps s ⟨tx,hs⟩ := by
    intro r s tx hr hs
    by_cases hrs : r = s
    · subst s; rfl
    · have hx := he (overlap_mem_seam hrs hr hs)
      exact (blend_fixed r f g tx.1 tx.2 (hf r tx.2 hr) hx).trans
        (blend_fixed s f g tx.1 tx.2 (hf s tx.2 hs) hx).symm
  let P := ClosedPasting.paste D hD hc maps agree
  have on (r : Fin 12) (tx : I × BoundarySpace) (hr : tx ∈ D r) :
      P tx = blend r f g tx :=
    ClosedPasting.paste_on D hD hc maps agree r ⟨tx,hr⟩
  let H : f.Homotopy g := {
    toContinuousMap := P
    map_zero_left x := by
      obtain ⟨r, hr⟩ := boundaryFace_cover x
      exact (on r (0,x) hr).trans (blend_zero r f g x (hf r x hr))
    map_one_left x := by
      obtain ⟨r, hr⟩ := boundaryFace_cover x
      exact (on r (1,x) hr).trans (blend_one r f g x (hg r x hr)) }
  refine ⟨H, ?_, ?_⟩
  · intro t r x hx
    change P (t,x) ∈ boundaryFace r
    rw [on r (t,x) hx]
    exact blend_mem r f g (t,x)
  · intro t x hx
    obtain ⟨r, hr⟩ := boundaryFace_cover x
    exact (on r (t,x) hr).trans (blend_fixed r f g t x (hf r x hr) (he hx))

theorem original_boundary_map_homotopic_id
    (f : C(BoundarySpace, BoundarySpace)) (hf : RespectsFaces f)
    (he : ∀ x ∈ seam, f x = x) : f.Homotopic (ContinuousMap.id _) := by
  obtain ⟨H, _⟩ := original_boundary_relative_homotopy f (ContinuousMap.id _)
    hf (fun _ _ hx => hx) he
  exact ⟨H⟩

end RauzyN4.BoundaryComparison
