import RauzyN4.HNNDetectorUniversalLift
import RauzyN4.FreeKernelTransport

/-! The ACTUAL simultaneous HNN detector with trivial edge groups is a
free product of its original vertex factors and a free group on the actual
edge index. No spanning tree, finite graph presentation or source pi1
isomorphism is required. Its arbitrary replay has free kernel whenever
the original vertex-factor replays are injective. -/
noncomputable section
open Function Monoid
namespace RauzyN4.TrivialEdgeHNNKernel
open DisconnectedHNNDetector
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
universe u v

section Extensionality
variable {E G : Type u} [Group G]
variable {H : E → Type u} [∀ e, Group (H e)]
variable (f g : ∀ e, H e →* G)
variable (hf : ∀ e, Injective (f e)) (hg : ∀ e, Injective (g e))

theorem detector_hom_ext {K : Type v} [Group K]
    {r s : Detector f g hf hg →* K}
    (hb : r.comp (embedding f g hf hg) = s.comp (embedding f g hf hg))
    (ht : ∀ e, r (stableLetter f g hf hg e) = s (stableLetter f g hf hg e)) : r = s := by
  apply Monoid.PushoutI.hom_ext
  · intro i
    cases i with
    | none =>
      ext x
      have he : Monoid.PushoutI.of (φ := baseMap f g hf hg) none x =
          embedding f g hf hg x :=
        Monoid.PushoutI.of_apply_eq_base (baseMap f g hf hg) none x
      change r (Monoid.PushoutI.of (φ := baseMap f g hf hg) none x) =
        s (Monoid.PushoutI.of (φ := baseMap f g hf hg) none x)
      rw [he]
      exact DFunLike.congr_fun hb x
    | some e =>
      apply HNNExtension.hom_ext
      · ext x
        have he : Monoid.PushoutI.of (φ := baseMap f g hf hg) (some e)
            (HNNExtension.of x) = embedding f g hf hg x :=
          Monoid.PushoutI.of_apply_eq_base (baseMap f g hf hg) (some e) x
        change r (Monoid.PushoutI.of (φ := baseMap f g hf hg) (some e)
          (HNNExtension.of x)) = s (Monoid.PushoutI.of (φ := baseMap f g hf hg) (some e)
          (HNNExtension.of x))
        rw [he]
        exact DFunLike.congr_fun hb x
      · exact ht e
  · exact hb
end Extensionality

variable {I E : Type u} {B : I → Type u} [∀ i, Group (B i)]
variable {H : E → Type u} [∀ e, Group (H e)]
variable (f g : ∀ e, H e →* CoprodI B)
variable (hf : ∀ e, Injective (f e)) (hg : ∀ e, Injective (g e))

abbrev Source := CoprodI (CoproductFreeFactorKernel.Factors B E)

def baseInto : CoprodI B →* Source (B := B) (E := E) :=
  CoprodI.lift (fun i => CoprodI.of
    (M := CoproductFreeFactorKernel.Factors B E) (i := some i))

def edgeInto (e : E) : Source (B := B) (E := E) :=
  CoprodI.of (M := CoproductFreeFactorKernel.Factors B E) (i := none) (FreeGroup.of e)

def sourceFactor : ∀ i : Option I,
    CoproductFreeFactorKernel.Factors B E i →* Detector f g hf hg
  | none => FreeGroup.lift (stableLetter f g hf hg)
  | some i => (embedding f g hf hg).comp (CoprodI.of (i := i))

def fromSource : Source (B := B) (E := E) →* Detector f g hf hg :=
  CoprodI.lift (sourceFactor f g hf hg)

theorem fromSource_base (x : CoprodI B) :
    fromSource f g hf hg (baseInto x) = embedding f g hf hg x := by
  have he : (fromSource f g hf hg).comp baseInto = embedding f g hf hg := by
    ext i h
    simp only [MonoidHom.comp_apply, baseInto, fromSource, CoprodI.lift_of, sourceFactor] <;> rfl
  exact DFunLike.congr_fun he x

@[simp] theorem fromSource_edge (e : E) :
    fromSource f g hf hg (edgeInto e) = stableLetter f g hf hg e := by
  simp only [fromSource, edgeInto, CoprodI.lift_of, sourceFactor]
  change (FreeGroup.lift (stableLetter f g hf hg)) (FreeGroup.of e) =
    stableLetter f g hf hg e
  exact FreeGroup.lift_apply_of

@[simp] theorem fromSource_piece (i : I) (x : B i) :
    fromSource f g hf hg (CoprodI.of (i := some i) x) =
      embedding f g hf hg (CoprodI.of (i := i) x) := by
  simp only [fromSource, CoprodI.lift_of, sourceFactor, MonoidHom.comp_apply] <;> rfl

variable [hEdges : ∀ e, Subsingleton (H e)]

def toSource : Detector f g hf hg →* Source (B := B) (E := E) :=
  HNNDetectorUniversalLift.lift f g hf hg baseInto edgeInto (by
    intro e h
    have hh : h = 1 := Subsingleton.elim _ _
    subst h
    simp)

@[simp] theorem toSource_base (x : CoprodI B) :
    toSource f g hf hg (embedding f g hf hg x) = baseInto x :=
  HNNDetectorUniversalLift.lift_embedding f g hf hg _ _ _ x

@[simp] theorem toSource_edge (e : E) :
    toSource f g hf hg (stableLetter f g hf hg e) = edgeInto e :=
  HNNDetectorUniversalLift.lift_stableLetter f g hf hg _ _ _ e

theorem fromSource_toSource :
    (fromSource f g hf hg).comp (toSource f g hf hg) = MonoidHom.id _ := by
  apply detector_hom_ext f g hf hg
  · apply MonoidHom.ext
    intro x
    change fromSource f g hf hg (toSource f g hf hg (embedding f g hf hg x)) =
      embedding f g hf hg x
    rw [toSource_base, fromSource_base]
  · intro e
    change fromSource f g hf hg (toSource f g hf hg (stableLetter f g hf hg e)) =
      stableLetter f g hf hg e
    rw [toSource_edge, fromSource_edge]

theorem toSource_fromSource :
    (toSource f g hf hg).comp (fromSource f g hf hg) = MonoidHom.id _ := by
  apply CoprodI.ext_hom
  intro i
  cases i with
  | none =>
    apply FreeGroup.ext_hom
    intro e
    change toSource f g hf hg (fromSource f g hf hg (edgeInto e)) = edgeInto e
    rw [fromSource_edge, toSource_edge]
  | some i =>
    apply MonoidHom.ext
    intro x
    change toSource f g hf hg (fromSource f g hf hg (CoprodI.of (i := some i) x)) =
      CoprodI.of (i := some i) x
    rw [fromSource_piece, toSource_base]
    simp only [baseInto, CoprodI.lift_of] <;> rfl

def equiv : Detector f g hf hg ≃* Source (B := B) (E := E) where
  toFun := toSource f g hf hg
  invFun := fromSource f g hf hg
  left_inv x := DFunLike.congr_fun (fromSource_toSource f g hf hg) x
  right_inv x := DFunLike.congr_fun (toSource_fromSource f g hf hg) x
  map_mul' := (toSource f g hf hg).map_mul

variable {K : Type v} [Group K] (r : Detector f g hf hg →* K)

def vertexMap (i : I) : B i →* K :=
  r.comp ((embedding f g hf hg).comp (CoprodI.of (i := i)))

def letterMap (e : E) : K := r (stableLetter f g hf hg e)

theorem source_evaluation :
    r.comp (fromSource f g hf hg) =
      CoproductFreeFactorKernel.evaluation (vertexMap f g hf hg r) (letterMap f g hf hg r) := by
  apply CoprodI.ext_hom
  intro i
  cases i with
  | none =>
    apply FreeGroup.ext_hom
    intro e
    change r (fromSource f g hf hg (edgeInto e)) =
      CoproductFreeFactorKernel.evaluation (vertexMap f g hf hg r)
        (letterMap f g hf hg r)
        (CoprodI.of (M := CoproductFreeFactorKernel.Factors B E) (i := none) (FreeGroup.of e))
    calc
      _ = r (stableLetter f g hf hg e) := congrArg r (fromSource_edge f g hf hg e)
      _ = FreeGroup.lift (letterMap f g hf hg r) (FreeGroup.of e) :=
        FreeGroup.lift_apply_of.symm
      _ = _ := (CoproductFreeFactorKernel.evaluation_of_free
        (vertexMap f g hf hg r) (letterMap f g hf hg r) (FreeGroup.of e)).symm
  | some i =>
    apply MonoidHom.ext
    intro x
    simpa only [MonoidHom.comp_apply, CoproductFreeFactorKernel.evaluation_of_piece,
      vertexMap] using congrArg r (fromSource_piece f g hf hg i x)

theorem evaluation_triangle :
    (CoproductFreeFactorKernel.evaluation (vertexMap f g hf hg r)
      (letterMap f g hf hg r)).comp (toSource f g hf hg) = r := by
  rw [← source_evaluation, MonoidHom.comp_assoc, fromSource_toSource]
  rfl

include hEdges in
theorem kernel_isFree (hr : ∀ i, Injective (vertexMap f g hf hg r i)) :
    IsFreeGroup r.ker := by
  let q := CoproductFreeFactorKernel.evaluation
    (vertexMap f g hf hg r) (letterMap f g hf hg r)
  letI : IsFreeGroup q.ker := CoproductFreeFactorKernel.kernel_isFree _ _ hr
  exact FreeKernelTransport.of_injective_square (toSource f g hf hg) r q
    (equiv f g hf hg).injective (evaluation_triangle f g hf hg r)

end RauzyN4.TrivialEdgeHNNKernel
