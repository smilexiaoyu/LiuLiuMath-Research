import RauzyN4.GlobalHNNFaithful
import RauzyN4.TrivialEdgeHNNKernel

/-! A genuine open-cover free-kernel theorem for an actual continuous map.
Every based map on either cover side is faithful; overlap groups are trivial.
The full map may kill mixed graph words. Its kernel is nevertheless free,
using the actual global HNN detector and its actual replay gauge. -/
noncomputable section
open CategoryTheory Set Function Monoid
open scoped ContinuousMap
open DifferentialGeometry.Topology.VanKampen
namespace RauzyN4.OpenCoverFreeKernel
open DisconnectedOpenCoverGluing FaithfulComponentRepresentation
open GlobalHNNDetectionGoal GlobalHNNReplay
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
universe u v

variable {X : Type u} [TopologicalSpace X] (U V : Set X)

abbrev VertexIndex := Skeleton U ⊕ Skeleton V
def Vertex : VertexIndex U V → Type u
  | .inl x => VertexGroup U x
  | .inr x => VertexGroup V x
instance vertexGroupInstance (i : VertexIndex U V) : Group (Vertex U V i) := by
  cases i <;> dsimp [Vertex] <;> infer_instance

abbrev FlatSource := CoprodI (CoproductFreeFactorKernel.Factors (Vertex U V) (Edge U V))

def sideInto : ∀ i : Bool, SideFactor U V i →* FlatSource U V
  | false => CoprodI.lift (fun x => CoprodI.of
      (M := CoproductFreeFactorKernel.Factors (Vertex U V) (Edge U V)) (i := some (Sum.inl x)))
  | true => CoprodI.lift (fun x => CoprodI.of
      (M := CoproductFreeFactorKernel.Factors (Vertex U V) (Edge U V)) (i := some (Sum.inr x)))
def baseInto : BaseGroup U V →* FlatSource U V := CoprodI.lift (sideInto U V)
def edgeInto (e : Edge U V) : FlatSource U V :=
  CoprodI.of (M := CoproductFreeFactorKernel.Factors (Vertex U V) (Edge U V))
    (i := none) (FreeGroup.of e)

def vertexIntoBase : ∀ i : VertexIndex U V, Vertex U V i →* BaseGroup U V
  | .inl x => (CoprodI.of (M := SideFactor U V) (i := false)).comp
      (CoprodI.of (M := VertexGroup U) (i := x))
  | .inr x => (CoprodI.of (M := SideFactor U V) (i := true)).comp
      (CoprodI.of (M := VertexGroup V) (i := x))

variable
  (hleft : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z))
  (hright : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z))

def backFactor : ∀ i : Option (VertexIndex U V),
    CoproductFreeFactorKernel.Factors (Vertex U V) (Edge U V) i →*
      DetectionGroup U V hleft hright
  | none => FreeGroup.lift (stableLetter U V hleft hright)
  | some i => (baseEmbedding U V hleft hright).comp (vertexIntoBase U V i)
def back : FlatSource U V →* DetectionGroup U V hleft hright :=
  CoprodI.lift (backFactor U V hleft hright)

theorem back_base (x : BaseGroup U V) :
    back U V hleft hright (baseInto U V x) = baseEmbedding U V hleft hright x := by
  have he : (back U V hleft hright).comp (baseInto U V) = baseEmbedding U V hleft hright := by
    apply CoprodI.ext_hom
    intro i
    cases i <;> apply CoprodI.ext_hom <;> intro x <;> apply MonoidHom.ext <;> intro h <;>
      simp only [back, backFactor, baseInto, sideInto, vertexIntoBase,
        MonoidHom.comp_apply, CoprodI.lift_of] <;> rfl
  exact DFunLike.congr_fun he x

@[simp] theorem back_edge (e : Edge U V) :
    back U V hleft hright (edgeInto U V e) = stableLetter U V hleft hright e := by
  simp only [back, edgeInto, CoprodI.lift_of, backFactor]
  change (FreeGroup.lift (stableLetter U V hleft hright)) (FreeGroup.of e) = _
  exact FreeGroup.lift_apply_of

section TrivialEdges
variable [hEdges : ∀ e : Edge U V, Subsingleton (EdgeGroup U V e)]

def code : DetectionGroup U V hleft hright →* FlatSource U V :=
  HNNDetectorUniversalLift.lift (edgeLeft U V) (edgeRight U V)
    (edgeLeft_injective U V hleft) (edgeRight_injective U V hright)
    (baseInto U V) (edgeInto U V) (by
      intro e h
      have hh : h = 1 := Subsingleton.elim _ _
      subst h
      simp)

@[simp] theorem code_base (x : BaseGroup U V) :
    code U V hleft hright (baseEmbedding U V hleft hright x) = baseInto U V x :=
  HNNDetectorUniversalLift.lift_embedding _ _ _ _ _ _ _ x

@[simp] theorem code_edge (e : Edge U V) :
    code U V hleft hright (stableLetter U V hleft hright e) = edgeInto U V e :=
  HNNDetectorUniversalLift.lift_stableLetter _ _ _ _ _ _ _ e

theorem back_code :
    (back U V hleft hright).comp (code U V hleft hright) = MonoidHom.id _ := by
  apply TrivialEdgeHNNKernel.detector_hom_ext (edgeLeft U V) (edgeRight U V)
    (edgeLeft_injective U V hleft) (edgeRight_injective U V hright)
  · apply MonoidHom.ext
    intro x
    change back U V hleft hright (code U V hleft hright
      (baseEmbedding U V hleft hright x)) = baseEmbedding U V hleft hright x
    rw [code_base, back_base]
  · intro e
    change back U V hleft hright (code U V hleft hright
      (stableLetter U V hleft hright e)) = stableLetter U V hleft hright e
    rw [code_edge, back_edge]

theorem code_injective : Injective (code U V hleft hright) :=
  (show LeftInverse (back U V hleft hright) (code U V hleft hright) from
    fun x => DFunLike.congr_fun (back_code U V hleft hright) x).injective

section ArbitraryReplay
variable {K : Type v} [Group K] (r : DetectionGroup U V hleft hright →* K)

def vertexReplay (i : VertexIndex U V) : Vertex U V i →* K :=
  r.comp ((baseEmbedding U V hleft hright).comp (vertexIntoBase U V i))
def flatEvaluation : FlatSource U V →* K :=
  CoproductFreeFactorKernel.evaluation (vertexReplay U V hleft hright r)
    (fun e => r (stableLetter U V hleft hright e))

theorem evaluation_base (x : BaseGroup U V) :
    flatEvaluation U V hleft hright r (baseInto U V x) = r (baseEmbedding U V hleft hright x) := by
  have he : (flatEvaluation U V hleft hright r).comp (baseInto U V) =
      r.comp (baseEmbedding U V hleft hright) := by
    apply CoprodI.ext_hom
    intro i
    cases i <;> apply CoprodI.ext_hom <;> intro x <;> apply MonoidHom.ext <;> intro h <;>
      simp only [flatEvaluation, vertexReplay, baseInto, sideInto, vertexIntoBase,
        MonoidHom.comp_apply, CoprodI.lift_of,
        CoproductFreeFactorKernel.evaluation_of_piece] <;> rfl
  exact DFunLike.congr_fun he x

theorem evaluation_triangle :
    (flatEvaluation U V hleft hright r).comp (code U V hleft hright) = r := by
  apply TrivialEdgeHNNKernel.detector_hom_ext (edgeLeft U V) (edgeRight U V)
    (edgeLeft_injective U V hleft) (edgeRight_injective U V hright)
  · apply MonoidHom.ext
    intro x
    change flatEvaluation U V hleft hright r (code U V hleft hright
      (baseEmbedding U V hleft hright x)) = r (baseEmbedding U V hleft hright x)
    rw [code_base, evaluation_base]
  · intro e
    change flatEvaluation U V hleft hright r (code U V hleft hright
      (stableLetter U V hleft hright e)) = r (stableLetter U V hleft hright e)
    rw [code_edge]
    calc
      _ = FreeGroup.lift (fun z => r (stableLetter U V hleft hright z)) (FreeGroup.of e) :=
        CoproductFreeFactorKernel.evaluation_of_free _ _ (FreeGroup.of e)
      _ = _ := FreeGroup.lift_apply_of

include hEdges in
theorem detector_replay_kernel_free
    (hr : ∀ i, Injective (vertexReplay U V hleft hright r i)) : IsFreeGroup r.ker := by
  letI : IsFreeGroup (flatEvaluation U V hleft hright r).ker :=
    CoproductFreeFactorKernel.kernel_isFree _ _ hr
  exact FreeKernelTransport.of_injective_square (code U V hleft hright) r
    (flatEvaluation U V hleft hright r) (code_injective U V hleft hright)
    (evaluation_triangle U V hleft hright r)

end ArbitraryReplay
section FunctorReplay
variable {K : Type v} [Group K] (F : FundamentalGroupoid X ⥤ SingleObj K)

include hEdges in
theorem replay_kernel_free
    (hL : (leftFunctor U F).Faithful) (hR : (rightFunctor V F).Faithful) :
    IsFreeGroup (replay U V F hleft hright).ker := by
  apply detector_replay_kernel_free
  intro i
  cases i with
  | inl x =>
    letI := hL
    intro a b hab
    apply Subtype.ext
    apply (leftFunctor U F).map_injective
    change replay U V F hleft hright (baseEmbedding U V hleft hright
      (CoprodI.of (i := false) (CoprodI.of (i := x) a))) =
      replay U V F hleft hright (baseEmbedding U V hleft hright
      (CoprodI.of (i := false) (CoprodI.of (i := x) b))) at hab
    simp only [replay_base, baseReplay, CoprodI.lift_of, sideReplay] at hab
    change (CoprodI.lift (GlobalComponentReplay.vertexReplay (leftFunctor U F)))
        (CoprodI.of (M := VertexGroup U) (i := x) a) =
      (CoprodI.lift (GlobalComponentReplay.vertexReplay (leftFunctor U F)))
        (CoprodI.of (M := VertexGroup U) (i := x) b) at hab
    rw [CoprodI.lift_of, CoprodI.lift_of] at hab
    exact hab
  | inr x =>
    letI := hR
    intro a b hab
    apply Subtype.ext
    apply (rightFunctor V F).map_injective
    change replay U V F hleft hright (baseEmbedding U V hleft hright
      (CoprodI.of (i := true) (CoprodI.of (i := x) a))) =
      replay U V F hleft hright (baseEmbedding U V hleft hright
      (CoprodI.of (i := true) (CoprodI.of (i := x) b))) at hab
    simp only [replay_base, baseReplay, CoprodI.lift_of, sideReplay] at hab
    change (CoprodI.lift (GlobalComponentReplay.vertexReplay (rightFunctor V F)))
        (CoprodI.of (M := VertexGroup V) (i := x) a) =
      (CoprodI.lift (GlobalComponentReplay.vertexReplay (rightFunctor V F)))
        (CoprodI.of (M := VertexGroup V) (i := x) b) at hab
    rw [CoprodI.lift_of, CoprodI.lift_of] at hab
    exact hab

include hleft hright hEdges in
theorem functor_kernel_free
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (hL : (leftFunctor U F).Faithful) (hR : (rightFunctor V F).Faithful) (b : X) :
    IsFreeGroup (F.mapEnd (FundamentalGroupoid.mk b)).ker := by
  letI := replay_kernel_free U V hleft hright F hL hR
  apply FreeKernelTransport.of_injective_detector
    (detectorHom U V hleft hright hU hV hc b) (F.mapEnd (FundamentalGroupoid.mk b))
    (replay U V F hleft hright)
    (GlobalHNNFaithful.detectorHom_injective U V hleft hright hc hU hV b)
  intro x hx
  have ht := eq_of_heq (Functor.hcongr_hom
    (GlobalHNNFaithful.replay_detectorFunctor U V hleft hright F hc hU hV) x)
  change (F.map x : K) = 1 at hx
  change replay U V F hleft hright (detectorHom U V hleft hright hU hV hc b x) =
    (ambientWeight U V F hc (FundamentalGroupoid.mk b))⁻¹ *
      (F.map x : K) *
      ambientWeight U V F hc (FundamentalGroupoid.mk b) at ht
  rw [ht, hx, mul_one, inv_mul_cancel]

end FunctorReplay
end TrivialEdges

theorem map_kernel_free {Y : Type v} [TopologicalSpace Y] (f : C(X, Y))
    (hU : IsOpen U) (hV : IsOpen V) (hc : U ∪ V = univ)
    (hO : ∀ z : ↑(U ∩ V), Subsingleton (FundamentalGroup ↑(U ∩ V) z))
    (hL : ∀ z : U, Injective (FundamentalGroup.map (f.comp (subsetToAmbient U)) z))
    (hR : ∀ z : V, Injective (FundamentalGroup.map (f.comp (subsetToAmbient V)) z))
    (b : X) : IsFreeGroup (FundamentalGroup.map f b).ker := by
  let hl : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToLeft U V) z) :=
    fun z _ _ _ => (hO z).elim _ _
  let hr : ∀ z : ↑(U ∩ V), Injective (FundamentalGroup.map (interToRight U V) z) :=
    fun z _ _ _ => (hO z).elim _ _
  letI : ∀ e : Edge U V, Subsingleton (EdgeGroup U V e) := fun e => ⟨by
    intro x y
    apply Subtype.ext
    exact (hO e.1.as).elim x.val y.val⟩
  let F := FundamentalGroupoid.map f ⋙ FaithfulComponentRepresentation.representation Y
  letI : (FaithfulComponentRepresentation.representation Y).Faithful :=
    FaithfulComponentRepresentation.representation_faithful Y
  have hLF : (leftFunctor U F).Faithful := by
    letI : (FundamentalGroupoid.map (f.comp (subsetToAmbient U))).Faithful :=
      (FaithfulFundamentalGroupoid.faithful_map_iff _).mpr hL
    have he : leftFunctor U F = FundamentalGroupoid.map (f.comp (subsetToAmbient U)) ⋙
        FaithfulComponentRepresentation.representation Y := by
      rw [FundamentalGroupoid.map_comp]
      rfl
    rw [he]
    infer_instance
  have hRF : (rightFunctor V F).Faithful := by
    letI : (FundamentalGroupoid.map (f.comp (subsetToAmbient V))).Faithful :=
      (FaithfulFundamentalGroupoid.faithful_map_iff _).mpr hR
    have he : rightFunctor V F = FundamentalGroupoid.map (f.comp (subsetToAmbient V)) ⋙
        FaithfulComponentRepresentation.representation Y := by
      rw [FundamentalGroupoid.map_comp]
      rfl
    rw [he]
    infer_instance
  letI := functor_kernel_free U V hl hr F hU hV hc hLF hRF b
  apply FreeKernelTransport.of_injective_detector (MonoidHom.id (FundamentalGroup X b))
    (FundamentalGroup.map f b) (F.mapEnd (FundamentalGroupoid.mk b)) Function.injective_id
  intro x hx
  change (FaithfulComponentRepresentation.representation Y).mapEnd
    (FundamentalGroupoid.mk (f b)) (FundamentalGroup.map f b x) = 1
  rw [hx, map_one]

end RauzyN4.OpenCoverFreeKernel
