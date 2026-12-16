import RauzyN4.AnnularTwoComponentMap

/-!
The actual nonseparating-cut fundamental-group descent.

A continuous map of two actual open covers with two overlap components
which induces a whole-space isomorphism and component isomorphisms
induces an isomorphism on the cut-side piece.  The right-hand piece is
identified with either overlap component, as in a genuine annulus
collar.  Target edge injectivity, actual van Kampen, and actual HNN
normal forms pay source edge injectivity and cut-side surjectivity.
-/

noncomputable section
open Set Topology Classical CategoryTheory
open DifferentialGeometry.Topology DifferentialGeometry.Topology.VanKampen

namespace RauzyN4.AnnularTwoComponentCover
namespace CoverMap

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  (D : Data X) (E : Data Y) (f : C(X, Y))
  (hfU : MapsTo f D.U E.U) (hfV : MapsTo f D.V E.V)
  (hfC : ∀ i, MapsTo f (D.component i) (E.component i))
  (pU : Path (D.pointU false) (D.pointU true))
  (pV : Path (D.pointV false) (D.pointV true))

/-- Injectivity of the source edge maps follows from actual naturality,
target edge injectivity, and component injectivity. -/
theorem source_left_injective
    (hL : ∀ i, Function.Injective ((targetData D E f hfC).leftEdgeMap
      (leftPath D E f hfU hfC pU) i))
    (hC : ∀ i, Function.Injective (componentMap D E f hfC i)) :
    ∀ i, Function.Injective (D.leftEdgeMap pU i) := by
  intro i a b hab
  apply hC i
  apply hL i
  have ha := DFunLike.congr_fun (left_edge_naturality D E f hfU hfC pU i) a
  have hb := DFunLike.congr_fun (left_edge_naturality D E f hfU hfC pU i) b
  simp only [MonoidHom.comp_apply] at ha hb
  exact ha.symm.trans ((congrArg (leftMap D E f hfU hfC) hab).trans hb)

/-- Every element of either target edge image is carried by the actual
cut-piece map, using only surjectivity of its corresponding component map. -/
theorem target_edge_range
    (hC : ∀ i, Function.Surjective (componentMap D E f hfC i)) (i : Bool) :
    ((targetData D E f hfC).leftEdgeMap (leftPath D E f hfU hfC pU) i).range ≤
      (leftMap D E f hfU hfC).range := by
  intro a ha
  obtain ⟨g, rfl⟩ := MonoidHom.mem_range.mp ha
  obtain ⟨c, hc⟩ := hC i g
  refine MonoidHom.mem_range.mpr ⟨D.leftEdgeMap pU i c, ?_⟩
  have h := DFunLike.congr_fun (left_edge_naturality D E f hfU hfC pU i) c
  change leftMap D E f hfU hfC (D.leftEdgeMap pU i c) =
    (targetData D E f hfC).leftEdgeMap (leftPath D E f hfU hfC pU) i
      (componentMap D E f hfC i c) at h
  rwa [hc] at h

variable
  (hLX : ∀ i, Function.Injective (D.leftEdgeMap pU i))
  (hRX : ∀ i, Function.Bijective (D.rightEdgeMap pV i))
  (hLY : ∀ i, Function.Injective ((targetData D E f hfC).leftEdgeMap
    (leftPath D E f hfU hfC pU) i))
  (hRY : ∀ i, Function.Bijective ((targetData D E f hfC).rightEdgeMap
    (rightPath D E f hfV hfC pV) i))

/-- The relation for the induced HNN map is obtained from the actual
whole-space map and actual stable-path naturality.  No abstract
commutation of associated subgroup equivalences is assumed. -/
theorem hnn_relation (a : (D.leftEdgeMap pU false).range) :
    (HNNExtension.t : TopologicalHNN.Model (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY) *
        HNNExtension.of (leftMap D E f hfU hfC a) =
      HNNExtension.of (leftMap D E f hfU hfC
        (TopologicalHNN.associatedEquiv D pU pV hLX hRX a)) * HNNExtension.t := by
  apply (TopologicalHNN.equivalence (targetData D E f hfC)
    (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY).injective
  change TopologicalHNN.toAmbient (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY
      (HNNExtension.t * HNNExtension.of (leftMap D E f hfU hfC a)) =
    TopologicalHNN.toAmbient (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY
      (HNNExtension.of (leftMap D E f hfU hfC
        (TopologicalHNN.associatedEquiv D pU pV hLX hRX a)) * HNNExtension.t)
  rw [map_mul, map_mul, TopologicalHNN.toAmbient_t,
    TopologicalHNN.toAmbient_of, TopologicalHNN.toAmbient_of]
  rw [← stable_naturality D E f hfU hfV hfC pU pV]
  have ha := DFunLike.congr_fun (left_ambient_naturality D E f hfU hfC) a.val
  have hb := DFunLike.congr_fun (left_ambient_naturality D E f hfU hfC)
    (TopologicalHNN.associatedEquiv D pU pV hLX hRX a).val
  simp only [MonoidHom.comp_apply] at ha hb
  rw [ha, hb]
  rw [← map_mul, ← map_mul, TopologicalHNN.ambient_hnn_relation D pU pV hLX hRX a]

/-- The actual comparison of the two internally constructed HNN models. -/
def hnnMap : TopologicalHNN.Model D pU pV hLX hRX →*
    TopologicalHNN.Model (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY :=
  AnnularHNNDescent.inducedMap
    (TopologicalHNN.associatedEquiv (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY)
    (TopologicalHNN.associatedEquiv D pU pV hLX hRX)
    (leftMap D E f hfU hfC) (hnn_relation D E f hfU hfV hfC pU pV hLX hRX hLY hRY)

/-- The HNN comparison is proved to represent the actual original
continuous map, on its actual base loops and actual stable loop. -/
theorem hnnMap_ambient_naturality :
    (TopologicalHNN.toAmbient (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY).comp
        (hnnMap D E f hfU hfV hfC pU pV hLX hRX hLY hRY) =
      (wholeMap D E f hfC).comp (TopologicalHNN.toAmbient D pU pV hLX hRX) := by
  apply HNNExtension.hom_ext
  · apply MonoidHom.ext
    intro g
    simp only [MonoidHom.comp_apply, hnnMap, AnnularHNNDescent.inducedMap_of,
      TopologicalHNN.toAmbient_of]
    exact DFunLike.congr_fun (left_ambient_naturality D E f hfU hfC) g
  · simp only [MonoidHom.comp_apply, hnnMap, AnnularHNNDescent.inducedMap_t,
      TopologicalHNN.toAmbient_t]
    exact (stable_naturality D E f hfU hfV hfC pU pV).symm

/-- The whole-space fundamental-group isomorphism transfers to the
actual HNN comparison by the two internally proved actual equivalences. -/
theorem bijective_hnnMap
    (hwhole : Function.Bijective (wholeMap D E f hfC)) :
    Function.Bijective (hnnMap D E f hfU hfV hfC pU pV hLX hRX hLY hRY) := by
  let eX := TopologicalHNN.equivalence D pU pV hLX hRX
  let eY := TopologicalHNN.equivalence (targetData D E f hfC)
    (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hLY hRY
  let L := hnnMap D E f hfU hfV hfC pU pV hLX hRX hLY hRY
  have hnat : ∀ a, eY (L a) = wholeMap D E f hfC (eX a) := by
    intro a
    exact DFunLike.congr_fun
      (hnnMap_ambient_naturality D E f hfU hfV hfC pU pV hLX hRX hLY hRY) a
  constructor
  · intro a b hab
    apply eX.injective
    apply hwhole.1
    rw [← hnat a, ← hnat b, hab]
  · intro b
    obtain ⟨y, hy⟩ := hwhole.2 (eY b)
    obtain ⟨a, ha⟩ := eX.surjective y
    refine ⟨a, eY.injective ?_⟩
    rw [hnat, ha, hy]

/-- Fundamental-group isomorphism descends to the actual cut-side
piece of genuine two-component covers.  Source edge injectivity and
both target edge range conditions are proved internally. -/
theorem bijective_left_map_of_actual_two_component_covers
    (hleft : ∀ i, Function.Injective ((targetData D E f hfC).leftEdgeMap
      (leftPath D E f hfU hfC pU) i))
    (hrightSource : ∀ i, Function.Bijective (D.rightEdgeMap pV i))
    (hrightTarget : ∀ i, Function.Bijective ((targetData D E f hfC).rightEdgeMap
      (rightPath D E f hfV hfC pV) i))
    (hcomponents : ∀ i, Function.Bijective (componentMap D E f hfC i))
    (hwhole : Function.Bijective (FundamentalGroup.map f (D.point false : X))) :
    Function.Bijective (leftMap D E f hfU hfC) := by
  let hsource := source_left_injective D E f hfU hfC pU hleft
    (fun i => (hcomponents i).1)
  have hinduced := bijective_hnnMap D E f hfU hfV hfC pU pV
    hsource hrightSource hleft hrightTarget hwhole
  exact AnnularHNNDescent.bijective_base_of_bijective_inducedMap
    (TopologicalHNN.associatedEquiv (targetData D E f hfC)
      (leftPath D E f hfU hfC pU) (rightPath D E f hfV hfC pV) hleft hrightTarget)
    (TopologicalHNN.associatedEquiv D pU pV hsource hrightSource)
    (leftMap D E f hfU hfC)
    (hnn_relation D E f hfU hfV hfC pU pV hsource hrightSource hleft hrightTarget)
    (target_edge_range D E f hfU hfC pU (fun i => (hcomponents i).2) false)
    (target_edge_range D E f hfU hfC pU (fun i => (hcomponents i).2) true)
    hinduced

end CoverMap
end RauzyN4.AnnularTwoComponentCover
