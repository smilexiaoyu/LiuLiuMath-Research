import RauzyN4.CoproductOrbitPresentation
import RauzyN4.GroupoidVertexTransport

/-! The stabilizer of the original point in the left factor maps onto the
full stabilizer whenever its image normally generates it.  This is the
actual action-groupoid consequence of the constructed orbit presentation. -/
noncomputable section
open CategoryTheory CategoryTheory.ActionCategory Set
open RauzyN4.CoproductActionGroupoid RauzyN4.CoproductOrbitPresentation
set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

universe u
namespace RauzyN4.CoproductOrbitNormalGeneration
variable (L R X : Type u) [Group L] [Group R] [MulAction (Monoid.Coprod L R) X]

abbrev leftObject (x : X) : LeftCategory L R X := ⟨(), x⟩
abbrev ambientObject (x : X) : ActionCategory (Monoid.Coprod L R) X := ⟨(), x⟩

def stabilizerMap (x : X) : End (leftObject L R X x) →* End (ambientObject L R X x) :=
  (leftFunctor L R X).mapEnd (leftObject L R X x)

theorem left_mapEnd_surjective_of_normalClosure
    [IsConnected (ActionCategory (Monoid.Coprod L R) X)] (x₀ : X)
    (hn : Subgroup.normalClosure (Set.range (stabilizerMap L R X x₀)) = ⊤) :
    Function.Surjective (stabilizerMap L R X x₀) := by
  classical
  letI : MulAction L X := MulAction.compHom X (Monoid.Coprod.inl : L →* Monoid.Coprod L R)
  letI : MulAction R X := MulAction.compHom X (Monoid.Coprod.inr : R →* Monoid.Coprod L R)
  let d := leftData L R X x₀
  let rL : LeftCategory L R X := d.rep (d.index x₀)
  let bL : LeftCategory L R X := leftObject L R X x₀
  let bG : ActionCategory (Monoid.Coprod L R) X := ambientObject L R X x₀
  let tL : rL ≅ bL := (Groupoid.isoEquivHom _ _).symm (OrbitActionGauge.star d x₀)
  let tG := (leftFunctor L R X).mapIso tL
  let β : End rL →* End bG :=
    tG.conj.toMonoidHom.comp ((leftFunctor L R X).mapEnd rL)
  have hβ : (stabilizerMap L R X x₀).comp tL.conj.toMonoidHom = β :=
    VertexFreeGroupoid.mapEnd_conj (leftFunctor L R X) tL
  have hsub : Set.range (stabilizerMap L R X x₀) ⊆ Set.range β := by
    rintro y ⟨a, rfl⟩
    refine ⟨tL.conj.symm a, ?_⟩
    exact (DFunLike.congr_fun hβ _).symm.trans
      (congrArg (stabilizerMap L R X x₀) (tL.conj.apply_symm_apply a))
  have hnβ : Subgroup.normalClosure (Set.range β) = ⊤ := by
    apply top_unique
    rw [← hn]
    exact Subgroup.normalClosure_mono hsub
  letI : VertexFreeGroupoid (ActionCategory (Monoid.Coprod L R) X) := presentation L R X x₀
  let i₀ : VertexFreeGroupoid.Index (ActionCategory (Monoid.Coprod L R) X) :=
    rootIndex L R X x₀
  have honto : Function.Surjective β :=
    VertexFreeGroupoid.conjugate_vertex_surjective i₀ tG hnβ
  intro y
  obtain ⟨a, ha⟩ := honto y
  exact ⟨tL.conj a, (DFunLike.congr_fun hβ a).trans ha⟩

end RauzyN4.CoproductOrbitNormalGeneration
