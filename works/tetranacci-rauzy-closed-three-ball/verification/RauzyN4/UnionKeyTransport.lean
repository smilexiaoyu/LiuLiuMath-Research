import RauzyN4.PositiveCofaceKeyConnections

/-! Full original parameter transport from a supported physical-key word
to a literal finite union graph. This does not use any geometric image lift. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.KeyWords.UnionCertificate
open Cofaces Cofaces.Shared PathWords UnionGraphs
set_option maxHeartbeats 4000000
variable (C : UnionGraphs.Certificate)

theorem mapped_word_values (q z : Z4) (w : Word) (h : PathWords.checked KeyWords.graph q z w=true)
    (hs : Supported C.raw.members w) (v u : V) (hv : C.raw.num v=q) (hu : C.raw.num u=z)
    (hcv : C.raw.stemTarget v=v) (hcu : C.raw.stemTarget u=u) (t : unitInterval) :
    ((C.path v u (w.map (fun a => (slot C a.1,a.2)))
      (by rw [← C.checked_binding]; exact checked_transport C q z w h hs v u hv hu hcv hcu)) t:R4)=
      PathWords.path KeyWords.graph q z w h t := by
  let mapped := w.map (fun a => (slot C a.1,a.2))
  have hc := checked_transport C q z w h hs v u hv hu hcv hcu
  have eqw : mapped.map (fun a => (C.raw.key a.1,a.2))=w := map_back C w hs
  have hback : PathWords.checked KeyWords.graph q z (mapped.map (fun a => (C.raw.key a.1,a.2)))=true := by rwa [eqw]
  have he : ∀ e s,KeyWords.graph.edge (C.raw.key e) s=((C.graph.edge e s):R4) := fun _ _ => rfl
  have hh := path_values_map C.graph KeyWords.graph C.raw.key Subtype.val he v u q z mapped hc hback
    (congrArg Kernel.rationalPoint hv).symm t
  have hwpath := PathWords.path_word_congr KeyWords.graph q z hback h eqw
  exact hh.symm.trans (congrArg (fun p => p t) hwpath)

end RauzyN4.Coloured.Common.KeyWords.UnionCertificate
