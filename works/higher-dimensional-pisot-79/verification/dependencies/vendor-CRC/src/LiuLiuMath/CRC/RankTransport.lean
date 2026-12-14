import LiuLiuMath.CRC.RescaledFlow

/-! # Transport of the minimum fibre under a flow conjugacy -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set
variable {X Y G : Type} [TopologicalSpace X] [MetricSpace Y] [CompactSpace Y]
  [MetricSpace G] [CompactSpace G] {u : Flow ℝ X} {v : Flow ℝ Y}
  {b : Flow ℝ G} {g : Y → G} {c : ℕ}

lemma emb_of_encard {U : Type} (h : (c : ℕ∞) ≤ ENat.card U) : Nonempty (Fin c ↪ U) := by
  cases finite_or_infinite U with
  | inl hu =>
    let := Fintype.ofFinite U
    rw [ENat.card_eq_coe_fintype_card] at h
    have le : c ≤ Fintype.card U := by exact_mod_cast h
    exact ⟨(Fin.castLEEmb le).trans (Fintype.equivFin U).symm.toEmbedding⟩
  | inr hu =>
    exact ⟨(Function.Embedding.mk Fin.val Fin.val_injective).trans (Infinite.natEmbedding U)⟩

lemma equiv_of_encard {U : Type} (h : ENat.card U = (c : ℕ∞)) : Nonempty (Fin c ≃ U) := by
  have hf : Finite U := ENat.card_lt_top.mp (by rw [h];simp)
  let := Fintype.ofFinite U
  rw [ENat.card_eq_coe_fintype_card] at h
  have e : Fintype.card U = c := by exact_mod_cast h
  exact ⟨(finCongr e.symm).trans (Fintype.equivFin U).symm⟩

omit [CompactSpace Y] in
theorem HasMaximalRank.transport (hr : HasMaximalRank u c)
    (hmax : IsMaximalEquicontinuous v b g)
    (e : X ≃ₜ Y) (he : ∀ t x, e (u t x) = v t (e x)) :
    RealSubstitution.Minimum (g ∘ e) c := by
  obtain ⟨Z,_,_,_,d,p,hp,⟨z,hz⟩,hl⟩ := hr
  have a : Flow.IsSemiconjugacy (g ∘ e) u b :=
    ⟨hmax.1.cont.comp e.continuous,hmax.1.surj.comp e.surjective,fun t x =>
      (congrArg g (he t x)).trans (hmax.1.semiconj t (e x))⟩
  have ei : Flow.IsSemiconjugacy e.symm v u := by
    refine ⟨e.symm.continuous,e.symm.surjective,?_⟩
    intro t y
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  obtain ⟨f,⟨_,hf⟩,_⟩ := hp.2.2 G b _ a hmax.2.1
  have d' : Flow.IsSemiconjugacy (p ∘ e.symm) v d :=
    ⟨hp.1.cont.comp ei.cont,hp.1.surj.comp ei.surj,fun t y =>
      (congrArg p (ei.semiconj t y)).trans (hp.1.semiconj t (e.symm y))⟩
  obtain ⟨k,⟨_,hk⟩,_⟩ := hmax.2.2 Z d _ d' hp.2.1
  have eq (x y : X) : p y = p x ↔ (g ∘ e) y = (g ∘ e) x := by
    constructor
    · intro h
      rw [← hf,← hf,h]
    · intro h
      have hy := hk (e y)
      have hx := hk (e x)
      simp only [Function.comp_apply,e.symm_apply_apply] at hy hx h
      rw [← hy,← hx,h]
  have card (x : X) : ENat.card {y // p y = p x} =
      ENat.card {y // (g ∘ e) y = (g ∘ e) x} :=
    ENat.card_congr (Equiv.subtypeEquivRight (eq x))
  constructor
  · intro t
    obtain ⟨x,rfl⟩ := a.surj t
    apply emb_of_encard
    rw [← card]
    exact hl (mem_range_self _)
  · obtain ⟨x,rfl⟩ := hp.1.surj z
    exact ⟨_,equiv_of_encard ((card x).symm.trans hz)⟩
end LiuLiuMath.CRC
