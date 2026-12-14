import LiuLiuMath.CRC.RecognizableCRC

/-! # A bounded universal factor yields a finite minimum on any conjugate flow -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set
variable {X Y G : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [UniformSpace G] [CompactSpace G] [T2Space G] {u : Flow ℝ X} {v : Flow ℝ Y}
  {b : Flow ℝ G} {g : Y → G}

omit [CompactSpace G] [T2Space G] in
theorem IsMaximalEquicontinuous.pull (h : IsMaximalEquicontinuous v b g)
    (e : X ≃ₜ Y) (he : ∀ t x, e (u t x) = v t (e x)) :
    IsMaximalEquicontinuous u b (g ∘ e) := by
  have a : Flow.IsSemiconjugacy (g ∘ e) u b :=
    ⟨h.1.cont.comp e.continuous,h.1.surj.comp e.surjective,fun t x =>
      (congrArg g (he t x)).trans (h.1.semiconj t (e x))⟩
  have ei : Flow.IsSemiconjugacy e.symm v u := by
    refine ⟨e.symm.continuous,e.symm.surjective,?_⟩
    intro t y
    apply e.injective
    rw [e.apply_symm_apply,he,e.apply_symm_apply]
  refine ⟨a,h.2.1,?_⟩
  intro Z _ _ _ d p hp hd
  have q : Flow.IsSemiconjugacy (p ∘ e.symm) v d :=
    ⟨hp.cont.comp ei.cont,hp.surj.comp ei.surj,fun t y =>
      (congrArg p (ei.semiconj t y)).trans (hp.semiconj t (e.symm y))⟩
  obtain ⟨k,⟨hk,hk'⟩,_⟩ := h.2.2 Z d _ q hd
  have eq (x) : k ((g ∘ e) x) = p x := by simpa using hk' (e x)
  refine ⟨k,⟨hk,eq⟩,?_⟩
  intro k' hk''
  funext z
  obtain ⟨x,rfl⟩ := a.surj z
  exact (hk''.2 x).trans (eq x).symm

theorem IsMaximalEquicontinuous.bounded_rank [Nonempty Y]
    (h : IsMaximalEquicontinuous v b g) (e : X ≃ₜ Y)
    (he : ∀ t x, e (u t x) = v t (e x)) {N : ℕ}
    (bd : ∀ z, ENat.card {y // g y = z} ≤ (N:ℕ∞)) :
    ∃ c : ℕ, HasMaximalRank u c := by
  let r (z) := Nat.card {x // (g ∘ e) x = z}
  have eq (z : G) : ENat.card {x // (g ∘ e) x = z} = (r z:ℕ∞) := by
    let E : {x // (g ∘ e) x = z} ≃ {y // g y = z} :=
      Equiv.subtypeEquiv e.toEquiv (fun _ => Iff.rfl)
    have : Finite {x // (g ∘ e) x = z} :=
      ENat.card_lt_top.mp ((ENat.card_congr E).trans_le (bd z) |>.trans_lt (by simp))
    exact ENat.card_eq_coe_natCard _
  let : Nonempty G := ⟨g (Classical.arbitrary Y)⟩
  let c := sInf (range r)
  obtain ⟨z,hz⟩ := Nat.sInf_mem (range_nonempty r)
  refine ⟨c,G,inferInstance,inferInstance,inferInstance,b,g ∘ e,h.pull e he,⟨z,?_⟩,?_⟩
  · exact (eq z).trans (congrArg Nat.cast hz)
  · rintro _ ⟨a,rfl⟩
    exact (Nat.cast_le.mpr (Nat.sInf_le (mem_range_self a))).trans_eq (eq a).symm

end LiuLiuMath.CRC
