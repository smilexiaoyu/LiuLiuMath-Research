import Mathlib.RingTheory.Finiteness.Prod
import LiuLiuMath.CRC.Lattice

/-!
# Removing the auxiliary ambient module

We construct a finite ambient module by adjoining the generators one at a
time. Only scalar cancellation in the truncated coefficient ring is needed.
-/

set_option autoImplicit false
namespace LiuLiuMath.CRC

universe u v

variable {R : Type u} {N : Type v} [CommRing R] [AddCommGroup N] [Module R N]

/-- No integer torsion in any of the truncated coefficient modules. -/
def JetClean (I : Ideal R) (P : Type*) [AddCommGroup P] [Module R P] : Prop :=
  ∀ (m k : ℕ) (x : P), 0 < k →
    (k : R) • x ∈ I ^ m • (⊤ : Submodule R P) → x ∈ I ^ m • (⊤ : Submodule R P)

theorem map_depth {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (f : P →ₗ[R] Q) {I : Ideal R} {x : P} (hx : x ∈ I • (⊤ : Submodule R P)) :
    f x ∈ I • (⊤ : Submodule R Q) := by
  have hm : Submodule.map f (I • (⊤ : Submodule R P)) ≤ I • (⊤ : Submodule R Q) := by
    rw [Submodule.map_smul'']
    exact Submodule.smul_mono le_rfl le_top
  exact hm (Submodule.mem_map.mpr ⟨_, hx, rfl⟩)

theorem JetClean.prod {P Q : Type*} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    {I : Ideal R} (hp : JetClean I P) (hq : JetClean I Q) : JetClean I (P × Q) := by
  rintro m k ⟨x,y⟩ hk h
  have hx := hp m k x hk (map_depth (LinearMap.fst R P Q) h)
  have hy := hq m k y hk (map_depth (LinearMap.snd R P Q) h)
  have ht := Submodule.add_mem _ (map_depth (LinearMap.inl R P Q) hx)
    (map_depth (LinearMap.inr R P Q) hy)
  simpa using ht

def EmbeddableAt (I : Ideal R) (U : Submodule R N) : Prop :=
  ∃ (P : Type u) (_ : AddCommGroup P) (_ : Module R P) (_ : Module.Finite R P),
    JetClean I P ∧ ∃ f : U →ₗ[R] P, Function.Injective f

theorem embed_span {I : Ideal R} (hc : JetClean I R)
    (ht : ∀ a : R, a ≠ 0 → Function.Injective (fun x : N => a • x)) (s : Finset N) :
    EmbeddableAt I (Submodule.span R (s : Set N)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Submodule.span_empty]
    exact ⟨R, inferInstance, inferInstance, inferInstance, hc, 0,
      fun _ _ _ => Subsingleton.elim _ _⟩
  | @insert x s _ ih =>
    rw [Finset.coe_insert]
    let U := Submodule.span R (s : Set N)
    let V := Submodule.span R (insert x (s : Set N))
    obtain ⟨P, g, m, fin, clean, f, hf⟩ := ih
    by_cases h : ∃ a : R, a ≠ 0 ∧ a • x ∈ U
    · obtain ⟨a, ha, hx⟩ := h
      have hmul : ∀ z : V, a • (z : N) ∈ U := by
        intro z
        obtain ⟨b, y, hy, he⟩ := Submodule.mem_span_insert.mp z.property
        rw [he, smul_add, smul_comm a b]
        exact U.add_mem (U.smul_mem b hx) (U.smul_mem a hy)
      let j : V →ₗ[R] U := (a • V.subtype).codRestrict U hmul
      refine ⟨P, g, m, fin, clean, f.comp j, ?_⟩
      intro y z he
      exact Subtype.ext (ht a ha (congrArg Subtype.val (hf he)))
    · let p := (LinearMap.toSpanSingleton R N x).coprod U.subtype
      have hp : ∀ z : R × U, p z ∈ V := by
        intro z
        exact Submodule.mem_span_insert.mpr ⟨z.1, z.2, z.2.property, rfl⟩
      let q : R × U →ₗ[R] V := p.codRestrict V hp
      have hq : Function.Bijective q := by
        constructor
        · apply (injective_iff_map_eq_zero q).mpr
          rintro ⟨a, y⟩ he
          have e : a • x + (y : N) = 0 := congrArg Subtype.val he
          have ha : a = 0 := by
            by_contra hn
            exact h ⟨a, hn, (eq_neg_of_add_eq_zero_left e).symm ▸ U.neg_mem y.property⟩
          subst a
          rw [zero_smul, zero_add] at e
          exact Prod.ext rfl (Subtype.ext e)
        · intro z
          obtain ⟨a, y, hy, he⟩ := Submodule.mem_span_insert.mp z.property
          exact ⟨(a, ⟨y, hy⟩), Subtype.ext he.symm⟩
      let e := (LinearEquiv.ofBijective q hq).symm
      let j : R × U →ₗ[R] R × P :=
        (LinearMap.fst R R U).prod (f.comp (LinearMap.snd R R U))
      have hj : Function.Injective j := by
        intro y z he
        exact Prod.ext (congrArg (fun p : R × P => p.1) he) (hf (congrArg (fun p : R × P => p.2) he))
      exact ⟨R × P, inferInstance, inferInstance, inferInstance, hc.prod clean,
        j.comp e.toLinearMap, hj.comp e.injective⟩

theorem Lattice.divisibility [IsNoetherianRing R] [Module.Finite R N]
    {L : Type*} [AddCommGroup L] {D : ChainData R N} {W : Ray D} {norm s : ℕ}
    (G : Lattice W L norm s)
    (hc : ∀ (m k : ℕ) (x : R), 0 < k → (k : R) * x ∈ D.I ^ m → x ∈ D.I ^ m)
    (ht : ∀ a : R, a ≠ 0 → Function.Injective (fun x : N => a • x)) :
    ∃ k : ℕ, D.c ∣ norm ^ k := by
  have clean : JetClean D.I R := by
    intro m k x hk hx
    rw [Ideal.smul_eq_mul, Ideal.mul_top] at hx ⊢
    exact hc m k x hk hx
  obtain ⟨s₀, hs⟩ := (Module.Finite.fg_top (R := R) (M := N))
  have hb := embed_span clean ht s₀
  rw [hs] at hb
  obtain ⟨P, g, m, fin, hp, j, hj⟩ := hb
  let e : N ≃ₗ[R] (⊤ : Submodule R N) := Submodule.topEquiv.symm
  let J : Ray.Ambient D P := ⟨j.comp e.toLinearMap, hj.comp e.injective, hp⟩
  exact G.rank_dvd_norm_pow J

end LiuLiuMath.CRC
