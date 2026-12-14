import LiuLiuMath.CRC.PhysicalAPI
import LiuLiuMath.CRC.VMorphSymbolic
import LiuLiuMath.CRC.VMorphFlow

/-! # Physical morphisms induced by legal word morphisms -/

noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.RealSubstitution
open VMorph

/-- A morphism preserving legality and scaling lengths by `k` induces a continuous
map of physical suspensions. Every source tile gives its prescribed image word,
with its left endpoint at the scaled source time. -/
theorem physical_morphism {A B : Type}
    [TopologicalSpace A] [DiscreteTopology A] [Finite A] [Nonempty A]
    [TopologicalSpace B] [DiscreteTopology B] [Finite B] [Nonempty B]
    {R : RealSubstitution B} {S : RealSubstitution A}
    {v : Flow ℝ R.hull} {u : Flow ℝ S.hull}
    (hv : R.Physical v) (hu : S.Physical u)
    (f : B → List A) (k : ℝ) (hk : 0 < k)
    (len : ∀ i, total S.ℓ (f i) = k * R.ℓ i)
    (leg : ∀ w, Legal R.σ w → Legal S.σ (w.flatMap f)) :
    ∃ p : R.hull → S.hull, Continuous p ∧
      (∀ t x, p (v t x) = u (k*t) (p x)) ∧
      ∀ {x t i}, R.At v x t i → S.Reads (S.At u) (p x) (k*t) (f i) := by
  have hne (i : B) : 0 < (f i).length := by
    apply List.length_pos_of_ne_nil
    intro he
    have h := len i
    rw [he, total] at h
    exact (mul_pos hk (R.pos i)).ne h
  obtain ⟨g,hg,word,shift⟩ := symbolic_morphism f hne leg
  have step (x : Subshift R.σ) :
      u (k * R.ℓ (x.val 0)) (S.origin (g x)) = S.origin (g ((symbolic R.σ).shift x)) := by
    rw [← len, flow_word hu (word x), shift]
  obtain ⟨p,hp,move,base⟩ :=
    lift_physical hv ((continuous_origin S).comp hg) step
  refine ⟨p,hp,move,?_⟩
  rintro x t i ⟨z,hz,rfl⟩
  apply reads_at hu _ (word z)
  rw [← move, hz]
  exact base z

end LiuLiuMath.CRC.RealSubstitution
