import LiuLiuMath.CRC.SuspensionBridge
import Mathlib.Topology.Separation.Regular

/-!
# Compactness and Hausdorff separation of the suspension

The normalized height modulo one separates different levels. Within a
level, coordinate observables separate distinct itineraries.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
local notation "I" => unitInterval

variable {X : Type*} [TopologicalSpace X] (T : X → X) (r : Roof X)

instance compact_suspension [CompactSpace X] : CompactSpace (Space T r) := by
  apply Function.Surjective.compactSpace (continuous_arc T r)
  intro p
  obtain ⟨x,t,h⟩ := arc_surjective T r p
  exact ⟨(x,t),h⟩

theorem half_open (p : Space T r) : ∃ x t, arc T r x t = p ∧ t.val < 1 := by
  obtain ⟨x,t,rfl⟩ := arc_surjective T r p
  rcases t.property.2.eq_or_lt with h|h
  · have ht : t = 1 := Subtype.ext h
    rw [ht]
    exact ⟨T x,0,(seam T r x).symm,zero_lt_one⟩
  · exact ⟨x,t,rfl,h⟩

def phase : C(Space T r,Circle) :=
  descend T r (fun p => (p.2.val : Circle))
    (circle_cont.comp (continuous_subtype_val.comp continuous_snd))
    (fun _ => AddCircle.coe_period _)

lemma phase_inj {x y : X} {s t : I} (hs : s.val < 1) (ht : t.val < 1)
    (h : phase T r (arc T r x s) = phase T r (arc T r y t)) : s = t := by
  unfold phase at h
  rw [descend_arc,descend_arc] at h
  apply Subtype.ext
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ)) (p := 1)
    ⟨s.property.1, by rwa [zero_add]⟩ ⟨t.property.1, by rwa [zero_add]⟩).mp h

variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] {σ : A → List A}

instance subshiftT2 : T2Space (Subshift σ) :=
  T2Space.of_injective_continuous (f := fun x : Subshift σ => x.val)
    (fun _ _ h => Subtype.ext h) continuous_induced_dom

instance subshiftDisconnected : TotallyDisconnectedSpace (Subshift σ) := by
  change TotallyDisconnectedSpace {x : ℤ → A // ∀ k w, Spells x k w → Legal σ w}
  infer_instance

lemma separate_symbols {x y : Subshift σ} (h : x ≠ y) :
    ∃ f : C(Subshift σ,ℝ), f x = 1 ∧ f y = 0 := by
  classical
  have hn : ¬ ∀ j, x.val j = y.val j := fun e => h (Subtype.ext (funext e))
  obtain ⟨j,hj⟩ := not_forall.mp hn
  let g : A → ℝ := fun a => if x.val j = a then 1 else 0
  exact ⟨⟨fun z => g (z.val j), (continuous_of_discreteTopology (f := g)).comp (coord j)⟩,
    by change g (x.val j) = 1; simp [g], by change g (y.val j) = 0; simp [g,hj]⟩

instance torusT2 (s : Roof (Subshift σ)) : T2Space (MappingTorus s) := by
  let D := (symbolic σ).shift
  constructor
  intro p q hpq
  obtain ⟨x,t,rfl,ht⟩ := half_open D s p
  obtain ⟨y,u,rfl,hu⟩ := half_open D s q
  by_cases h : phase D s (arc D s x t) = phase D s (arc D s y u)
  · have et := phase_inj D s ht hu h
    subst u
    have hn : x ≠ y := fun e => hpq (by rw [e])
    obtain ⟨f,hx,hy⟩ := separate_symbols hn
    by_cases h0 : t.val = 0
    · let g : Subshift σ × I → ℝ := fun z =>
        (1-z.2.val) * f z.1 + z.2.val * f (D z.1)
      have hc : Continuous g := by
        have cd : Continuous D := continuous_shift _
        unfold g
        fun_prop
      have hs (z) : g (z,1) = g (D z,0) := by simp [g]
      apply separated_by_continuous (descend D s g hc hs).continuous
      rw [descend_arc,descend_arc]
      simp [g,h0,hx,hy]
    · let g : Subshift σ × I → ℝ := fun z => z.2.val * (1-z.2.val) * f z.1
      have hc : Continuous g := by unfold g; fun_prop
      have hs (z) : g (z,1) = g (D z,0) := by simp [g]
      apply separated_by_continuous (descend D s g hc hs).continuous
      rw [descend_arc,descend_arc]
      change t.val * (1-t.val) * f x ≠ t.val * (1-t.val) * f y
      rw [hx,hy,mul_one,mul_zero]
      exact mul_ne_zero h0 (sub_ne_zero.mpr ht.ne')
  · exact separated_by_continuous (phase D s).continuous h

end LiuLiuMath.CRC.Suspension
