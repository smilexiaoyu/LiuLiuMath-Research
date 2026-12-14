import LiuLiuMath.CRC.NineMEFFibres
import LiuLiuMath.CRC.NineMEFUniversal

/-! # Minimum class size for the intrinsic equicontinuous relation -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Filter Topology

/-- Equality of all real observables with equicontinuous translates. -/
def EquiRel {I Y : Type*} [TopologicalSpace Y] (R : I → Y → Y) (x y : Y) : Prop :=
  ∀ f : Y → ℝ, Continuous f → Equicontinuous (fun t z => f (R t z)) → f x = f y

/-- The minimum cardinal among classes, accounting also for infinite classes. -/
def MinSize {Y : Type*} (r : Y → Y → Prop) (c : ℕ) : Prop :=
  (∀ x, Nonempty (Fin c ↪ {y // r x y})) ∧ ∃ x, Nonempty ({y // r x y} ≃ Fin c)

namespace Nine
variable {A : Type*} [TopologicalSpace A] [DiscreteTopology A] [Finite A]
  {σ : A → List A} {q : ℕ} (D : Tower σ q)
local instance prefMetric : MetricSpace (Addr q) := PiNat.metricSpace (E := fun _ => Fin q)

theorem Tower.intrinsic (hp : Positive σ) (hr : Repeat σ) (x y : X σ) :
    EquiRel shift x y ↔ D.addr x = D.addr y := by
  refine ⟨fun h => ?_,fun h f _ he => D.collapse hp hr f he h⟩
  let f := fun z => dist (D.addr z) (D.addr y)
  have hf : Continuous f := D.cont.dist continuous_const
  have eq : Equicontinuous (fun t z => f (shift t z)) := by
    intro z
    apply Metric.equicontinuousAt_iff_right.mpr
    intro ε he
    filter_upwards [D.cont.continuousAt.eventually (Metric.ball_mem_nhds (D.addr z) he)]
      with w hw t
    apply lt_of_le_of_lt (dist_dist_dist_le_left _ _ _)
    rw [← D.equiv, ← D.equiv, (D.rotate_isometry t).dist_eq,dist_comm]
    exact hw
  have e := h f hf eq
  simpa [f] using e

omit [DiscreteTopology A] [Finite A] in
include D in
theorem Tower.no_period (x : X σ) {t : ℤ} (ht : shift t x = x) : t = 0 := by
  let n := t.natAbs
  have h := D.step t x n
  rw [ht] at h
  have e := Int.emod_add_mul_ediv (↑(pos (D.addr x) n) + t) (↑(q^n : ℕ))
  rw [← h] at e
  have dv : ((q^n : ℕ) : ℤ) ∣ t := ⟨_,show t = (↑(q^n : ℕ) : ℤ) *
    ((↑(pos (D.addr x) n) + t) / ↑(q^n : ℕ)) by omega⟩
  by_contra ne
  have hd := Int.natAbs_dvd_natAbs.mpr dv
  have h' := Nat.le_of_dvd (Int.natAbs_pos.mpr ne) hd
  rw [Int.natAbs_natCast] at h'
  exact (Nat.lt_pow_self D.large (n := n)).not_ge h'

variable {T V : Type*} [TopologicalSpace T] [TopologicalSpace V]
  [Finite T] [DiscreteTopology T] [Fintype V] [DiscreteTopology V]
  {τ : T → List T} {ψ : T × V → List (T × V)}
  {B : Tower τ q} {W : Tower ψ q}

theorem Extension.minimum (E : Extension B W) (hp : Positive ψ) (hr : Repeat ψ) :
    MinSize (EquiRel (shift (σ := ψ))) (Fintype.card V) := by
  have cl (x : X ψ) : {y // EquiRel shift x y} ≃ Fibre W (W.addr x) :=
    Equiv.subtypeEquivRight (fun y => (W.intrinsic hp hr x y).trans eq_comm)
  constructor
  · intro x
    obtain ⟨f,h⟩ := E.distal_family hp (W.addr x)
    have hin : Function.Injective f := by
      intro i j hij
      by_contra hn
      apply h i j hn
      rw [hij]
      exact fun _ => ⟨0,fun _ _ => rfl⟩
    exact ⟨((Fintype.equivFin V).symm.toEmbedding.trans
      (Function.Embedding.mk f hin)).trans (cl x).symm.toEmbedding⟩
  · let : Nonempty (Addr q) := ⟨fun _ => ⟨0, Nat.zero_lt_of_lt W.large⟩⟩
    obtain ⟨a,ha⟩ := (generic W.large).2.nonempty
    obtain ⟨x,hx⟩ := W.onto a
    have hgood : Good (W.addr x) := hx.symm ▸ (show Good a from ha)
    exact ⟨x,⟨((cl x).trans (Equiv.ofBijective _ (E.state_bijective hp hgood))).trans
      (Fintype.equivFin V)⟩⟩
end Nine
end LiuLiuMath.CRC
