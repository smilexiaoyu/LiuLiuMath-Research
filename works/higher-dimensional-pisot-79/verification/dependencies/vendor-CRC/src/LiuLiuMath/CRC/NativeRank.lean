import LiuLiuMath.CRC.UnitMEFFibres
import LiuLiuMath.CRC.ShiftRank
import LiuLiuMath.CRC.Synchronize
import LiuLiuMath.CRC.Recognize
import LiuLiuMath.CRC.EdgeCech

/-! # Coincidence rank on the physical unit suspension
The extended cardinal of a class is infinite when the class is infinite.
The same seam quotient is used for cohomology and for the real action. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
open Set Suspension

/-- Minimum cardinality of an intrinsic maximal equicontinuous class. -/
def CoincidenceRank {Y : Type*} [TopologicalSpace Y] (R : ℝ → Y → Y) (c : ℕ) : Prop :=
  IsLeast (range fun x => ENat.card (UnitMEF.Fibre R x)) (c : ℕ∞)

namespace Nine
variable {A : Type*} [TopologicalSpace A] {τ : A → List A} {q : ℕ}

abbrev Hull (τ : A → List A) := UnitMEF.Susp (shift (σ := τ))
abbrev realMove (τ : A → List A) := UnitMEF.translate (shift (σ := τ))

theorem action (τ : A → List A) : UnitMEF.IsAction (shift (σ := τ)) where
  zero := shift_zero
  add m n x := by rw [shift_shift,add_comm]
  cont := shift_continuous

theorem real_free (W : Tower τ q) (p : Hull τ) (t : ℝ) (h : realMove τ t p = p) : t = 0 := by
  let z := UnitMEF.normal (shift (σ := τ)) p
  have e := UnitMEF.normal_translate (shift (σ := τ)) t p
  rw [show UnitMEF.translate (shift (σ := τ)) t p = p from h] at e
  have a : shift ⌊z.2.val + t⌋ z.1 = z.1 := congrArg Prod.fst e.symm
  have b : Int.fract (z.2.val+t) = z.2.val := congrArg (fun v => v.2.val) e.symm
  rw [Int.fract,W.no_period _ a,Int.cast_zero,sub_zero] at b
  exact add_left_cancel (b.trans (add_zero _).symm)

theorem equivObs {x y : X τ} :
    UnitMEF.MEF shift x y ↔ EquiRel shift x y :=
  ⟨fun h f hc he => h ⟨f,hc⟩ he,fun h f he => h f f.continuous he⟩

theorem rank_suspension [Finite A] [DiscreteTopology A] {c : ℕ}
    (h : MinSize (EquiRel (shift (σ := τ))) c) :
    CoincidenceRank (realMove τ) c := by
  let := compact_shift τ
  have e (x : X τ) : UnitMEF.Fibre shift x ≃ {y // EquiRel shift x y} :=
    Equiv.subtypeEquivRight (fun _ => equivObs)
  apply (UnitMEF.minimum_fibre_iff (action τ) _).mpr
  constructor
  · obtain ⟨x,⟨u⟩⟩ := h.2
    exact ⟨x,by simp only [ENat.card_congr ((e x).trans u),ENat.card_eq_coe_fintype_card,Fintype.card_fin]⟩
  · rintro _ ⟨x,rfl⟩
    obtain ⟨u⟩ := h.1 x
    simpa only [ENat.card_eq_coe_fintype_card,Fintype.card_fin] using
      ENat.card_le_card_of_injective (u.trans (e x).symm.toEmbedding).injective

theorem unit_cech [DiscreteTopology A] [Finite A] [DecidableEq A] {V : Type*}
    (E : Edges τ q V) (D : Tower τ q) :
    Module.Finite ℚ (Cech.H (Hull τ)) ∧ Module.finrank ℚ (Cech.H (Hull τ)) = 1 := by
  have h := edgeCech E D
  have eq : (symbolic τ).shift = shift (σ := τ) 1 := by
    funext x
    apply Subtype.ext
    funext j
    exact congrArg x.val (add_comm j 1)
  unfold MappingTorus at h
  rw [eq] at h
  exact h

variable {T V : Type*} [TopologicalSpace T] [TopologicalSpace V]
  [Finite T] [DiscreteTopology T] [Fintype V] [DiscreteTopology V]
  [Nonempty T] [Nonempty V] [DecidableEq T] [DecidableEq V]
  {σ : T → List T} {φ : T × V → List (T × V)}

theorem cover_theorem (E : CoverRules σ φ q) :
    Primitive φ ∧ (∀ b, (φ b).length = q) ∧ (∀ p t, realMove φ t p = p → t = 0) ∧
    Module.Finite ℚ (Cech.H (Hull φ)) ∧ Module.finrank ℚ (Cech.H (Hull φ)) = 1 ∧
    CoincidenceRank (realMove φ) (Fintype.card V) := by
  let W := E.lifted.data.tower
  let L := E.extension E.base.tower W
  have hc := unit_cech E.lifted W
  refine ⟨⟨1,?_⟩,E.lifted.data.len,real_free W,hc.1,hc.2,?_⟩
  · intro i j
    simpa [blockWord] using E.lifted.data.pos i j
  · exact rank_suspension (L.minimum E.lifted.data.pos E.rep)

end Nine
end LiuLiuMath.CRC
