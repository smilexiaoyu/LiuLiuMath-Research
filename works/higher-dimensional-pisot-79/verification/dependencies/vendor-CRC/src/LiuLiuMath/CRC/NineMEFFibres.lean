import LiuLiuMath.CRC.NineMEFLift
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Pigeonhole

/-! Exact generic coincidence rank and maximal distal families in the shift. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter

variable {T V : Type*} {σ : T → List T} {φ : T × V → List (T × V)} {q : ℕ}
  [TopologicalSpace T] [TopologicalSpace V]

abbrev Fibre {A : Type*} [TopologicalSpace A] {τ : A → List A}
    (D : Tower τ q) (a : Addr q) := {x : X τ // D.addr x = a}

/-- Symbolic proximality for the two-sided shift. -/
def Proximal (x y : X φ) := ∀ r : ℕ, ∃ t : ℤ, Agree (shift t x) (shift t y) r

namespace Extension
variable {B : Tower σ q} {D : Tower φ q} (E : Extension B D)

lemma starts : Starts σ E.z := by
  intro b
  obtain ⟨x,_⟩ := D.onto (fun _ => ⟨0,Nat.zero_lt_of_lt D.large⟩)
  let i := (x.val 0).2
  obtain ⟨v,hv⟩ := E.start (b,i)
  exact ⟨v.map Prod.fst, by rw [← E.rule (b,i),hv]; rfl⟩

lemma unique_projection {a : Addr q} (ha : Good a) (x y : Fibre D a) :
    E.p x.val = E.p y.val :=
  B.base_unique E.starts ha ((E.sync _).trans x.property) ((E.sync _).trans y.property)

include E in
theorem distal {a : Addr q} (ha : Good a) {x y : Fibre D a} (hne : x ≠ y) :
    ∀ j, x.val.val j ≠ y.val.val j := by
  intro j he
  have h := E.unique_projection ha x y
  exact hne (Subtype.ext (E.determined h ((E.states (E.same_base h) j).mp
    (congrArg Prod.snd he))))

include E in
theorem nonproximal {a : Addr q} (ha : Good a) {x y : Fibre D a} (hne : x ≠ y) :
    ¬ Proximal x.val y.val := by
  intro h
  obtain ⟨t,ht⟩ := h 0
  exact E.distal ha hne (t+0) (ht 0 (by simp))

include E in
/-- In every fibre, more indices than states force a fixed proximal pair. -/
theorem proximal_pair [Fintype V] {I : Type*} [Fintype I]
    (hi : Fintype.card V < Fintype.card I) {a : Addr q} (x : I → Fibre D a) :
    ∃ i j, i ≠ j ∧ Proximal (x i).val (x j).val := by
  let c := fun (n : ℕ) (i : I) => ((D.parent (n+1) (x i).val).val 0).2
  have H (n : ℕ) (i : I) :
      Spells (x i).val.val (-(pos a (n+1) : ℤ)) (blockWord φ n (E.z,c n i)) := by
    obtain ⟨v,hv⟩ := E.start ((D.parent (n+1) (x i).val).val 0)
    simpa only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, (x i).property, c] using
      D.subblock (D.origin (x i).val (n+1)) (u := []) (v := v)
        (c := (E.z,c n i)) hv
  have h : ∃ᶠ n in atTop, ∃ i j, i ≠ j ∧ c n i = c n j :=
    (Eventually.of_forall fun n => Fintype.exists_ne_map_eq_of_card_lt (c n) hi).frequently
  obtain ⟨i,j,hij⟩ := (show ∃ i j, ∃ᶠ n in atTop, i ≠ j ∧ c n i = c n j by
    simpa only [frequently_exists] using h)
  obtain ⟨_,hne,_⟩ := hij.exists
  refine ⟨i,j,hne,?_⟩
  intro r
  obtain ⟨n,hn,_,he⟩ := frequently_atTop.mp hij (2*r)
  have h' := H n i
  rw [he] at h'
  refine ⟨_,center_agree h' (H n j) ?_⟩
  rw [block_length D.len]
  exact lt_of_le_of_lt hn (Nat.lt_pow_self D.large)

variable [Finite T] [Finite V] [DiscreteTopology T] [DiscreteTopology V]

include E in
theorem state_bijective (hp : Positive φ) {a : Addr q} (ha : Good a) :
    Function.Bijective (fun x : Fibre D a => (x.val.val 0).2) := by
  constructor
  · intro x y he
    exact Subtype.ext (E.determined (E.unique_projection ha x y) he)
  · intro v
    obtain ⟨y,hy⟩ := B.onto a
    obtain ⟨x,hx,hv⟩ := E.lift hp y v
    exact ⟨⟨x,by rw [← E.sync, hx,hy]⟩,hv⟩

include E in
theorem fibre_card (hp : Positive φ) {a : Addr q} (ha : Good a) :
    Nat.card (Fibre D a) = Nat.card V :=
  Nat.card_congr (Equiv.ofBijective _ (E.state_bijective hp ha))

include E in
theorem generic_card (hp : Positive φ) :
    ∃ G : Set (Addr q), IsGδ G ∧ Dense G ∧ ∀ a ∈ G, Nat.card (Fibre D a) = Nat.card V :=
  ⟨_,(generic D.large).1,(generic D.large).2,fun _ ha => E.fibre_card hp ha⟩

include E in
theorem distal_family (hp : Positive φ) (a : Addr q) :
    ∃ f : V → Fibre D a, ∀ i j, i ≠ j → ¬ Proximal (f i).val (f j).val := by
  obtain ⟨y,hy⟩ := B.onto a
  choose x hx hv using E.lift hp y
  refine ⟨fun i => ⟨x i,by rw [← E.sync,hx,hy]⟩,?_⟩
  intro i j hne h
  obtain ⟨t,ht⟩ := h 0
  have he : (x i).val (t+0) = (x j).val (t+0) := ht 0 (by simp)
  have eq := (E.states (E.same_base ((hx i).trans (hx j).symm)) (t+0)).mp (congrArg Prod.snd he)
  exact hne ((hv i).symm.trans (eq.trans (hv j)))

end Extension
end LiuLiuMath.CRC.Nine
