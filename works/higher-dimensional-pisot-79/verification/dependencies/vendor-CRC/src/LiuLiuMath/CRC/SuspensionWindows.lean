import LiuLiuMath.CRC.TwoSided
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.Compactness.Compact

/-!
# The topology of the two-sided language

Finite windows in the sense of Coding.locals describe exactly the locally
constant functions for the subspace topology on the legal sequences.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Suspension
open Set Filter Topology
variable {A : Type*} {σ : A → List A}

def translate (x : Subshift σ) (a : ℤ) : Subshift σ :=
  ⟨fun j => x.val (j + a), by
    intro k w h
    apply x.property (k+a) w
    intro i hi
    rw [show k+a+i = k+i+a by omega]
    exact h i hi⟩

theorem iterate_val (x : Subshift σ) (n : ℕ) (j : ℤ) :
    ((symbolic σ).shift^[n] x).val j = x.val (j + n) := by
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((symbolic σ).shift^[n] x).val (j + 1) = _
    rw [ih, show j+1+n = j + (↑(n+1 : ℕ) : ℤ) by omega]

lemma spells_of_reads (x : Subshift σ) (w : List A) (h : (symbolic σ).Reads x w) :
    Spells x.val 0 w := by
  induction w generalizing x with
  | nil => intro i hi; simp at hi
  | cons a w ih =>
    obtain ⟨ha,hw⟩ := h
    intro i hi
    cases i with
    | zero =>
      rw [Nat.cast_zero, add_zero]
      exact ha
    | succ i =>
      have hi' : i < w.length := by simpa using hi
      have ht := ih _ hw i hi'
      change x.val (0 + i + 1) = w[i] at ht
      simpa only [Nat.cast_add,Nat.cast_one,add_assoc,List.getElem_cons_succ] using ht

lemma cut_spells {z : Subshift σ} {l r : List A} {p : List A × List A} {k : ℕ}
    (hr : (symbolic σ).Reads z (l ++ r)) (hp : Sees k l r p) :
    Spells ((symbolic σ).shift^[l.length] z).val (-(p.1.length : ℤ)) (p.1 ++ p.2) := by
  obtain ⟨_,_,⟨u,rfl⟩,⟨v,rfl⟩⟩ := hp
  have hr' : (symbolic σ).Reads z (u ++ ((p.1 ++ p.2) ++ v)) := by
    simpa only [List.append_assoc] using hr
  have h := ((symbolic σ).reads_append _ _ _).mp hr'
  have h' := spells_of_reads _ _ (((symbolic σ).reads_append _ _ _).mp h.2).1
  intro i hi
  have he := h' i hi
  rw [iterate_val] at he ⊢
  rw [List.length_append, show -(p.1.length : ℤ) + i + ↑(u.length + p.1.length) =
    0 + i + (u.length : ℤ) by omega]
  exact he

variable [TopologicalSpace A]

instance subshiftTopology : TopologicalSpace (Subshift σ) :=
  TopologicalSpace.induced (fun x : Subshift σ => x.val) inferInstance

lemma coord (j : ℤ) : Continuous (fun x : Subshift σ => x.val j) :=
  (continuous_apply j).comp continuous_induced_dom

theorem continuous_shift (σ : A → List A) : Continuous (symbolic σ).shift := by
  apply continuous_induced_rng.mpr
  exact continuous_pi fun j => coord (j+1)

variable [DiscreteTopology A]

theorem open_spells (a : ℤ) (w : List A) : IsOpen {x : ℤ → A | Spells x a w} := by
  have he : {x : ℤ → A | Spells x a w} =
      ⋂ i : Fin w.length, {x : ℤ → A | x (a + i.val) = w[i.val]} := by
    ext x
    exact ⟨fun h => mem_iInter.mpr fun i => h i.val i.isLt,
      fun h i hi => mem_iInter.mp h ⟨i,hi⟩⟩
  rw [he]
  refine isOpen_iInter_of_finite fun i => ?_
  change IsOpen ((fun x : ℤ → A => x (a + i.val)) ⁻¹' ({w[i.val]} : Set A))
  exact (isOpen_discrete _).preimage (continuous_apply _)

theorem closed_language (σ : A → List A) :
    IsClosed {x : ℤ → A | ∀ k w, Spells x k w → Legal σ w} := by
  rw [show {x : ℤ → A | ∀ k w, Spells x k w → Legal σ w} =
      ⋂ k, ⋂ w, {x : ℤ → A | Spells x k w → Legal σ w} by
        ext x; simp only [mem_ofPred_eq, mem_iInter]]
  refine isClosed_iInter fun k => isClosed_iInter fun w => ?_
  by_cases h : Legal σ w
  · simp [h]
  · simp only [h, imp_false]
    exact (open_spells k w).isClosed_compl

instance subshiftCompact [Finite A] : CompactSpace (Subshift σ) :=
  isCompact_iff_compactSpace.mp (closed_language σ).isCompact

theorem local_constant (f : (symbolic σ).locals) : IsLocallyConstant f.val := by
  obtain ⟨k,B,hB⟩ := f.property
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro x
  let w := List.ofFn (fun i : Fin (k+k) => x.val (-(k:ℤ) + i.val))
  have hw : w.length = k + k := List.length_ofFn
  have hx : Spells x.val (-(k:ℤ)) w := by
    intro i hi
    simp [w]
  have eval (y : Subshift σ) (hy : Spells y.val (-(k:ℤ)) w) :
      f.val y = B (w.take k, w.drop k) := by
    let z := translate y (-(k:ℤ))
    have hz : (symbolic σ).Reads z (w.take k ++ w.drop k) := by
      rw [List.take_append_drop]
      apply reads_of_spells
      intro i hi
      change y.val (0 + i + -(k:ℤ)) = _
      rw [show 0 + i + -(k:ℤ) = -(k:ℤ) + i by omega]
      exact hy i hi
    have hl : (w.take k).length = k := by rw [List.length_take,hw]; omega
    have hr : (w.drop k).length = k := by rw [List.length_drop,hw]; omega
    have he : (symbolic σ).shift^[(w.take k).length] z = y := by
      apply Subtype.ext
      funext j
      rw [iterate_val,hl]
      change y.val (j + k + -(k:ℤ)) = y.val j
      rw [show j + k + -(k:ℤ) = j by omega]
    have hh := hB z (w.take k) (w.drop k) (w.take k,w.drop k) hz
      ⟨hl.ge,hr.ge,⟨[],rfl⟩,⟨[],(List.append_nil _).symm⟩⟩
    rwa [he] at hh
  have ho : IsOpen {y : Subshift σ | Spells y.val (-(k:ℤ)) w} :=
    (open_spells _ _).preimage continuous_induced_dom
  filter_upwards [ho.mem_nhds hx] with y hy
  exact (eval y hy).trans (eval x hx).symm

end LiuLiuMath.CRC.Suspension
