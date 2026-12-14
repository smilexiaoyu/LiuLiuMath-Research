import LiuLiuMath.CRC.NineMEFGeneric
import Mathlib.Data.Fintype.Card

/-! Lifting by permutations, without a hypothesis on the cardinality of any fibre. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Filter Topology

variable {T V : Type*} {σ : T → List T} {φ : T × V → List (T × V)} {q : ℕ}
  [TopologicalSpace T] [TopologicalSpace V]

/-- Synchronized §2 decompositions and the path and rule data. -/
structure Extension (B : Tower σ q) (D : Tower φ q) where
  z : T
  P : T → Equiv.Perm V
  rule : ∀ b, (φ b).map Prod.fst = σ b.1
  start : ∀ b, ∃ w, φ b = (z,b.2) :: w
  path : ∀ (x : X φ) j, (x.val (j+1)).2 = P (x.val j).1 (x.val j).2
  p : X φ → X σ
  forget : ∀ x j, (p x).val j = (x.val j).1
  sync : ∀ x, B.addr (p x) = D.addr x

variable {B : Tower σ q} {D : Tower φ q}

namespace Extension
variable (E : Extension B D)

include E in
lemma project_block (n : ℕ) (b : T × V) :
    (blockWord φ n b).map Prod.fst = blockWord σ n b.1 := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    simp only [blockWord, List.map_flatMap, ih]
    rw [← E.rule b, List.flatMap_map]

include E in
lemma initial (n : ℕ) (b : T × V) :
    ∃ c w, blockWord φ n b = (c,b.2) :: w := by
  induction n generalizing b with
  | zero => exact ⟨b.1,[],rfl⟩
  | succ n ih =>
    obtain ⟨w,hw⟩ := E.start b
    obtain ⟨c,v,hv⟩ := ih (E.z,b.2)
    exact ⟨c,v ++ w.flatMap (blockWord φ n), by simp only [blockWord,hw,List.flatMap_cons,hv,
      List.cons_append]⟩

include E in
lemma states {x y : X φ} (h : ∀ j, (x.val j).1 = (y.val j).1) (j : ℤ) :
    (x.val j).2 = (y.val j).2 ↔ (x.val 0).2 = (y.val 0).2 := by
  have step (i : ℤ) : (x.val (i+1)).2 = (y.val (i+1)).2 ↔ (x.val i).2 = (y.val i).2 := by
    rw [E.path x, E.path y, h, Equiv.apply_eq_iff_eq]
  induction j using Int.induction_on with
  | zero => rfl
  | succ i ih => exact (step _).trans ih
  | pred i ih =>
    have e := (step (-(i:ℤ)-1)).symm
    rw [sub_add_cancel] at e
    exact e.trans ih

lemma same_base {x y : X φ} (h : E.p x = E.p y) (j : ℤ) :
    (x.val j).1 = (y.val j).1 := by rw [← E.forget, ← E.forget y, h]

lemma determined {x y : X φ} (h : E.p x = E.p y) (e : (x.val 0).2 = (y.val 0).2) :
    x = y := by
  ext j
  · exact E.same_base h j
  · exact (E.states (E.same_base h) j).mpr e

/-- All state columns are permutations, proved using occurrences of actual
lifted blocks and the path recursion. -/
lemma lift_block [Finite V] (hp : Positive φ) (x : X φ) (n : ℕ) (b : T) (i : ℕ)
    (hi : i < (blockWord σ n b).length) (v : V) :
    ∃ y : X φ, Spells (E.p y).val 0 (blockWord σ n b) ∧ (y.val i).2 = v := by
  have occ (s : V) : ∃ y : X φ, Spells y.val 0 (blockWord φ n (b,s)) := by
    obtain ⟨j,_,h⟩ := D.find_copy hp x n (b,s)
    refine ⟨shift (-(pos (D.addr x) (n+1) : ℤ) + j * (q^n : ℕ)) x,?_⟩
    intro k hk
    rw [zero_add]
    exact h k hk
  choose y hy using occ
  have H (s) : Spells (E.p (y s)).val 0 (blockWord σ n b) := by
    rw [← E.project_block n (b,s)]
    intro k hk
    rw [E.forget, List.getElem_map]
    exact congrArg Prod.fst (hy s k (by simpa using hk))
  have inj (k : ℕ) (hk : k < (blockWord σ n b).length) :
      Function.Injective (fun s => ((y s).val k).2) := by
    induction k with
    | zero =>
      have h0 (s) : ((y s).val (↑(0:ℕ))).2 = s := by
        obtain ⟨c,w,e⟩ := E.initial n (b,s)
        have h := hy s
        rw [e] at h
        have he := h 0 (by simp)
        rw [zero_add] at he
        exact congrArg Prod.snd he
      exact fun s t he => (h0 s).symm.trans (he.trans (h0 t))
    | succ k ih =>
      have hk' := Nat.lt_of_succ_lt hk
      intro s t he
      have eq : ((y s).val k).1 = ((y t).val k).1 := by
        simpa only [zero_add,E.forget] using (H s k hk').trans (H t k hk').symm
      change ((y s).val (↑(k+1:ℕ))).2 = ((y t).val (↑(k+1:ℕ))).2 at he
      rw [Nat.cast_add,Nat.cast_one,E.path,E.path,eq,Equiv.apply_eq_iff_eq] at he
      exact ih hk' he
  obtain ⟨s,hs⟩ := Finite.surjective_of_injective (inj i hi) v
  exact ⟨y s,H s,hs⟩

lemma approximate [Finite V] (hp : Positive φ) (x : X φ) (y : X σ) (v : V) (r : ℕ) :
    ∃ u : X φ, Agree (E.p u) y r ∧ (u.val 0).2 = v := by
  let w := List.ofFn fun i : Fin (2*r+1) => y.val (-(r:ℤ)+i.val)
  have hw : Spells y.val (-(r:ℤ)) w := by intro i hi; simp only [w,List.getElem_ofFn]
  obtain ⟨n,b,l,t,e⟩ := y.property _ _ hw
  have hl : l.length+r < (blockWord σ n b).length := by
    simp only [e,List.length_append,w,List.length_ofFn]
    omega
  obtain ⟨u,hu,hv⟩ := E.lift_block hp x n b _ hl v
  rw [e] at hu
  have ha := center_agree (spells_part hu) hw (r := r) (by simp [w])
  simp only [zero_add,neg_add_cancel,shift_zero] at ha
  refine ⟨shift (↑(l.length+r:ℕ)) u, ?_, ?_⟩
  · intro j hj
    rw [E.forget]
    have he := ha j hj
    change (E.p u).val (l.length+r+j) = y.val j at he
    rw [E.forget] at he
    simpa only [shift,Nat.cast_add] using he
  · simpa only [shift,add_zero] using hv

variable [Finite T] [Finite V] [DiscreteTopology T] [DiscreteTopology V]

theorem lift (hp : Positive φ) (y : X σ) (v : V) :
    ∃ x : X φ, E.p x = y ∧ (x.val 0).2 = v := by
  let _ := compact_shift φ
  let _ : FirstCountableTopology (X φ) :=
    TopologicalSpace.firstCountableTopology_induced (X φ) (ℤ → T × V) Subtype.val
  obtain ⟨x,_⟩ := D.onto (B.addr y)
  choose u hu hv using E.approximate hp x y v
  obtain ⟨z,f,hf,hz⟩ := CompactSpace.tendsto_subseq u
  have hc (j : ℤ) : Continuous (fun x : X φ => x.val j) :=
    (continuous_apply j).comp continuous_subtype_val
  refine ⟨z,?_,?_⟩
  · ext j
    rw [E.forget]
    refine tendsto_nhds_unique_of_eventuallyEq
      ((hc j).fst.continuousAt.tendsto.comp hz) tendsto_const_nhds ?_
    filter_upwards [hf.tendsto_atTop.eventually (eventually_ge_atTop j.natAbs)] with k hk
    exact (E.forget (u (f k)) j).symm.trans (hu (f k) j hk)
  · exact tendsto_nhds_unique_of_eventuallyEq
      ((hc 0).snd.continuousAt.tendsto.comp hz) tendsto_const_nhds
      (Eventually.of_forall fun k => hv (f k))

end Extension
end LiuLiuMath.CRC.Nine
