import LiuLiuMath.CRC.Packet
import Mathlib.Order.Filter.Finite

/-!
# Taking a common power of a substitution

Lengths, observations and the action on patches all use the same power.
The rank bound is monotone. Coverage will use the original norm.
-/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC

variable {L T A : Type*} [AddCommGroup L] [AddAction L T]

def blockWord (σ : A → List A) : ℕ → A → List A
  | 0 => fun i => [i]
  | n+1 => fun i => (σ i).flatMap (blockWord σ n)

lemma pop_flat (σ : A → List A) (w : List A) :
    incidence σ (pop w) = pop (w.flatMap σ) := by
  have hadd (u v : List A) : pop (u ++ v) = pop u + pop v := by
    induction u with
    | nil => simp [pop]
    | cons a u ih => rw [List.cons_append,pop,ih,pop,add_assoc]
  induction w with
  | nil => simp [pop]
  | cons i w ih =>
    rw [pop,map_add,ih,List.flatMap_cons,hadd]
    simp [incidence,Finsupp.lift_apply]

lemma incidence_single (σ : A → List A) (i : A) (n : ℤ) :
    incidence σ (Finsupp.single i n) = n • pop (σ i) := by
  simp [incidence,Finsupp.lift_apply]

lemma incidence_succ (σ : A → List A) (n : ℕ) :
    incidence (blockWord σ (n+1)) = (incidence (blockWord σ n)).comp (incidence σ) := by
  apply Finsupp.lhom_ext
  intro i k
  rw [LinearMap.comp_apply,incidence_single,incidence_single,map_zsmul,pop_flat]
  rfl

theorem rank_mono [Finite A] (σ : A → List A) :
    Antitone (fun n => Module.finrank ℤ (incidence (blockWord σ n)).range) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [incidence_succ]
  exact Submodule.finrank_mono (LinearMap.range_comp_le_range ..)

namespace Tiles
variable (S : Tiles L T A)

lemma covariance (n : ℕ) (v : L) (t : T) :
    S.down^[n] (itHom S.B n v +ᵥ t) = v +ᵥ S.down^[n] t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [it_succ, Function.iterate_succ_apply, S.cov, ih, Function.iterate_succ_apply]

lemma length_iter (n : ℕ) (v : L) :
    S.D.len (itHom S.B n v) = S.ρ ^ n * S.D.len v := by
  induction n with
  | zero => rw [pow_zero,one_mul]; rfl
  | succ n ih => rw [it_succ,S.scale,ih,pow_succ',mul_assoc]

lemma time_iter (n : ℕ) (t : T) :
    S.ρ ^ n * S.D.time (S.down^[n] t) = S.D.time t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',pow_succ,mul_assoc,S.reduce,ih]

lemma next (n : ℕ) (x : Chain L T) :
    itHom S.F (n+1) x = S.F (itHom S.F n x) := it_succ S.F n x

lemma inflate_iter (n : ℕ) (x : Chain L T) :
    inflate (itHom S.B n) (S.down^[n]) x = itHom S.F n x := by
  induction n with
  | zero => exact Prod.ext (push_id x.1) rfl
  | succ n ih =>
    rw [S.next, ← ih]
    refine Prod.ext (push_it S.B n x.1) ?_
    funext t
    exact congrArg x.2 (Function.iterate_succ_apply S.down n t)

lemma grow_iter (n : ℕ) (x : L) (w : List A) :
    itHom S.F n (S.row x w) = S.row (itHom S.B n x) (w.flatMap (blockWord S.σ n)) := by
  induction n generalizing x w with
  | zero =>
    have h : w.flatMap (blockWord S.σ 0) = w := by
      induction w with
      | nil => rfl
      | cons a w ih => rw [List.flatMap_cons,ih]; rfl
    rw [h]
    rfl
  | succ n ih =>
    change itHom S.F n (S.F (S.row x w)) = _
    rw [S.grow_row,ih,List.flatMap_assoc]
    rfl

lemma block_tile (n : ℕ) (i : A) :
    inflate (itHom S.B n) (S.down^[n]) (S.edge i) =
      word S.ℓ S.edge (blockWord S.σ n i) := by
  have h := S.grow_iter n 0 [i]
  rw [S.inflate_iter]
  simpa only [row,X_zero,one_smul,word,smul_zero,add_zero,map_zero,
    List.flatMap_cons,List.flatMap_nil,List.append_nil] using h

def block (n : ℕ) : Tiles L T A where
  D := S.D
  B := itHom S.B n
  ρ := S.ρ ^ n
  positive := pow_pos S.positive _
  scale := S.length_iter n
  down := S.down^[n]
  cov := S.covariance n
  reduce := S.time_iter n
  ℓ := S.ℓ
  gen := S.gen
  pos := S.pos
  σ := blockWord S.σ n
  lengths i := by
    have h := congrArg Prod.fst (S.block_tile n i)
    change push (itHom S.B n) (1-X (S.ℓ i)) =
      (word S.ℓ (tile S.ℓ S.label) (blockWord S.σ n i)).1 at h
    rw [map_sub,map_one,push_X,word_boundary] at h
    exact X_injective (sub_right_injective h.symm)
  label := S.label
  support := S.support
  refineTile i := congrArg Prod.snd (S.block_tile n i)

lemma persists (x : Chain L T) (hx : x ∈ S.E) : S.F x ∈ S.E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [S.grow_edge]
    exact word_mem _ _ (fun j => Submodule.subset_span (Set.mem_range_self j)) _
  | zero => rw [map_zero]; exact S.E.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.E.add_mem hx hy
  | smul a x _ hx => rw [F, inflate_smul _ _ S.cov]; exact S.E.smul_mem _ hx

lemma steady (x : Chain L T) (h : S.F x - x ∈ S.E) (n : ℕ) :
    itHom S.F n x - x ∈ S.E := by
  induction n with
  | zero => change x-x ∈ S.E; rw [sub_self]; exact S.E.zero_mem
  | succ n ih =>
    have ha := S.persists _ ih
    rw [map_sub] at ha
    have hh := S.E.add_mem ha h
    rw [sub_add_sub_cancel] at hh
    rwa [S.next]

end Tiles
end LiuLiuMath.CRC
