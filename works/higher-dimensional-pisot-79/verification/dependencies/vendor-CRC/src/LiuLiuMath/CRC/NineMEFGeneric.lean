import LiuLiuMath.CRC.NineMEFUniversal
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.GDelta.Basic

/-! Generic addresses and the base coincidence argument of Nine §4. -/
set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC.Nine
open Set Filter Topology

variable {q : ℕ} {T : Type*} {σ : T → List T}

/-- Infinitely many zero digits and infinitely many nonzero digits. -/
def Good (a : Addr q) : Prop :=
  (∀ m, ∃ n ≥ m, (a n).val = 0) ∧ (∀ m, ∃ n ≥ m, (a n).val ≠ 0)

def hit (q m : ℕ) (s : Set (Fin q)) : Set (Addr q) :=
  {a | ∃ n ≥ m, a n ∈ s}

lemma hit_open (m : ℕ) (s : Set (Fin q)) : IsOpen (hit q m s) := by
  have eq : hit q m s = ⋃ n ≥ m, (fun a : Addr q => a n) ⁻¹' s := by
    ext a
    simp [hit]
  rw [eq]
  exact isOpen_iUnion fun n => isOpen_iUnion fun _ =>
    (isOpen_discrete s).preimage (continuous_apply n)

lemma hit_dense (m : ℕ) {s : Set (Fin q)} (hs : s.Nonempty) : Dense (hit q m s) := by
  obtain ⟨d,hd⟩ := hs
  intro a
  let b (n : ℕ) := Function.update a n d
  have h : Tendsto b atTop (𝓝 a) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with n hn
    exact (Function.update_of_ne hn.ne _ _).symm
  exact mem_closure_of_tendsto h ((eventually_ge_atTop m).mono fun n hn =>
    ⟨n, hn, by simpa only [b,Function.update_self] using hd⟩)

theorem generic (hq : 1 < q) : IsGδ {a : Addr q | Good a} ∧ Dense {a : Addr q | Good a} := by
  let s := {d : Fin q | d.val = 0}
  let U := fun m => hit q m s ∩ hit q m sᶜ
  have eq : {a : Addr q | Good a} = ⋂ m, U m := by
    ext a
    simp only [Good, mem_ofPred_eq, mem_iInter, U, mem_inter_iff, hit, s, mem_compl_iff,
      forall_and]
  have ho (m) : IsOpen (U m) := (hit_open m s).inter (hit_open m sᶜ)
  have hd (m) : Dense (U m) :=
    (hit_dense m (s := s) ⟨⟨0,by omega⟩,rfl⟩).inter_of_isOpen_left
      (hit_dense m (s := sᶜ) ⟨⟨1,hq⟩,by simp [s]⟩) (hit_open m s)
  exact ⟨isGδ_iff_eq_iInter_nat.mpr ⟨U,ho,eq⟩, eq.symm ▸ dense_iInter_of_isOpen ho hd⟩

lemma Good.window {a : Addr q} (ha : Good a) (hq : 1 < q) (r : ℕ) :
    ∃ n, (a n).val = 0 ∧ r ≤ pos a n ∧ pos a n + r < q^n := by
  obtain ⟨i,hi,hz⟩ := ha.1 r
  obtain ⟨j,hj,hp⟩ := ha.2 r
  obtain ⟨n,hn,he⟩ := ha.1 (i+j+1)
  have hi' : i < q^i := Nat.lt_pow_self hq
  have hj' : j < q^j := Nat.lt_pow_self hq
  have h₁ := pos_mono a (show j+1 ≤ n by omega)
  have h₂ := room_mono a (show i+1 ≤ n by omega)
  have h₃ := Nat.mul_le_mul_left (q^j) (show 1 ≤ (a j).val by omega)
  have h₄ := Nat.mul_le_mul_left (q^i) (show 2 ≤ q from hq)
  have hi'' := pos_lt a i
  rw [Nat.mul_one] at h₃
  rw [pos] at h₁
  simp only [pos,hz,Nat.mul_zero,Nat.add_zero,pow_succ] at h₂
  exact ⟨n,he,by omega,by omega⟩

def Starts (σ : T → List T) (z : T) := ∀ b, ∃ v, σ b = z :: v

namespace Tower
variable [TopologicalSpace T] (B : Tower σ q)

lemma common_first {z : T} (hs : Starts σ z) (x : X σ) (n : ℕ) :
    Spells x.val (-(pos (B.addr x) (n+1) : ℤ)) (blockWord σ n z) := by
  obtain ⟨v,hv⟩ := hs ((B.parent (n+1) x).val 0)
  simpa only [List.length_nil,Nat.cast_zero,zero_mul,add_zero] using
    B.subblock (B.origin x (n+1)) (u := []) (v := v) (c := z) hv

lemma base_unique {z : T} (hs : Starts σ z) {a : Addr q} (ha : Good a)
    {x y : X σ} (hx : B.addr x = a) (hy : B.addr y = a) : x = y := by
  ext j
  obtain ⟨n,hz,hl,hr⟩ := ha.window B.large j.natAbs
  have H (u : X σ) (hu : B.addr u = a) :
      Spells u.val (-(pos a n : ℤ)) (blockWord σ n z) := by
    simpa only [hu, pos, hz, Nat.mul_zero, Nat.add_zero] using B.common_first hs u n
  let i := ((pos a n : ℤ) + j).toNat
  have hi : i < (blockWord σ n z).length := by rw [block_length B.len]; unfold i; omega
  have e : -(pos a n : ℤ) + i = j := by unfold i; omega
  exact e ▸ (H x hx i hi).trans (H y hy i hi).symm

theorem singleton_base {z : T} (hs : Starts σ z) {a : Addr q} (ha : Good a) :
    ∃! x, B.addr x = a := by
  obtain ⟨x,hx⟩ := B.onto a
  exact ⟨x,hx,fun _ hy => B.base_unique hs ha hy hx⟩

end Tower
end LiuLiuMath.CRC.Nine
