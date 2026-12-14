/- Adapted independently from read-only planar-three-cubic 0977629191c0d639cada9054209cd03645e5d51d. Only four-label generic tiling topology; no spectral conclusion or coincidence is an input. -/
import ADefs
import Mathlib.Algebra.Group.Subgroup.Finsupp
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Abel

/-! Finite physical supertiles, the legal language and algebraic returns.
The iteration identities and the support pullback arguments generalize
the corresponding computations in Baseline/KTilesBase and KTilesArea. -/
noncomputable section
open Set
namespace Aperiodic76

variable {r : Rule} {m i j : Label} {n k : ℕ} {u v : P} {T : Patch}

@[simp] theorem inflate_zero (r : Rule) (x : P) : inflate r 0 x = x := rfl

theorem inflate_succ (r : Rule) (n : ℕ) (x : P) :
    inflate r (n+1) x = r.A (inflate r n x) := Function.iterate_succ_apply' _ _ _

@[simp] theorem inflate_add (r : Rule) (n : ℕ) (x y : P) :
    inflate r n (x + y) = inflate r n x + inflate r n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inflate_succ, ih, map_add, inflate_succ, inflate_succ]

@[simp] theorem inflate_sub (r : Rule) (n : ℕ) (x y : P) :
    inflate r n (x - y) = inflate r n x - inflate r n y := by
  induction n with
  | zero => rfl
  | succ n ih => rw [inflate_succ, ih, map_sub, inflate_succ, inflate_succ]

@[simp] theorem inflate_zero_vec (r : Rule) (n : ℕ) : inflate r n 0 = 0 :=
  Function.iterate_fixed (map_zero r.A) _

theorem inflate_comp (r : Rule) (n k : ℕ) (x : P) :
    inflate r k (inflate r n x) = inflate r (n+k) x := by
  rw [Nat.add_comm, inflate, inflate, inflate, Function.iterate_add_apply]

theorem inflate_surjective (r : Rule) (n : ℕ) : Function.Surjective (inflate r n) :=
  r.A.surjective.iterate n

theorem inflate_injective (r : Rule) (n : ℕ) : Function.Injective (inflate r n) :=
  r.A.injective.iterate n

theorem inflate_continuous (r : Rule) (n : ℕ) : Continuous (inflate r n) :=
  r.A.continuous.iterate n

theorem Path.append (h : Path r m n i u) (g : Path r i k j v) :
    Path r m (n+k) j (inflate r k u + v) := by
  induction g with
  | root => simpa using h
  | @next k j v e _ he ih =>
    simpa only [child, inflate_succ, map_add, add_assoc] using ih.next he

theorem Path.split (h : Path r m (n+k) j v) :
    ∃ i u w, Path r m n i u ∧ Path r i k j w ∧ v = inflate r k u + w := by
  induction k generalizing j v with
  | zero => exact ⟨j,v,0,h,.root,by simp⟩
  | succ k ih =>
    cases h with
    | @next _ a x e hx he =>
      obtain ⟨i,u,w,hu,hw,rfl⟩ := ih hx
      exact ⟨i,u,child r w e,hu,hw.next he,by rw [child, map_add, child, inflate_succ, add_assoc]⟩

theorem supertile_finite (r : Rule) (m : Label) (n : ℕ) : (supertile r m n).Finite := by
  induction n with
  | zero =>
    apply (finite_singleton (m, (0 : P))).subset
    rintro ⟨i,z⟩ (h : Path r m 0 i z)
    cases h
    rfl
  | succ n ih =>
    refine (ih.biUnion (fun a _ => (r.digits a.1).finite_toSet.image
      (fun d => (d.1,child r a.2 d)))).subset ?_
    rintro ⟨i,z⟩ (h : Path r m (n+1) i z)
    cases h with
    | @next _ j x e hx he =>
      exact mem_iUnion₂.mpr ⟨(j,x),hx,⟨e,he,rfl⟩⟩

theorem L_countable (r : Rule) : (L r : Set P).Countable := by
  let U := ⋃ (m : Label) (n : ℕ), supertile r m n
  have hU : U.Countable :=
    countable_iUnion fun m => countable_iUnion fun n => (supertile_finite r m n).countable
  let D := {z : P | Return r z}
  have hD : D.Countable := by
    refine ((hU.prod hU).image (fun p => p.2.2 - p.1.2)).mono ?_
    rintro _ ⟨m,n,i,a,b,ha,hb,rfl⟩
    exact ⟨((i,a),(i,b)), ⟨mem_iUnion₂.mpr ⟨m,n,ha⟩,mem_iUnion₂.mpr ⟨m,n,hb⟩⟩,rfl⟩
  let _ : Countable D := hD.to_subtype
  refine (countable_range (fun a : D →₀ ℤ => a.sum fun z k => k • (z : P))).mono ?_
  intro x hx
  change x ∈ AddSubgroup.closure D at hx
  rw [← Subtype.range_coe (s := D)] at hx
  obtain ⟨a,ha⟩ := AddSubgroup.exists_finsupp_of_mem_closure_range _ _ hx
  exact ⟨a,ha.symm⟩

theorem Legal.pair (h : Legal r T) {a b : Tile} (ha : a ∈ T) (hb : b ∈ T) :
    ∃ m n t, Path r m n a.1 (a.2 - t) ∧ Path r m n b.1 (b.2 - t) := by
  obtain ⟨m,n,t,ht⟩ := h.language {a,b} (by simp) (insert_subset ha (singleton_subset_iff.mpr hb))
  exact ⟨m,n,t,ht a (by simp),ht b (by simp)⟩

theorem Legal.same (h : Legal r T) {a b : P} (ha : (i,a) ∈ T) (hb : (i,b) ∈ T) :
    Return r (b-a) := by
  obtain ⟨m,n,t,h₁,h₂⟩ := h.pair ha hb
  exact ⟨m,n,i,a-t,b-t,h₁,h₂,by abel⟩

theorem Return.mem {z : P} (h : Return r z) : z ∈ L r := AddSubgroup.subset_closure h

theorem Legal.shift (h : Legal r T) (t : P) : Legal r (Aperiodic76.shift t T) where
  cover x := by
    obtain ⟨⟨i,a⟩,ha,hx⟩ := h.cover (x+t)
    refine ⟨(i,a-t),by simpa [Aperiodic76.shift] using ha,?_⟩
    change x - (a-t) ∈ r.K i
    rwa [sub_sub_eq_add_sub]
  separate := by
    rintro ⟨i,a⟩ ha ⟨j,b⟩ hb x hx hy
    have hh := h.separate (i,a+t) ha (j,b+t) hb (x+t)
      (by simpa using hx) (by simpa using hy)
    simpa using hh
  language F hf hsub := by
    let g : Tile → Tile := fun d => (d.1,d.2+t)
    obtain ⟨m,n,q,hq⟩ := h.language (g '' F) (hf.image g)
      (by rintro _ ⟨d,hd,rfl⟩; exact hsub hd)
    refine ⟨m,n,q-t,fun d hd => ?_⟩
    rw [sub_sub_eq_add_sub]
    exact hq _ (mem_image_of_mem g hd)

theorem Input.some_digit (S : Input) (i : Label) : (S.digits i).Nonempty := by
  obtain ⟨x,hx⟩ := S.inside i
  obtain ⟨e,he,_⟩ := (S.equation i x).mp (interior_subset hx)
  exact ⟨e,he⟩

theorem AL (S : Input) : ∀ z ∈ L S.toRule, S.A z ∈ L S.toRule := by
  intro z hz
  change z ∈ AddSubgroup.closure {z | Return S.toRule z} at hz
  induction hz using AddSubgroup.closure_induction with
  | mem z h =>
    obtain ⟨m,n,i,a,b,ha,hb,rfl⟩ := h
    obtain ⟨e,he⟩ := S.some_digit i
    exact Return.mem ⟨m,n+1,e.1,_,_,ha.next he,hb.next he,
      by simp [child,map_sub]⟩
  | zero => rw [map_zero]; exact (L _).zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact (L _).add_mem hx hy
  | neg x _ hx => rw [map_neg]; exact (L _).neg_mem hx

theorem Input.bound (S : Input) :
    ∃ R : ℝ, 0 < R ∧ ∀ i x, x ∈ S.K i → ‖x‖ ≤ R := by
  have hc : IsCompact (⋃ i, S.K i) := isCompact_iUnion S.compact
  obtain ⟨R,hR⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  exact ⟨max 1 R, zero_lt_one.trans_le (le_max_left _ _),
    fun i x hx => (hR x (mem_iUnion.mpr ⟨i,hx⟩)).trans (le_max_right _ _)⟩

theorem Input.descendant (S : Input) (n : ℕ) {x : P} (hx : x ∈ S.K m) :
    ∃ i u, Path S.toRule m n i u ∧ inflate S.toRule n x - u ∈ S.K i := by
  induction n with
  | zero => exact ⟨m,0,.root,by simpa using hx⟩
  | succ n ih =>
    obtain ⟨i,u,hu,hy⟩ := ih
    obtain ⟨e,he,hz⟩ := (S.equation i _).mp hy
    exact ⟨e.1,_,hu.next he,by rw [inflate_succ,child,← sub_sub,← map_sub]; exact hz⟩

theorem Input.path_pull (S : Input) (h : Path S.toRule m n i u) {x : P} (hx : x ∈ S.K i) :
    ∃ y ∈ S.K m, inflate S.toRule n y = u + x := by
  induction h generalizing x with
  | root => exact ⟨x,hx,by simp⟩
  | @next n i u e _ he ih =>
    let z := S.A.symm (e.2+x)
    have hz : S.A z = e.2+x := S.A.apply_symm_apply _
    obtain ⟨y,hy,eq⟩ := ih ((S.equation i z).mpr ⟨e,he,by rw [hz,add_sub_cancel_left]; exact hx⟩)
    exact ⟨y,hy,by rw [inflate_succ,eq,map_add,hz,child,add_assoc]⟩

theorem Input.intPull (S : Input) {d : Tile} (hd : d ∈ S.digits i) {x : P}
    (hx : S.A x - d.2 ∈ interior (S.K d.1)) : x ∈ interior (S.K i) :=
  interior_maximal (t := (fun y => S.A y - d.2) ⁻¹' interior (S.K d.1))
    (fun y hy => (S.equation i y).mpr ⟨d,hd,interior_subset hy⟩)
    (isOpen_interior.preimage (S.A.continuous.sub continuous_const)) hx

theorem Input.single_sep (S : Input) {d e : Tile} (hd : d ∈ S.digits i)
    (he : e ∈ S.digits i) {x : P} (hx : x - d.2 ∈ interior (S.K d.1))
    (hy : x - e.2 ∈ S.K e.1) : d = e := by
  let U := (fun y : P => y + e.2 - d.2) ⁻¹' interior (S.K d.1)
  have ho : IsOpen U := isOpen_interior.preimage
    ((continuous_id.add continuous_const).sub continuous_const)
  rw [← S.regular] at hy
  obtain ⟨w,hw,hwe⟩ := mem_closure_iff.mp hy U ho (by simpa [U] using hx)
  exact S.disjoint i d hd e he (w+e.2) hw (by simpa using hwe)

theorem Input.levels (S : Input) (h : Path S.toRule m n i u) (g : Path S.toRule m n j v)
    {x : P} (hx : x-u ∈ interior (S.K i)) (hy : x-v ∈ S.K j) : i = j ∧ u = v := by
  induction h generalizing j v x with
  | root => cases g; exact ⟨rfl,rfl⟩
  | @next n i u d hu hd ih =>
    cases g with
    | @next _ j v e hv he =>
      let y := S.A.symm x
      have eq : S.A y = x := S.A.apply_symm_apply _
      have dec (a : P) (c : Tile) : x - child S.toRule a c = S.A (y-a) - c.2 := by
        rw [child,map_sub,eq,sub_sub]
      rw [dec] at hx hy
      obtain ⟨rfl,rfl⟩ := ih hv (S.intPull hd hx) ((S.equation j _).mpr ⟨e,he,hy⟩)
      have de := S.single_sep hd he hx hy
      subst e
      exact ⟨rfl,rfl⟩

end Aperiodic76
