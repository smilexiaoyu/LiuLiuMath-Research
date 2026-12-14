import LiuLiuMath.CRC.Words

/-!
# Chains from a substituted alphabet

The ambient product keeps track of all endpoints and all colour evaluations.
Only the span of the tiles and one complete ray is used in the descent.
-/

set_option autoImplicit false
noncomputable section
namespace LiuLiuMath.CRC
variable {L T A : Type*} [AddCommGroup L] [AddAction L T]

def itHom {V : Type*} [AddCommGroup V] (f : V →+ V) (n : ℕ) : V →+ V :=
  AddMonoidHom.mk' ((f : V → V)^[n]) (by
    intro x y
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, map_add,
        Function.iterate_succ_apply', Function.iterate_succ_apply'])

lemma it_succ {V : Type*} [AddCommGroup V] (f : V →+ V) (n : ℕ) (x : V) :
    itHom f (n+1) x = f (itHom f n x) := Function.iterate_succ_apply' f n x

lemma push_it (B : L →+ L) (n : ℕ) (a : Laurent L) :
    push (itHom B (n+1)) a = push B (push (itHom B n) a) := by
  have h : itHom B (n+1) = B.comp (itHom B n) := by ext x; exact it_succ _ _ _
  rw [h, push_comp]

structure Frame (L T A : Type*) [AddCommGroup L] [AddAction L T] where
  axis : Axis L T
  B : L →+ L
  down : T → T
  cov : ∀ (v : L) t, down (B v +ᵥ t) = v +ᵥ down t
  ℓ : A → L
  gen : AddSubgroup.closure (Set.range ℓ) = ⊤
  label : A → T → ℤ
  bounded : ∀ i, axis.Ends (label i) 0
  σ : A → List A
  lengths : ∀ i, total ℓ (σ i) = B (ℓ i)
  refineTile : ∀ i, label i ∘ down = (word ℓ (tile ℓ label) (σ i)).2
  C : L →+ (A →₀ ℤ)
  counts : ∀ i, C (ℓ i) = pop (σ i)
  raw : Chain L T
  c : ℕ
  pos : 0 < c
  weight : aug L raw.1 = c
  full : axis.Ends raw.2 1
  step : inflate B down raw - raw ∈ Submodule.span (Laurent L) (Set.range (tile ℓ label))
  cut : ∀ i, inflate B down (raw - X (ℓ i) • raw) ∈
    Submodule.span (Laurent L) (Set.range (tile ℓ label))

namespace Frame
variable (S : Frame L T A)
abbrev edge := tile S.ℓ S.label
abbrev E := Submodule.span (Laurent L) (Set.range S.edge)
abbrev M := Submodule.span (Laurent L) (insert S.raw (Set.range S.edge))
abbrev finitePart := S.E.comap S.M.subtype
abbrev F := inflate S.B S.down

theorem edge_mem (i : A) : S.edge i ∈ S.E := Submodule.subset_span (Set.mem_range_self i)
theorem le : S.E ≤ S.M := Submodule.span_mono (Set.subset_insert ..)
theorem raw_mem : S.raw ∈ S.M := Submodule.subset_span (Set.mem_insert ..)

def H : S.M := ⟨S.raw, S.raw_mem⟩
def e (i : A) : S.M := ⟨S.edge i, S.le (S.edge_mem i)⟩

lemma span_e : Submodule.span (Laurent L) (Set.range S.e) = S.finitePart := by
  apply Submodule.map_injective_of_injective S.M.subtype_injective
  have hr : S.M.subtype '' Set.range S.e = Set.range S.edge := by
    ext x
    constructor
    · rintro ⟨_, ⟨i,rfl⟩,rfl⟩
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨i,rfl⟩,rfl⟩
  rw [Submodule.map_span, hr, finitePart, Submodule.map_comap_eq, Submodule.range_subtype,
    inf_eq_right.mpr S.le]

lemma decompose (x : S.M) : ∃ y ∈ S.finitePart, ∃ a : Laurent L, x = y + a • S.H := by
  obtain ⟨a, y, hy, he⟩ := Submodule.mem_span_insert.mp x.property
  refine ⟨⟨y,S.le hy⟩, hy, a, Subtype.ext ?_⟩
  exact he.trans (add_comm ..)

lemma evolve (i : A) : S.F (S.edge i) = word S.ℓ S.edge (S.σ i) := by
  refine Prod.ext ?_ (S.refineTile i)
  change push S.B (1-X (S.ℓ i)) = (word S.ℓ (tile S.ℓ S.label) (S.σ i)).1
  rw [map_sub, map_one, push_X, word_boundary, S.lengths]

lemma maps_E (x : Chain L T) (hx : x ∈ S.E) : S.F x ∈ S.E := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    rw [S.evolve]
    exact word_mem _ _ S.edge_mem _
  | zero => rw [map_zero]; exact S.E.zero_mem
  | add x y _ _ hx hy => rw [map_add]; exact S.E.add_mem hx hy
  | smul a x _ hx => rw [F, inflate_smul _ _ S.cov]; exact S.E.smul_mem _ hx

lemma maps_M (x : Chain L T) (hx : x ∈ S.M) : S.F x ∈ S.M := by
  obtain ⟨a, y, hy, rfl⟩ := Submodule.mem_span_insert.mp hx
  have hr : S.F S.raw ∈ S.M := by
    have h := S.M.add_mem (S.le S.step) S.raw_mem
    rwa [sub_add_cancel] at h
  rw [map_add, F, inflate_smul _ _ S.cov]
  exact S.M.add_mem (S.M.smul_mem _ hr) (S.le (S.maps_E y hy))

def grow : S.M →+ S.M :=
  AddMonoidHom.mk' (fun x => ⟨S.F x.val, S.maps_M _ x.property⟩)
    (fun x y => Subtype.ext (map_add S.F x.val y.val))

lemma grow_smul (a : Laurent L) (x : S.M) :
    S.grow (a • x) = push S.B a • S.grow x :=
  Subtype.ext (inflate_smul _ _ S.cov _ _)

lemma powers (n : ℕ) (a : Laurent L) (x : S.M) :
    itHom S.grow n (a • x) = push (itHom S.B n) a • itHom S.grow n x := by
  induction n with
  | zero =>
    change a • x = push (AddMonoidHom.id L) a • x
    rw [push_id]
  | succ n ih => rw [it_succ, it_succ, ih, S.grow_smul, push_it]

def boundary : S.M →ₗ[Laurent L] Laurent L :=
  (LinearMap.fst (Laurent L) (Laurent L) (T → ℤ)).comp S.M.subtype

lemma boundary_powers (n : ℕ) (x : S.M) :
    S.boundary (itHom S.grow n x) = push (itHom S.B n) (S.boundary x) := by
  induction n with
  | zero => exact (push_id _).symm
  | succ n ih =>
    rw [it_succ, push_it, ← ih]
    rfl

lemma substituted (i : A) : S.grow (S.e i) = word S.ℓ S.e (S.σ i) := by
  apply S.M.subtype_injective
  rw [word_map]
  exact S.evolve i

end Frame
end LiuLiuMath.CRC
