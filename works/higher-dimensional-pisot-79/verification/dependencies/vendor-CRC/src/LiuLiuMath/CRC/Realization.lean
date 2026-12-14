import LiuLiuMath.CRC.Frame
/-!
# Realization of the descent data

For a substituted tile frame, the observation at infinity is determined
by eventual values, independently of the formal boundary coordinate.
-/
noncomputable section
set_option autoImplicit false
namespace LiuLiuMath.CRC.Frame
variable {L T A : Type*} [AddCommGroup L] [AddAction L T] (S : Frame L T A)

lemma ends_E (x : Chain L T) (hx : x ∈ S.E) : S.axis.Ends x.2 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact S.bounded i
  | zero => exact S.axis.ends_zero
  | add x y _ _ hx hy =>
    have h := S.axis.ends_add hx hy
    rw [zero_add] at h
    exact h
  | smul a x _ hx =>
    have h := S.axis.ends_smul hx a
    rw [mul_zero] at h
    exact h

lemma ends_M (x : S.M) : ∃ k, S.axis.Ends x.val.2 k := by
  obtain ⟨a, y, hy, he⟩ := Submodule.mem_span_insert.mp x.property
  rw [he]
  exact ⟨_, S.axis.ends_add (S.axis.ends_smul S.full a) (S.ends_E y hy)⟩

def tail : S.M →+ ℤ :=
  AddMonoidHom.mk' (fun x => (S.ends_M x).choose) (fun x y =>
    S.axis.unique (S.ends_M (x+y)).choose_spec (S.axis.ends_add
      (S.ends_M x).choose_spec (S.ends_M y).choose_spec))

lemma ends_tail (x : S.M) : S.axis.Ends x.val.2 (S.tail x) := (S.ends_M x).choose_spec

lemma iterate_diff (n : ℕ) : itHom S.grow n S.H - S.H ∈ S.finitePart := by
  induction n with
  | zero =>
    change S.H - S.H ∈ S.finitePart
    rw [sub_self]
    exact Submodule.zero_mem _
  | succ n ih =>
    have he : S.grow (itHom S.grow n S.H - S.H) ∈ S.finitePart :=
      S.maps_E _ ih
    have hs : S.grow S.H - S.H ∈ S.finitePart := S.step
    rw [map_sub] at he
    have ha := S.finitePart.add_mem he hs
    rw [sub_add_sub_cancel] at ha
    rwa [it_succ]

lemma regular [IsDomain (Laurent L)] (a : Laurent L) (ha : a ≠ 0) :
    Function.Injective (fun x : S.M => a • x) := by
  intro x y h
  have hz : a • (x-y) = (0 : S.M) := by rw [smul_sub]; exact sub_eq_zero.mpr h
  have h₁ : a * (x-y : S.M).val.1 = 0 :=
    congrArg (fun z : S.M => z.val.1) hz
  have h₂ : a • (x-y : S.M).val.2 = 0 :=
    congrArg (fun z : S.M => z.val.2) hz
  apply sub_eq_zero.mp
  exact Subtype.ext (Prod.ext ((mul_eq_zero.mp h₁).resolve_left ha)
    (S.axis.signal_regular a ha _ (S.ends_tail (x-y)).1 h₂))

def pres : Presentation (Laurent L) S.M L where
  eps := aug L
  E := S.finitePart
  d := S.boundary
  raw := S.H
  c := S.c
  pos := S.pos
  weight := S.weight
  generate := S.decompose
  A n := push (itHom S.B n)
  F := itHom S.grow
  start _ := rfl
  add m n x := Function.iterate_add_apply S.grow m n x
  scalar := S.powers
  aug n := aug_push _
  chain := S.boundary_powers
  tiles := Set.range S.e
  span := S.span_e
  generators := by
    have hr : S.boundary '' Set.range S.e = Set.range (fun i => 1-X (S.ℓ i)) := by
      ext x
      constructor
      · rintro ⟨_, ⟨i,rfl⟩,rfl⟩
        exact ⟨i,rfl⟩
      · rintro ⟨i,rfl⟩
        exact ⟨_,⟨i,rfl⟩,rfl⟩
    rw [hr]
    exact aug_span S.ℓ S.gen
  finite := by
    rintro _ ⟨i,rfl⟩
    exact S.maps_E _ (S.edge_mem i)
  matched := by
    rintro _ ⟨i,rfl⟩
    change Match S.finitePart (S.grow S.H) (S.grow ((1 - (1-X (S.ℓ i))) • S.H))
    rw [sub_sub_cancel]
    have h : S.grow S.H - S.grow (X (S.ℓ i) • S.H) ∈ S.finitePart := by
      rw [← map_sub]
      exact S.cut i
    exact ⟨_,h,0,S.finitePart.zero_mem,_,(sub_add_cancel ..).symm,(zero_add _).symm⟩
  slope := moment L
  derivative a b hb := by rw [moment_mul, hb, zero_smul, add_zero]
  counts := (Finsupp.lift S.M ℤ A S.e).toAddMonoidHom.comp S.C
  population := by
    rintro _ ⟨i,rfl⟩
    change S.grow (S.e i) - Finsupp.lift S.M ℤ A S.e
      (S.C (moment L (1-X (S.ℓ i)))) ∈ augmentation L • S.finitePart
    have h1 : moment L 1 = 0 := by rw [← X_zero, moment_X, neg_zero]
    rw [S.substituted, map_sub, h1, moment_X, zero_sub, neg_neg, S.counts]
    exact word_pop _ _ (fun j => show S.e j ∈ S.finitePart from S.edge_mem j) _

def orbit : Presentation.Orbit S.pres where
  X := X
  unit := X_zero
  mul := X_add
  aug := aug_X
  u := S.axis.unit
  read j := AddMonoidHom.mk' (fun x : S.M => x.val.2 (S.axis.atIndex j)) (fun _ _ => rfl)
  tail := S.tail
  scale a x := S.axis.unique (S.ends_tail _) (S.axis.ends_smul (S.ends_tail x) a)
  onRaw := S.axis.unique (S.ends_tail _) S.full
  onFinite x hx := S.axis.unique (S.ends_tail x) (S.ends_E _ hx)
  invariant n := by
    have h : S.tail (itHom S.grow n S.H - S.H) = 0 :=
      S.axis.unique (S.ends_tail _) (S.ends_E _ (S.iterate_diff n))
    rw [map_sub] at h
    exact (sub_eq_zero.mp h).trans (S.axis.unique (S.ends_tail _) S.full)
  shift k x := by
    change (X S.axis.unit • x.val.2) (S.axis.atIndex (k+1)) = x.val.2 (S.axis.atIndex k)
    rw [X_act, Axis.atIndex, add_smul, one_smul, add_comm, add_vadd, neg_vadd_vadd]
    rfl
  left x := S.axis.left (S.ends_tail x)
  right x := S.axis.right (S.ends_tail x)

/-- Divisibility from a finite substituted alphabet with concrete observations. -/
theorem divisibility [Finite A] [Module.Finite ℤ L] [Module.Free ℤ L]
    [IsDomain (Laurent L)] (norm s : ℕ)
    (cover : ∀ v : L, ∃ w, S.B w = (norm ^ s) • v) :
    ∃ k : ℕ, S.c ∣ norm ^ k := by
  let : IsNoetherianRing (Laurent L) := laurent_noetherian L
  let : Module.Finite (Laurent L) S.M :=
    Module.Finite.span_of_finite _ ((Set.finite_range S.edge).insert S.raw)
  obtain ⟨f, hf, hc⟩ := S.pres.correct
  let G : Lattice (S.orbit.ray f hf hc) L norm s :=
    { X := X
      unit := X_zero
      mul := X_add
      aug := aug_X
      mem := fun v => by change aug L (1-X v) = 0; simp
      u := S.axis.unit
      direction := rfl
      B := S.B
      intertwine := fun n v => push_X (itHom S.B n) v
      cover := cover }
  exact G.divisibility cancel_aug S.regular

end LiuLiuMath.CRC.Frame
