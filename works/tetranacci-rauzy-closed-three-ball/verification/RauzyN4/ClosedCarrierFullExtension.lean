import RauzyN4.ClosedCarrierSkeletonExtension
import RauzyN4.FiniteClosedPasting

/-! A finite closed-cover extension theorem without a nerve collapse.

The overlap skeleton is first extended by `extend_overlap_skeleton`.  Its
domain contains every source joint with at least two labels.
Each singleton source piece is then extended into its target member and the
resulting maps are pasted.  Empty source pieces are handled directly, so the
target members themselves need only be extensors when they are nonempty.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace RauzyN4.ClosedCarrier
universe u v w
set_option autoImplicit false
set_option maxHeartbeats 6000000

variable {V : Type v} [Fintype V] [DecidableEq V] [Nonempty V]
variable {Y : Type u} [MetricSpace Y]
variable {Z : Type w} [TopologicalSpace Z]

/--
Extend a map from a closed subset across a finite closed source cover while
preserving the target-member labels.

The source cover need not have a contractible nerve.  The only target input
is a Tietze extension for every nonempty target joint; `hpositive` transfers
nonempty source joints to target joints.  The returned map agrees with the
prescribed map on `A` and lands in `Q i` on `P i`.
-/
theorem extend_finite_cover
    (P : V → Set Y) (Q : V → Set Z)
    (hP : ∀ i, IsClosed (P i))
    (hcover : (⋃ i, P i) = univ)
    (hpositive : ∀ s : Finset V, (joint P s).Nonempty →
      (joint Q s).Nonempty)
    (hQext : ∀ s : Finset V, s.Nonempty →
      (joint Q s).Nonempty → TietzeExtension.{u,w} (joint Q s))
    (A : Set Y) (hA : IsClosed A) (f : C(A,Z))
    (hf : Compatible P Q A f) :
    ∃ F : C(Y,Z),
      (∀ a : A, F a.val = f a) ∧
      ∀ i y, y ∈ P i → F y ∈ Q i := by
  have proper : ∀ s : Finset V, 2 ≤ s.card →
      (joint Q s).Nonempty → TietzeExtension.{u,w} (joint Q s) := by
    intro s hs hpos
    exact hQext s (Finset.card_pos.mp (by omega)) hpos
  obtain ⟨E,hE⟩ := extend_overlap_skeleton P Q hP hpositive proper A hA f hf
  have pieces : ∀ i, ∃ q : C(P i,Q i),
      ∀ (x : P i) (hx : x.val ∈ E.domain),
        (q x).val = E.map ⟨x.val,hx⟩ := by
    intro i
    by_cases hi : (P i).Nonempty
    · have hjoint : (joint P ({i} : Finset V)).Nonempty := by
        obtain ⟨x,hx⟩ := hi
        refine ⟨x,?_⟩
        intro j hj
        simpa [Finset.mem_singleton.mp hj] using hx
      have hQjoint : (joint Q ({i} : Finset V)).Nonempty :=
        hpositive {i} hjoint
      have hsingleton : joint Q ({i} : Finset V) = Q i := by
        ext z
        simp [joint]
      have hQiExt : TietzeExtension.{u,w} (Q i) := by
        rw [← hsingleton]
        exact hQext {i} (by simp) hQjoint
      let B : Set (P i) := Subtype.val ⁻¹' E.domain
      let b : C(B,Q i) := {
        toFun x := ⟨E.map ⟨x.val.val,x.property⟩,
          E.compatible ⟨x.val.val,x.property⟩ i x.val.property⟩
        continuous_toFun := (E.map.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).subtype_mk _ }
      letI := hQiExt
      obtain ⟨q,hq⟩ := b.exists_restrict_eq
        (E.closed.preimage continuous_subtype_val)
      refine ⟨q,?_⟩
      intro x hx
      exact congrArg (fun k : C(B,Q i) => (k ⟨x,hx⟩).val) hq
    · let q : C(P i,Q i) := {
        toFun x := (hi ⟨x.val,x.property⟩).elim
        continuous_toFun := by
          apply continuous_iff_continuousAt.mpr
          intro x
          exact (hi ⟨x.val,x.property⟩).elim }
      refine ⟨q,?_⟩
      intro x hx
      exact (hi ⟨x.val,x.property⟩).elim
  choose q hq using pieces
  let maps : ∀ i, C(P i,Z) := fun i =>
    ⟨fun x => (q i x).val,continuous_subtype_val.comp (q i).continuous⟩
  have agree : ∀ i j y (hi : y∈P i) (hj : y∈P j),
      maps i ⟨y,hi⟩=maps j ⟨y,hj⟩ := by
    intro i j y hi hj
    by_cases hij : i=j
    · subst j
      rfl
    · have hcard : 2 ≤ ({i,j} : Finset V).card := by simp [hij]
      have hyE : y ∈ E.domain := hE {i,j} hcard (by
        intro k hk
        rcases Finset.mem_insert.mp hk with rfl | hk
        · exact hi
        · simpa only [Finset.mem_singleton.mp hk] using hj)
      exact (hq i ⟨y,hi⟩ hyE).trans (hq j ⟨y,hj⟩ hyE).symm
  let F := ClosedPasting.paste P hP hcover maps agree
  refine ⟨F,?_,?_⟩
  · intro a
    have hx : a.val∈⋃ i,P i := by rw [hcover];trivial
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    have hF := ClosedPasting.paste_on P hP hcover maps agree i ⟨a.val,hi⟩
    exact hF.trans ((hq i ⟨a.val,hi⟩ (E.contains a.property)).trans
      (E.agrees ⟨a.val,a.property⟩))
  · intro i y hy
    have hF := ClosedPasting.paste_on P hP hcover maps agree i ⟨y,hy⟩
    rw [hF]
    exact (q i ⟨y,hy⟩).property

end RauzyN4.ClosedCarrier
