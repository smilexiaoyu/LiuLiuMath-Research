import RauzyN4.PlanarOriginalOrderedGateSides
import RauzyN4.PlanarOriginalBoundaryFlags

/-! In the specific four-side word, the only whole single-occurrence
edge rows at a strictly internal knot are the two adjacent rows. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalGateKnotIncidence

open PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels PlanarOriginalSideGate
open PlanarOriginalRegionalTrace PlanarOriginalGateSquare PlanarSharedEdgeSectors
open R148RegionalFourPathSupport R148RegionalWallDrawing R148PlanarRestartGeometry
open R148LiteralFrameRealization BingPhysicalColouredTileTransport
open PlanarOriginalOrderedGateSides (Ordered)
open PlanarOriginalBoundaryFlags (wholeEdge sampled)

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false

variable {d N : ℕ} {T : MeshPatch E3} {b : TargetCut T} {H : E3 → E3} {embed : MeshPlane → E3}

private theorem slot {n : ℕ} (pos : 0<n) (v : Fin (n+1) → ℝ) (inc : StrictMono v)
    (lo : v 0=0) (hi : v (Fin.last n)=1) {t : ℝ} (ht : t∈Icc (0:ℝ) 1) :
    ∃ i : Fin n, t∈Icc (v i.castSucc) (v i.succ) := by
  have run : ∀ k : Fin (n+1), t ≤ v k →
      t=v 0 ∨ ∃ i : Fin n, t∈Icc (v i.castSucc) (v i.succ) := by
    apply Fin.induction
    · intro low
      exact Or.inl (le_antisymm low (lo.symm ▸ ht.1))
    · intro i ih high
      by_cases low : t≤v i.castSucc
      · exact ih low
      · exact Or.inr ⟨i,⟨(lt_of_not_ge low).le,high⟩⟩
  rcases run (Fin.last n) (hi.symm ▸ ht.2) with z | found
  · let i : Fin n := ⟨0,pos⟩
    refine ⟨i,?_,?_⟩
    · rw [z]
      exact le_rfl
    · rw [z]
      exact inc.monotone (Fin.zero_le i.succ)
  · exact found

private theorem unit {Q : BoundaryPaths d N T b H embed} {s : SquareSide}
    (O : Ordered Q s) (i : Fin O.word.n) :
    Icc (O.word.knot i.castSucc) (O.word.knot i.succ) ⊆ Icc (0:ℝ) 1 :=
  Icc_subset_Icc (O.word.first ▸ O.word.strict.monotone (Fin.zero_le i.castSucc))
    (O.word.last ▸ O.word.strict.monotone (Fin.le_last i.succ))

theorem image_index {Q : BoundaryPaths d N T b H embed} {s : SquareSide}
    (O : Ordered Q s) (i : Fin O.word.n) :
    PlanarOriginalOrderedGateSides.arc Q s '' Icc (O.word.knot i.castSucc) (O.word.knot i.succ) =
    H '' wholeEdge d (N+36) (O.index i).val := by
  rw [O.row i]
  exact O.full i

private theorem on_side {Q : BoundaryPaths d N T b H embed} {s : SquareSide}
    (O : Ordered Q s) (i : Fin O.word.n) :
    H '' wholeEdge d (N+36) (O.index i).val ⊆ Q.frame.q '' side s := by
  rw [←image_index O i]
  exact (image_mono (unit O i)).trans ((boundaryGraph Q.frame.q Q.frame.pl).chart s).image_eq.subset

private theorem row_finite (e : R148LiteralFrameRealization.Row 1) : e.val.Finite := by
  obtain ⟨x,hx⟩ := e.property.1
  exact hx ▸ name_finite 3 x

private theorem row_three (e : R148LiteralFrameRealization.Row 1) : e.val.ncard=3 := by
  have r := e.property.2
  unfold rank at r
  omega

private theorem in_carrier (j : ℕ) (e : (regionalPatch d j T H b.c).I) :
    wholeEdge d j e.val ⊆ (A d).carrier := by
  obtain ⟨f,inc⟩ := e.property
  intro x hx
  exact (A d).faces_in j f.val ((whole_iff g (d+8+j) f.val.val (position d x)).mpr (inc.trans hx))

/-- All the boundary rows in the literal regional drawing occur as entire
intervals in the four ordered sides. A single exact-name sample suffices. -/
theorem enumerated (Q : BoundaryPaths d N T b H embed) (O : ∀ s, Ordered Q s)
    (inj : InjOn H (A d).carrier) (e : (regionalPatch d (N+36) T H b.c).I)
    (on : H '' wholeEdge d (N+36) e.val ⊆ T.rim b.c) :
    ∃ (s : SquareSide) (i : Fin (O s).word.n), (O s).index i=e := by
  let j := N+36
  obtain ⟨x,hx⟩ := sampled d j e.val
  have xe : x∈wholeEdge d j e.val := hx.symm.subset
  obtain ⟨s,hs⟩ := mem_iUnion.mp (Q.frame.boundary.subset (on (mem_image_of_mem H xe)))
  let K := boundaryGraph Q.frame.q Q.frame.pl
  obtain ⟨t,ht,eq⟩ := (K.chart s).bijOn.surjOn hs
  let W := (O s).word
  obtain ⟨i,ki⟩ := slot W.nonempty W.knot W.strict W.first W.last ht
  have hi : H x∈H '' wholeEdge d j ((O s).index i).val := (image_index (O s) i).subset ⟨t,ki,eq⟩
  obtain ⟨y,hy,ey⟩ := hi
  have same := inj (in_carrier j ((O s).index i) hy) (in_carrier j e xe) ey
  have inc : ((O s).index i).val.val ⊆ nameAt d j y := hy
  have subset : ((O s).index i).val.val⊆e.val.val :=
    inc.trans ((congrArg (nameAt d j) same).trans hx).subset
  refine ⟨s,i,Subtype.ext (Subtype.ext ?_)⟩
  exact Set.eq_of_subset_of_ncard_le subset (by rw [row_three,row_three]) (row_finite e.val)

/-- A strictly internal point of a specific square side lies on no other
side, in the chosen physical chart. -/
theorem unique_side (Q : BoundaryPaths d N T b H embed) (s t : SquareSide) {p : ℝ}
    (hp : p∈Ioo (0:ℝ) 1)
    (hit : PlanarOriginalOrderedGateSides.arc Q s p∈Q.frame.q '' side t) : s=t := by
  have pin : line s p∈side s := by
    rcases s with ⟨u,v⟩
    cases u <;> cases v <;> simp [line,side,portParam,hp.1.le,hp.2.le]
  obtain ⟨y,hy,eq⟩ := hit
  have e : y=line s p := Q.frame.pl.bijOn.injOn (side_square _ hy) (side_square _ pin) eq
  by_contra ne
  have bad := side_seams s t ne ⟨pin,e ▸ hy⟩
  rcases s with ⟨u,v⟩
  cases u <;> cases v <;> simp [line,fourCorners,portParam,hp.1.ne',hp.2.ne] at bad

/-- Complete geometric two-edge incidence at a knot. In particular any
single dart whose head or tail is this knot must have one of these two rows. -/
theorem only_adjacent (Q : BoundaryPaths d N T b H embed) (O : ∀ s, Ordered Q s)
    (inj : InjOn H (A d).carrier) (s : SquareSide) (i k : Fin (O s).word.n)
    (adj : i.val+1=k.val) (e : (regionalPatch d (N+36) T H b.c).I)
    (on : H '' wholeEdge d (N+36) e.val ⊆ T.rim b.c)
    (through : PlanarOriginalOrderedGateSides.arc Q s ((O s).word.knot i.succ) ∈
      H '' wholeEdge d (N+36) e.val) :
    e=(O s).index i ∨ e=(O s).index k := by
  let W := (O s).word
  let u := W.knot i.succ
  have a0 : (0 : Fin (W.n+1)) < i.succ := by
    change (0 : ℕ) < i.val+1
    omega
  have a1 : i.succ < Fin.last W.n := by
    change i.val+1 < W.n
    rw [adj]
    exact k.isLt
  have up : u∈Ioo (0:ℝ) 1 :=
    ⟨W.first ▸ W.strict a0,W.last ▸ W.strict a1⟩
  obtain ⟨t,l,el⟩ := enumerated Q O inj e on
  have qmem := (on_side (O t) l) (el.symm ▸ through)
  have ts := unique_side Q s t up qmem
  subst t
  obtain ⟨z,hz,eq⟩ := (image_index (O s) l).symm.subset (el.symm ▸ through)
  have zu : z=u := ((boundaryGraph Q.frame.q Q.frame.pl).chart s).bijOn.injOn
    (unit (O s) l hz) (Ioo_subset_Icc_self up) eq
  change z = W.knot i.succ at zu
  rw [zu] at hz
  have bounds : l.castSucc≤ i.succ ∧ i.succ≤l.succ :=
    ⟨W.strict.le_iff_le.mp hz.1,W.strict.le_iff_le.mp hz.2⟩
  have cats : l=i ∨ l=k := by
    have lo : l.val≤ i.val+1 := bounds.1
    have hi : i.val+1≤l.val+1 := bounds.2
    by_cases h : l.val=i.val
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext (by omega))
  exact cats.elim (fun h => Or.inl (el.symm.trans (congrArg (O s).index h)))
    (fun h => Or.inr (el.symm.trans (congrArg (O s).index h)))

end RauzyN4.PlanarOriginalGateKnotIncidence
