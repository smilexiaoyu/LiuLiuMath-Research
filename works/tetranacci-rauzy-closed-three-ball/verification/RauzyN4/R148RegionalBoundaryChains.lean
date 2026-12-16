import RauzyN4.R148PlanarRestartSupport
import RauzyN4.PlanarOriginalRegionalTrace

/-! Every target side on the rim of a restart region is an ordered union
of genuine complete old row edges in the same planar support system. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.R148RegionalBoundaryChains
open PlanarMesh PlanarOriginalGlobalPatch PlanarOriginalWallLevels PlanarOriginalRegionalSupport
open PlanarOriginalFixedReference PlanarOriginalRegionalTrace R148RegionalWallDrawing
open R148PlanarRestartGeometry R148PlanarRestartSupport R148LiteralFrameRealization
open R148ActualSphereCompactification BingLiteralPLFrameRealization BingPhysicalColouredTileTransport
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

def planeSide (embed : MeshPlane → E3) (a : ℝ → E3) (J : Set ℝ) : Set MeshPlane :=
  square ∩ embed ⁻¹' (a '' J)

private theorem covers_interval {m : ℕ} (hm : 0 < m) (t : Fin (m+1) → ℝ)
    (mono : StrictMono t) (first : t 0=0) (last : t (Fin.last m)=1) :
    Icc (0:ℝ) 1 = ⋃ i : Fin m, Icc (t i.castSucc) (t i.succ) := by
  classical
  ext x
  constructor
  · intro hx
    let B := (Finset.univ : Finset (Fin (m+1))).filter (fun i => t i ≤ x)
    have start : (0 : Fin (m+1)) ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,first.symm ▸ hx.1⟩
    have nonempty : B.Nonempty := ⟨_,start⟩
    let k := B.max' nonempty
    have kx : t k ≤ x := (Finset.mem_filter.mp (Finset.max'_mem B nonempty)).2
    by_cases top : k = Fin.last m
    · let i : Fin m := ⟨m-1,by omega⟩
      have ei : i.succ = Fin.last m := Fin.ext (by dsimp [i]; omega)
      have ex : t (Fin.last m) = x := le_antisymm (top ▸ kx) (last.symm ▸ hx.2)
      exact mem_iUnion.mpr ⟨i,(mono.monotone (Fin.le_last i.castSucc)).trans ex.le,by rw [ei,ex]⟩
    · have small : k.val < m := by
        have hk := k.isLt
        by_contra h
        exact top (Fin.ext (by change k.val=m; omega))
      let i : Fin m := ⟨k.val,small⟩
      have lt : x < t i.succ := by
        by_contra! no
        have inc : i.succ ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩
        have bound := Finset.le_max' B i.succ inc
        change k.val+1 ≤ k.val at bound
        omega
      exact mem_iUnion.mpr ⟨i,kx,lt.le⟩
  · intro hx
    obtain ⟨i,lo,hi⟩ := mem_iUnion.mp hx
    rw [←first,←last]
    exact ⟨(mono.monotone (Fin.zero_le i.castSucc)).trans lo,hi.trans (mono.monotone (Fin.le_last i.succ))⟩

private theorem coord_row (k : ℕ) (e : Row 1) : coords g k '' oldSet g k e.val = body e := by
  have eqn : oldSet g k e.val = coords g k ⁻¹' body e := by
    ext x
    change (e.val ⊆ name 3 (R148ActualStoppedHierarchy.level g k x)) ↔
      e.val ⊆ name 3 (planeEuclideanHomeomorph.symm (planeEuclideanHomeomorph
        (R148ActualStoppedHierarchy.level g k x)))
    rw [planeEuclideanHomeomorph.symm_apply_apply]
  rw [eqn,Set.image_preimage_eq _ (coords g k).surjective]

set_option maxRecDepth 4000 in
/-- No old row or edge enumeration is supplied. Each old row in this
ordered side word is eligible for the simultaneous regional support. -/
theorem side_chain (d N : ℕ) (T : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier (A d).carrier) (carrier : T.carrier = (A d).carrier)
    (gr : T.graph ⊆ H '' (A d).skeleton N) (pv : T.ports ⊆ H '' (A d).vertices N)
    (c : T.C) (embed : MeshPlane → E3) (ep : IsPLHomeomorphOn embed square (T.X.disk c))
    (i : T.I) (on : T.rims c i) :
    let k := d+8+N
    let φ := R148PlanarRestartSupport.placement d H embed
    ∃ (n : ℕ) (t : Fin (n+1) → ℝ) (ids : Fin n → OldEdge k φ),
      0 < n ∧ StrictMono t ∧ t 0=0 ∧ t (Fin.last n)=1 ∧ Function.Injective ids ∧
      (∀ u, edge k φ (ids u) = planeSide embed (T.X.arc i) (Icc (t u.castSucc) (t u.succ))) ∧
      planeSide embed (T.X.arc i) (Icc 0 1) = ⋃ u : Fin n, edge k φ (ids u) := by
  classical
  let k := d+8+N
  let φ := R148PlanarRestartSupport.placement d H embed
  let a := T.X.arc i
  let pull := Function.invFunOn H (A d).carrier
  let q := toRaw d N
  obtain ⟨W⟩ := actual_side_word d N T i H home carrier gr pv
  let J (u : Fin W.n) := Icc (W.knot u.castSucc) (W.knot u.succ)
  have cover := covers_interval W.nonempty W.knot W.strict W.first W.last
  have inUnit (u : Fin W.n) : J u ⊆ Icc (0:ℝ) 1 :=
    (subset_iUnion J u).trans cover.symm.subset
  have side_in : T.X.side i ⊆ T.X.disk c := by
    intro x hx
    apply T.rim_disk c
    rw [MeshPatch.rim,T.X.rim]
    exact mem_iUnion.mpr ⟨⟨i,on⟩,hx⟩
  have embed_in {x : MeshPlane} (hx : x ∈ square) : embed x ∈ (A d).carrier :=
    carrier.subset (subset_iUnion T.X.disk c (ep.bijOn.mapsTo hx))
  have unique : InjOn φ square := by
    intro x hx y hy eq
    have e : pull (embed x) = pull (embed y) := (position d).injective eq
    exact ep.bijOn.injOn hx hy (home.symm.bijOn.injOn (embed_in hx) (embed_in hy) e)
  let B (u : Fin W.n) := planeSide embed a (J u)
  let row (u : Fin W.n) : Row 1 := (W.edge u).val
  have target (u : Fin W.n) : embed '' B u = a '' J u := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro z hz
      have zd := side_in ((T.X.arc_pl i).image_eq.subset (image_mono (inUnit u) hz))
      obtain ⟨x,hx,ex⟩ := ep.bijOn.surjOn zd
      refine ⟨x,⟨hx,?_⟩,ex⟩
      change embed x ∈ a '' J u
      rw [ex]
      exact hz
  have named (u : Fin W.n) : φ '' B u = oldSet g k (row u).val := by
    apply (Set.image_injective.mpr (coords g k).injective)
    calc
      coords g k '' (φ '' B u) = (q ∘ pull) '' (embed '' B u) := by
        simp only [Set.image_image] <;> rfl
      _ = (q ∘ pull) '' (a '' J u) := congrArg (fun S : Set E3 => (q ∘ pull) '' S) (target u)
      _ = (q ∘ pull ∘ a) '' J u := Set.image_image _ _ _
      _ = body (row u) := W.whole u
      _ = _ := (coord_row k (row u)).symm
  let ids (u : Fin W.n) : OldEdge k φ :=
    ⟨row u,(named u).symm.subset.trans (image_mono (show B u ⊆ square from inter_subset_left))⟩
  have exactEdge (u : Fin W.n) : edge k φ (ids u) = B u := by
    ext x
    constructor
    · intro hx
      obtain ⟨y,hy,eq⟩ := (named u).symm.subset hx.2
      exact (unique hy.1 hx.1 eq) ▸ hy
    · intro hx
      exact ⟨hx.1,(named u).subset ⟨x,hx,rfl⟩⟩
  have distinct : Function.Injective ids := by
    intro u v eq
    apply W.noRepeat
    apply Subtype.ext
    exact congrArg (fun s : OldEdge k φ => s.val) eq
  refine ⟨W.n,W.knot,ids,W.nonempty,W.strict,W.first,W.last,distinct,exactEdge,?_⟩
  ext x
  constructor
  · rintro ⟨hx,t,ht,et⟩
    obtain ⟨u,hu⟩ := mem_iUnion.mp (cover.subset ht)
    exact mem_iUnion.mpr ⟨u,(exactEdge u).symm.subset ⟨hx,t,hu,et⟩⟩
  · intro hx
    obtain ⟨u,hu⟩ := mem_iUnion.mp hx
    obtain ⟨hs,t,ht,et⟩ := (exactEdge u).subset hu
    exact ⟨hs,t,inUnit u ht,et⟩

end RauzyN4.R148RegionalBoundaryChains
