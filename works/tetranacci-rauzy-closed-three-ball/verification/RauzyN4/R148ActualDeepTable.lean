import RauzyN4.R148ActualSecondStopFrames

/-! The complete second-stop operator. Each wall is restarted at the
same absolute reference horizon. Its good stops have depth M+4 through
M+8, so M+8 is a single uniform level for every deepest solid. -/

noncomputable section
open Set Topology

namespace RauzyN4.R148ActualDeepTable

open R148AmbientMacroCover R148AmbientMacroStages R148MacroTilingFrontier R148GlobalFacetParents
open R148LiteralMacroVertexOracle R148ActualMarkedStopping R148ActualRegisteredBodyTrace
open R148ActualStoppedHierarchy R148ActualFirstStops R148ActualSecondStopFrames
open R148AdaptiveBlockCoordinates R148AdaptiveCanonicalTransport R148AdaptiveFrozenSequence
open R148PhysicalAmbientModelCells R148LiteralPhysicalStageTerminal R148ColourThreeSourceChart
open R148SteppedSurfaceProjection BingPhysicalColouredTileTransport R148AdaptiveFiniteGeometry
open R148AdaptivePlanarRead R148ReachableRootMarkings

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000

theorem actual_deep_table {g : Ambient} (hg : Advances g) (d : ℕ) (c : Stops (canonical g d))
    (u : Fin c.count ≃ ↥(cut colourThree.val d))
    (occ : ∀ i, c.cell i = (Subtype.val : Source → E3) ⁻¹' stopCell g 0 d (u i).val ∧
      c.wall i = {z : c.cell i | z.val.val ∈ frontier (stopCell g 0 d (u i).val)})
    (p : Reference) (read : ReadsWallPairs g d p) (N : ℕ) :
    Nonempty (Deep g (canonical g d) c p N) := by
  classical
  obtain ⟨M,margin,reader⟩ := read N
  let L := M+8
  let r := L-d
  let v (i : Fin c.count) := (u i).val
  let row (i : Fin c.count) := (v i).2
  let age (i : Fin c.count) := d+(v i).1
  let m (i : Fin c.count) := M-age i
  have data (i : Fin c.count) := (mem_cut_iff colourThree.val d (v i).1 (row i)).mp (u i).property
  have valid (i : Fin c.count) := descendant_valid colourThree.property ((mem_tiles_iff _ _ _).mp (data i).2.2.1)
  have D (i : Fin c.count) : stopCell g 0 d (v i) = cellAt g (age i) (row i) := by
    simp only [stopCell,Nat.zero_add,age,row]
  have cmem (i : Fin c.count) (z : Source) : z ∈ c.cell i ↔ z.val ∈ cellAt g (age i) (row i) := by
    rw [(occ i).1,D i]
    rfl
  have near (i : Fin c.count) : age i ≤ M := by
    have le := (data i).2.1
    dsimp [age]
    omega
  have base (i : Fin c.count) : age i+m i=M := Nat.add_sub_of_le (near i)
  have calendar (i : Fin c.count) : age i+(m i+8)=L := by dsimp [L]; rw [← Nat.add_assoc,base]
  have lengthEq : d+r=L := Nat.add_sub_of_le (by dsimp [L]; omega)
  have covered := (first_cell g).symm.trans (stops_cover hg 0 d colourThree.val colourThree.property)
  have cellIn (i : Fin c.count) : cellAt g (age i) (row i) ⊆ sourceSolid :=
    fun x hx => covered.symm.subset (mem_iUnion.mpr ⟨u i,(D i).symm.subset hx⟩)
  have closedPre (i : Fin c.count) {A : Set E3} (hA : IsClosed A) :
      IsCompact (location c i ⁻¹' A) := by
    have cA := source_compact.of_isClosed_subset (source_compact.isClosed.inter hA)
      (inter_subset_left : sourceSolid ∩ A ⊆ sourceSolid)
    have comp := (c.closed i).isClosedEmbedding_subtypeVal.isCompact_preimage
      (source_compact.isClosed.isClosedEmbedding_subtypeVal.isCompact_preimage cA)
    have eq : (location c i ⁻¹' A) = (Subtype.val : c.cell i → Source) ⁻¹'
        ((Subtype.val : Source → E3) ⁻¹' (sourceSolid ∩ A)) := by
      ext z
      exact ⟨fun h => ⟨z.val.property,h⟩,fun h => h.2⟩
    exact eq.symm ▸ comp
  have full (i : Fin c.count) (A : Set E3) (hA : A ⊆ cellAt g (age i) (row i)) :
      location c i '' (location c i ⁻¹' A) = A := by
    ext x
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz
    · intro hx
      let z : Source := ⟨x,cellIn i (hA hx)⟩
      exact ⟨⟨z,(cmem i z).mpr (hA hx)⟩,hx,rfl⟩
  let fine (i : Fin c.count) := tiles (row i) (m i+8)
  let stops (i : Fin c.count) := cut (row i) (m i)
  let a (i : Fin c.count) := Fintype.card ↥(fine i)
  let b (i : Fin c.count) := Fintype.card ↥(stops i)
  let leaf (i : Fin c.count) : Fin (a i) ≃ ↥(fine i) := (Fintype.equivFin _).symm
  let mid (i : Fin c.count) : Fin (b i) ≃ ↥(stops i) := (Fintype.equivFin _).symm
  let levelV (i : Fin c.count) (v : Fin (b i)) := age i+(m i+(mid i v).val.1)
  let W (i : Fin c.count) (w : Fin (a i)) := location c i ⁻¹' cellAt g L (leaf i w).val
  let V (i : Fin c.count) (v : Fin (b i)) := location c i ⁻¹' cellAt g (levelV i v) (mid i v).val.2
  have vdata (i : Fin c.count) (z : Fin (b i)) :=
    (mem_cut_iff (row i) (m i) (mid i z).val.1 (mid i z).val.2).mp (mid i z).property
  have atW (i : Fin c.count) (z : Fin (a i)) : cellAt g L (leaf i z).val ⊆ cellAt g (age i) (row i) := by
    intro x hx
    apply (descendants hg (age i) (m i+8) (row i) (valid i) x).mpr
    exact ⟨(leaf i z).val,(leaf i z).property,(calendar i).symm ▸ hx⟩
  have picks (i : Fin c.count) (w : Fin (a i)) : ∃ z : Fin (b i),
      (leaf i w).val ∈ tiles (mid i z).val.2 (8-(mid i z).val.1) := by
    obtain ⟨v,⟨hv,hw⟩,_⟩ := unique_stop _ (valid i) (m i) _ (leaf i w).property
    exact ⟨(mid i).symm ⟨v,hv⟩,by rw [(mid i).apply_symm_apply]; exact hw⟩
  choose parent hparent using picks
  have nest (i : Fin c.count) (w : Fin (a i)) : W i w ⊆ V i (parent i w) := by
    let z := parent i w
    have dat := vdata i z
    have vz := descendant_valid (valid i) ((mem_tiles_iff _ _ _).mp dat.2.2.1)
    intro x hx
    change location c i x ∈ cellAt g (levelV i z) (mid i z).val.2
    apply (descendants hg (levelV i z) (8-(mid i z).val.1) _ vz _).mpr
    have atEnd : levelV i z+(8-(mid i z).val.1)=L := by
      have le := dat.2.1
      have h := base i
      dsimp [levelV,L]
      omega
    exact ⟨(leaf i w).val,hparent i w,atEnd.symm ▸ hx⟩
  have owners (s : ValidAddress) (hs : ancestor s.val L=colourThree.val) :
      ∃ i, s.val ∈ fine i := by
    have rt : s.val ∈ tiles colourThree.val L := hs ▸ ((mem_tiles_iff _ _ _).mpr (ancestor_reaches s.val s.property L))
    have late : d+8+(M-d)=L := by dsimp [L]; omega
    obtain ⟨z,hz⟩ := later_stop colourThree.val colourThree.property d (M-d) s.val (late.symm ▸ rt)
    let i := u.symm z
    have vi : v i=z.val := congrArg Subtype.val (u.apply_symm_apply z)
    refine ⟨i,?_⟩
    change s.val ∈ tiles (v i).2 (m i+8)
    have eqtime : m i+8=8-z.val.1+(M-d) := by
      have h := near i
      have hzlo := (data i).2.1
      dsimp [m,age] at *
      rw [vi] at *
      omega
    rwa [vi,eqtime]
  refine ⟨{
    length := r
    positive := by
      dsimp [r,L]
      omega
    a := a
    b := b
    W := W
    V := V
    parent := parent
    compact := fun i w => closedPre i (cell_closed _ _ _)
    nesting := nest
    frames := ?_
    finest := ?_
    pair := ?_
  }⟩
  · intro i z
    let n := m i+(mid i z).val.1
    let t := (mid i z).val.2
    have dat := vdata i z
    obtain ⟨s,reg,hkind⟩ := dat.2.2.2.1
    obtain ⟨F,count,outside,frame⟩ := frame_at hg (age i) n (row i) t (valid i) s reg
    let f := (Fintype.equivFin ↥F).symm
    let A (q : RootAddr) := cellAt g (age i+n) t ∩ cellAt g (age i+n) q
    let T := cellAt g (age i+n) t ∩ frontier (cellAt g (age i) (row i))
    have wallEq : V i z ∩ c.wall i = location c i ⁻¹' T := by
      rw [(occ i).2,D i]
      rfl
    have Tin : T ⊆ cellAt g (age i) (row i) :=
      fun _ hx => (cell_closed _ _ _).closure_eq.subset (frontier_subset_closure hx.2)
    have th (k : ℕ) : age i+(m i+k) = M+k := by rw [← Nat.add_assoc,base]
    refine ⟨Fintype.card ↥F,fun k => location c i ⁻¹' A (f k).val,?_,?_,?_,?_,?_⟩
    · simpa only [Fintype.card_coe] using count.trans (by decide : 27 ≤ 82)
    · rw [wallEq]
      ext x
      constructor
      · intro hx
        obtain ⟨q,hq,hxq⟩ := mem_iUnion₂.mp (frame.subset hx)
        exact mem_iUnion.mpr ⟨f.symm ⟨q,hq⟩,by change location c i x ∈ A (f (f.symm ⟨q,hq⟩)).val; rwa [f.apply_symm_apply]⟩
      · intro hx
        obtain ⟨l,hl⟩ := mem_iUnion.mp hx
        exact frame.symm.subset (mem_iUnion₂.mpr ⟨_,(f l).property,hl⟩)
    · intro l
      exact ((cell_closed _ _ _).inter (cell_closed _ _ _)).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    · intro l
      have out := outside _ (f l).property
      obtain ⟨j,hj,face,part⟩ := reader (u i) n (by change M≤age i+(m i+_); rw [th]; omega)
        t reg.descendant _ out.1 out.2.1 out.2.2
      exact ⟨j,hj,face,fun _ ⟨_,hw,e⟩ => e ▸ part hw⟩
    · rw [wallEq]
      have induce : Topology.IsInducing (location c i) := IsInducing.subtypeVal.comp IsInducing.subtypeVal
      apply induce.isPreconnected_image.mp
      rw [full i T Tin]
      rcases actual_good_trace hg (age i) n (row i) t (valid i) ⟨s,reg,hkind⟩ with empty | connected
      · rw [show T=∅ from empty]; exact isPreconnected_empty
      · exact connected.1.isConnected.isPreconnected
  · intro s hs
    change ancestor s.val (d+r)=colourThree.val at hs
    rw [lengthEq] at hs
    obtain ⟨i,hi⟩ := owners s hs
    let w := (leaf i).symm ⟨s.val,hi⟩
    have eqw : (leaf i w).val=s.val := congrArg Subtype.val ((leaf i).apply_symm_apply ⟨s.val,hi⟩)
    refine ⟨i,w,?_⟩
    rw [preliminary_eq,lengthEq]
    exact (full i _ (atW i w)).trans (congrArg (cellAt g L) eqw)
  · intro s t hs ht hit
    change ancestor s.val (d+r)=colourThree.val at hs
    change ancestor t.val (d+r)≠colourThree.val at ht
    rw [lengthEq] at hs ht
    rw [preliminary_eq,preliminary_eq,lengthEq] at hit ⊢
    obtain ⟨i,hi⟩ := owners s hs
    have out : t.val ∉ tiles (row i) (m i+8) := by
      intro descended
      have down := (tiles_split colourThree.val t.val (age i) (m i+8)).mpr
        ⟨row i,(data i).2.2.1,descended⟩
      rw [calendar] at down
      exact ht (ancestor_of_descendant colourThree.property ((mem_tiles_iff _ _ _).mp down))
    have found := reader (u i) (m i+8) (by change M≤age i+(m i+8); rw [calendar]; dsimp [L]; omega)
      s.val hi t.val out t.property (by change (cellAt g (age i+(m i+8)) s.val ∩ _).Nonempty; rwa [calendar])
    simpa only [show d+(u i).val.1=age i from rfl,calendar] using found

end RauzyN4.R148ActualDeepTable
