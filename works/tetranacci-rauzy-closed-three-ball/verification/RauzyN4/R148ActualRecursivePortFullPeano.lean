import RauzyN4.R148ActualRecursivePortExcludedFixedPoint
import RauzyN4.R148ActualRecursiveOpenPortLocalPaths
import RauzyN4.R148ActualRecursiveOpenPortDensity
import RauzyN4.ContinuumPathLimit
import RauzyN4.RootComplementTopology

/-!
Local path connectedness of the entire actual closed overlap F.

The punctured overlap is covered by every whole forward disk image.  That
closed cover is locally finite away from the actual exit fixed point.
At the fixed point, the complement of finitely many early whole disks is
contained in a whole recursive tail.  The actual fixed-point exclusion
makes every such tail a relative neighborhood; the proved whole-set
contraction makes these neighborhoods arbitrarily small.

Density of the actual connected open port first gives connectedness of F.
Connected tails and the punctured disk cover then give local connectedness
of F.  The existing proved polygon-limit theorem gives path connectedness
of the compact F, after embedding it in the original complete space R4.
The same tails are consequently path connected, which proves local path
connectedness at the exit as well.  No inverse invariance of the open port,
finite subdivision of an arbitrary path, or assumed Peano property occurs.
-/

noncomputable section
open Set Filter Topology
open scoped Classical

namespace RauzyN4.R148ActualRecursivePortFullPeano
open OriginalStopping AffineCylinderInteriors
open R148ActualRecursivePortAffine R148ActualRecursivePortInvariance
open R148ActualRecursivePortDecomposition
open R148ActualRecursiveOpenPortGeometry
open R148ActualRecursiveOpenPortLocalPaths
open R148ActualRecursiveOpenPortConnected
open R148ActualRecursiveOpenPortDensity
open R148ActualRecursivePortExcludedFixedPoint
open R148ActualRecursivePortEndpointNeighborhoods

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 20000

local notation "PortG" => RauzyN4.R148ActualRecursivePortAffine.G

def fixedPointInF : ↥F := ⟨fixedPoint, fixedPoint_mem_F⟩

def wholeTail (n : ℕ) : Set stablePlane := (g^[n]) '' F

def relativeTail (n : ℕ) : Set ↥F := Subtype.val ⁻¹' wholeTail n

def earlyWholePieces (n : ℕ) : Set ↥F :=
  ⋃ j : Fin n, ⋃ i : Fin 4,
    Subtype.val ⁻¹' iteratedPortCarrier (j.val, i)

theorem actual_F_isCompact : IsCompact F := by
  simpa only [F, A, B] using
    (R148ActualCofinalStoppingCores.whole_planeCell_isCompact aBlocks).inter_right
      (R148ActualCofinalStoppingCores.whole_planeCell_isCompact bBlocks).isClosed

theorem actual_F_isConnected : IsConnected F := by
  rw [← closure_open_port_eq_F]
  exact actual_open_port_isPathConnected.isConnected.closure

theorem wholeTail_subset_F (n : ℕ) : wholeTail n ⊆ F :=
  iterate_image_subset_F n

theorem wholeTail_isCompact (n : ℕ) : IsCompact (wholeTail n) :=
  actual_F_isCompact.image (g.continuous_toFun.iterate n)

theorem wholeTail_isConnected (n : ℕ) : IsConnected (wholeTail n) :=
  actual_F_isConnected.image _ (g.continuous_toFun.iterate n).continuousOn

theorem relativeTail_isPreconnected (n : ℕ) : IsPreconnected (relativeTail n) := by
  change IsPreconnected (Subtype.val ⁻¹' ((g^[n]) '' F) : Set ↥F)
  apply IsInducing.subtypeVal.isPreconnected_image.mp
  rw [Subtype.image_preimage_val, inter_eq_right.2 (iterate_image_subset_F n)]
  exact (wholeTail_isConnected n).isPreconnected

theorem earlyWholePieces_isClosed (n : ℕ) : IsClosed (earlyWholePieces n) := by
  unfold earlyWholePieces
  apply isClosed_iUnion_of_finite
  intro j
  apply isClosed_iUnion_of_finite
  intro i
  have hc : IsCompact (iteratedPortCarrier (j.val, i)) :=
    (portPiece_isCompact i).image (g.continuous_toFun.iterate j.val)
  exact hc.isClosed.preimage continuous_subtype_val

theorem fixedPoint_not_mem_earlyWholePieces (n : ℕ) :
    fixedPointInF ∉ earlyWholePieces n := by
  intro hp
  obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hp
  exact fixedPoint_not_mem_iterated_portPiece j.val i hi

/-- All points outside the finitely many early WHOLE pieces belong to the
entire recursive tail.  The fixed point is included explicitly. -/
theorem earlyWholePieces_compl_subset_relativeTail (n : ℕ) :
    (earlyWholePieces n)ᶜ ⊆ relativeTail n := by
  intro x hx
  have hxF : (x : stablePlane) ∈ F := x.property
  have hsplit :=
    (Set.ext_iff.mp F_eq_fixedPoint_union_iterated_pieces (x : stablePlane)).mp hxF
  rcases hsplit with hp | hp
  · have he : (x : stablePlane) = fixedPoint := mem_singleton_iff.mp hp
    change (x : stablePlane) ∈ (g^[n]) '' F
    exact ⟨fixedPoint, fixedPoint_mem_F, (iterate_fixedPoint n).trans he.symm⟩
  · obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hp
    by_cases hj : j < n
    · have hEarly : x ∈ earlyWholePieces n :=
        mem_iUnion₂.mpr ⟨⟨j, hj⟩, i, hi⟩
      exact (hx hEarly).elim
    · have hnj : n ≤ j := Nat.le_of_not_gt hj
      exact iterate_images_F_antitone hnj (closed_port_image_subset_F_image j i hi)

/-- Each WHOLE tail is a neighborhood of the actual exit in F. -/
theorem relativeTail_mem_nhds_fixedPoint (n : ℕ) :
    relativeTail n ∈ 𝓝 fixedPointInF := by
  have hnb : (earlyWholePieces n)ᶜ ∈ 𝓝 fixedPointInF :=
    (earlyWholePieces_isClosed n).isOpen_compl.mem_nhds
      (fixedPoint_not_mem_earlyWholePieces n)
  exact Filter.mem_of_superset hnb (earlyWholePieces_compl_subset_relativeTail n)

/-- Whole-set contraction makes the proved tail neighborhoods cofinal. -/
theorem relativeTail_subset_of_mem_nhds_fixedPoint (U : Set ↥F)
    (hU : U ∈ 𝓝 fixedPointInF) : ∃ n : ℕ, relativeTail n ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨N, hN⟩ := eventual_whole_F_capture ε hε
  refine ⟨N, ?_⟩
  intro x hx
  apply hball
  apply Metric.mem_ball.mpr
  change dist (x : stablePlane) fixedPoint < ε
  exact Metric.mem_ball.mp (hN N le_rfl hx)

/- The punctured subtype retains every whole disk, including every rim
point and every alias.  Only the excluded exit is removed. -/

def puncturedOverlap : Set ↥F := ({fixedPointInF} : Set ↥F)ᶜ

def puncturedVal (x : ↥puncturedOverlap) : stablePlane := x.val.val

theorem puncturedOverlap_isOpen : IsOpen puncturedOverlap :=
  isClosed_singleton.isOpen_compl

theorem puncturedVal_continuous : Continuous puncturedVal := by
  change Continuous ((Subtype.val : ↥F → stablePlane) ∘
    (Subtype.val : ↥puncturedOverlap → ↥F))
  exact continuous_subtype_val.comp continuous_subtype_val

theorem puncturedVal_isEmbedding : IsEmbedding puncturedVal := by
  change IsEmbedding ((Subtype.val : ↥F → stablePlane) ∘
    (Subtype.val : ↥puncturedOverlap → ↥F))
  exact IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal

theorem puncturedVal_ne_fixedPoint (x : ↥puncturedOverlap) :
    puncturedVal x ≠ fixedPoint := by
  intro he
  have hx : x.val ≠ fixedPointInF := by
    simpa only [puncturedOverlap, mem_compl_iff, mem_singleton_iff] using x.property
  exact hx (Subtype.ext he)

def puncturedCarrier (a : ℕ × Fin 4) : Set ↥puncturedOverlap :=
  puncturedVal ⁻¹' iteratedPortCarrier a

theorem puncturedCarrier_isClosed (a : ℕ × Fin 4) : IsClosed (puncturedCarrier a) := by
  have hc : IsCompact (iteratedPortCarrier a) :=
    (portPiece_isCompact a.2).image (g.continuous_toFun.iterate a.1)
  exact hc.isClosed.preimage puncturedVal_continuous

theorem puncturedCarrier_locallyFinite : LocallyFinite puncturedCarrier := by
  intro y
  obtain ⟨r, hr, N, hN⟩ := whole_port_images_eventually_avoid_neighborhood
    (puncturedVal y) (puncturedVal_ne_fixedPoint y)
  refine ⟨Metric.ball y r, Metric.ball_mem_nhds y hr, ?_⟩
  apply (Set.finite_range (fun a : Fin N × Fin 4 => (a.1.val, a.2))).subset
  intro a ha
  obtain ⟨z, hzP, hzB⟩ := ha
  have hlt : a.1 < N := by
    by_contra hn
    have hge : N ≤ a.1 := Nat.le_of_not_gt hn
    have hzAmbient : puncturedVal z ∈ Metric.ball (puncturedVal y) r :=
      Metric.mem_ball.mpr (Metric.mem_ball.mp hzB)
    exact Set.disjoint_left.mp (hN a.1 hge a.2) hzAmbient hzP
  exact ⟨(⟨a.1, hlt⟩, a.2), rfl⟩

theorem puncturedCarrier_cover :
    (⋃ a : ℕ × Fin 4, puncturedCarrier a) = (univ : Set ↥puncturedOverlap) := by
  apply eq_univ_iff_forall.mpr
  intro x
  have hxF : puncturedVal x ∈ F := x.val.property
  rw [F_eq_fixedPoint_union_iterated_pieces] at hxF
  rcases hxF with hp | hp
  · exact (puncturedVal_ne_fixedPoint x (mem_singleton_iff.mp hp)).elim
  · obtain ⟨j, i, hi⟩ := mem_iUnion₂.mp hp
    exact mem_iUnion.mpr ⟨(j, i), hi⟩

theorem puncturedCarrier_image (a : ℕ × Fin 4) :
    puncturedVal '' puncturedCarrier a = iteratedPortCarrier a := by
  apply Subset.antisymm
  · rintro x ⟨z, hz, rfl⟩
    exact hz
  · intro x hx
    have hxF : x ∈ F := iteratedPortCarrier_subset_F a hx
    have hxp : x ≠ fixedPoint := by
      intro he
      exact fixedPoint_not_mem_iterated_portPiece a.1 a.2 (he ▸ hx)
    let xF : ↥F := ⟨x, hxF⟩
    have hxP : xF ∈ puncturedOverlap := by
      simp only [puncturedOverlap, mem_compl_iff, mem_singleton_iff]
      intro he
      exact hxp (congrArg Subtype.val he)
    exact ⟨⟨xF, hxP⟩, hx, rfl⟩

def puncturedCarrierHomeomorph (a : ℕ × Fin 4) :
    ↥(puncturedCarrier a) ≃ₜ ↥(iteratedPortCarrier a) :=
  (puncturedVal_isEmbedding.homeomorphImage (puncturedCarrier a)).trans
    (Homeomorph.setCongr (puncturedCarrier_image a))

theorem puncturedCarrier_locallyPathConnected (a : ℕ × Fin 4) :
    LocallyPathConnectedSpace ↥(puncturedCarrier a) := by
  letI : LocallyPathConnectedSpace ↥(iteratedPortCarrier a) :=
    iteratedPortCarrier_locallyPathConnected a
  exact (puncturedCarrierHomeomorph a).symm.isQuotientMap.locallyPathConnectedSpace

theorem actual_punctured_F_locallyPathConnected :
    LocallyPathConnectedSpace ↥puncturedOverlap :=
  locallyPathConnected_of_locallyFinite_closed_cover puncturedCarrier
    puncturedCarrier_locallyFinite puncturedCarrier_isClosed
    puncturedCarrier_cover puncturedCarrier_locallyPathConnected

private theorem nonexit_path_neighborhood (x : ↥F) (hx : x ≠ fixedPointInF)
    (U : Set ↥F) (hU : U ∈ 𝓝 x) :
    ∃ V : Set ↥F, V ∈ 𝓝 x ∧ IsPathConnected V ∧ V ⊆ U := by
  letI : LocallyPathConnectedSpace ↥puncturedOverlap :=
    actual_punctured_F_locallyPathConnected
  have hxP : x ∈ puncturedOverlap := by
    simpa only [puncturedOverlap, mem_compl_iff, mem_singleton_iff] using hx
  let y : ↥puncturedOverlap := ⟨x, hxP⟩
  have hUy : (Subtype.val ⁻¹' U : Set ↥puncturedOverlap) ∈ 𝓝 y :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨W, ⟨hW, hWpath⟩, hWU⟩ := (path_connected_basis y).mem_iff.mp hUy
  refine ⟨Subtype.val '' W, ?_, hWpath.image continuous_subtype_val, ?_⟩
  · exact puncturedOverlap_isOpen.isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hW
  · rintro z ⟨w, hw, rfl⟩
    exact hWU hw

/-- Connected shrinking WHOLE tails prove local connectedness at the exit;
the complete disk cover proves it everywhere else. -/
theorem actual_F_locallyConnected : LocallyConnectedSpace ↥F := by
  apply locallyConnectedSpace_iff_connected_subsets.mpr
  intro x U hU
  by_cases hx : x = fixedPointInF
  · subst x
    obtain ⟨n, hn⟩ := relativeTail_subset_of_mem_nhds_fixedPoint U hU
    exact ⟨relativeTail n, relativeTail_mem_nhds_fixedPoint n,
      relativeTail_isPreconnected n, hn⟩
  · obtain ⟨V, hV, hVpath, hVU⟩ := nonexit_path_neighborhood x hx U hU
    exact ⟨V, hV, hVpath.isConnected.isPreconnected, hVU⟩

/-- The existing proved polygon-limit theorem is applied to the actual
compact connected locally connected set in the ORIGINAL complete R4. -/
theorem actual_F_isPathConnected : IsPathConnected F := by
  letI : LocallyConnectedSpace ↥F := actual_F_locallyConnected
  let S : Set R4 := (Subtype.val : stablePlane → R4) '' F
  let e : ↥F ≃ₜ ↥S :=
    (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : stablePlane → R4)).homeomorphImage F
  letI : LocallyConnectedSpace ↥S := e.symm.locallyConnectedSpace
  have hScompact : IsCompact S := actual_F_isCompact.image continuous_subtype_val
  have hSconnected : IsConnected S :=
    actual_F_isConnected.image _ continuous_subtype_val.continuousOn
  have hSpath : IsPathConnected S :=
    Continuum.isPathConnected_of_compact_locallyConnected hScompact hSconnected
  have hi : IsInducing (Subtype.val : stablePlane → R4) := IsInducing.subtypeVal
  exact hi.isPathConnected_iff.mpr hSpath

theorem wholeTail_isPathConnected (n : ℕ) : IsPathConnected (wholeTail n) :=
  actual_F_isPathConnected.image (g.continuous_toFun.iterate n)

theorem relativeTail_isPathConnected (n : ℕ) : IsPathConnected (relativeTail n) :=
  (wholeTail_isPathConnected n).preimage_coe (wholeTail_subset_F n)

/-- All points of the entire closed overlap, including the actual exit,
have a basis of genuine path-connected relative neighborhoods. -/
theorem actual_F_locallyPathConnected : LocallyPathConnectedSpace ↥F where
  path_connected_basis x := by
    rw [hasBasis_self]
    intro U hU
    by_cases hx : x = fixedPointInF
    · subst x
      obtain ⟨n, hn⟩ := relativeTail_subset_of_mem_nhds_fixedPoint U hU
      exact ⟨relativeTail n, relativeTail_mem_nhds_fixedPoint n,
        relativeTail_isPathConnected n, hn⟩
    · obtain ⟨V, hV, hVpath, hVU⟩ := nonexit_path_neighborhood x hx U hU
      exact ⟨V, hV, hVpath, hVU⟩

instance actualFullPortLocallyPathConnected : LocallyPathConnectedSpace ↥F :=
  actual_F_locallyPathConnected

theorem actual_F_pathConnectedSpace : PathConnectedSpace ↥F :=
  isPathConnected_iff_pathConnectedSpace.mp actual_F_isPathConnected

/- The written Section 16 open overlap.  The original selected pair is
contained in P0, so the original dense PortG is contained in this literal
open subset of F.  The closure-in-open path theorem treats EVERY point. -/

theorem actual_P0_open_overlap_isPathConnected (P0 : Set stablePlane)
    (hpair : A ∪ B ⊆ P0) : IsPathConnected (F ∩ interior P0) := by
  let U : Set ↥F := Subtype.val ⁻¹' interior P0
  let H : Set ↥F := Subtype.val ⁻¹' PortG
  have hUopen : IsOpen U := isOpen_interior.preimage continuous_subtype_val
  have hHpath : IsPathConnected H :=
    actual_open_port_isPathConnected.preimage_coe (fun _ hx => hx.1)
  have hHU : H ⊆ U := by
    intro x hx
    exact interior_mono hpair hx.2
  let a : ↥F := ⟨b00Point, b00Point_mem_G.1⟩
  have haH : a ∈ H := b00Point_mem_G
  have haE : b00Point ∈ F ∩ interior P0 :=
    ⟨b00Point_mem_G.1, interior_mono hpair b00Point_mem_G.2⟩
  have hj (x : stablePlane) (hx : x ∈ F ∩ interior P0) :
      JoinedIn (F ∩ interior P0) x b00Point := by
    let xF : ↥F := ⟨x, hx.1⟩
    have hxcl : xF ∈ closure H := actual_open_port_dense_in_F xF
    have hxU : xF ∈ U := hx.2
    have hjoin : JoinedIn U xF a :=
      join_from_closure_in_open hUopen hHpath hHU hxcl hxU haH
    have himage : (Subtype.val : ↥F → stablePlane) '' U ⊆ F ∩ interior P0 := by
      rintro z ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    exact (hjoin.map continuous_subtype_val).mono himage
  rw [isPathConnected_iff]
  exact ⟨⟨b00Point, haE⟩, fun x hx y hy => (hj x hx).trans (hj y hy).symm⟩

theorem actual_P0_open_overlap_pathConnectedSpace (P0 : Set stablePlane)
    (hpair : A ∪ B ⊆ P0) : PathConnectedSpace ↥(F ∩ interior P0) :=
  isPathConnected_iff_pathConnectedSpace.mp
    (actual_P0_open_overlap_isPathConnected P0 hpair)

end RauzyN4.R148ActualRecursivePortFullPeano
