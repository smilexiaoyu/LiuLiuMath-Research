import RauzyN4.BingActualGlobalSphereLabels

/-! The same label on each separating ambient sphere has a homotopy right
inverse. Paste the radial retraction on the side avoiding the center. -/
noncomputable section
open Set Metric Topology DifferentialGeometry.Topology
namespace RauzyN4.BingEssentialStageLabels
open BingSphereLabelBarrier (E S2 Cylinder)
open BingActualGlobalSphereLabels
open R148ActualEuclideanBoundarySphere BingActualFixedWordThreeColor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

private theorem paste_on_side_away
    {Z X Y Q : Type*} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Q]
    {T U V : Set X} {c : X} (hU : IsOpen U) (hV : IsOpen V)
    (hd : Disjoint U V) (huv : U ∪ V = Tᶜ) (hc : c ∈ U)
    (f : C(Z,X)) (b : C(Z,Y)) (g : X → Q) (hg : ContinuousOn g {x | x ≠ c})
    (r : C(Q,Y)) (he : ∀ z, f z ∈ T → r (g (f z)) = b z) :
    ∃ k : C(Z,Y), (∀ z, f z ∈ U → k z = b z) ∧
      ∀ z, f z ∈ V → k z = r (g (f z)) := by
  classical
  let S : Set Z := f ⁻¹' V
  let D : Set Z := f ⁻¹' U
  have hs : IsOpen S := hV.preimage f.continuous
  have hD : IsOpen D := hU.preimage f.continuous
  have hSD : Disjoint S D := hd.symm.preimage f
  have hcl : Disjoint (closure S) D := hSD.closure_left hD
  have hm : MapsTo f (closure S) {x | x ≠ c} := by
    intro z hz hzc
    exact Set.disjoint_left.mp hcl hz (show f z ∈ U from by rw [hzc]; exact hc)
  let a : Z → Y := fun z => r (g (f z))
  have ha : ContinuousOn a (closure S) :=
    r.continuous.comp_continuousOn (hg.comp f.continuous.continuousOn hm)
  have hb : ∀ z ∈ frontier S, a z = b z := by
    intro z hz
    apply he
    by_contra hn
    rcases (huv.symm.subset hn : f z ∈ U ∪ V) with h | h
    · exact Set.disjoint_left.mp hcl hz.1 h
    · have hnot : z ∉ interior S := hz.2
      rw [hs.interior_eq] at hnot
      exact hnot h
  refine ⟨⟨S.piecewise a b,continuous_piecewise hb ha b.continuous.continuousOn⟩,?_,?_⟩
  · intro z h
    exact Set.piecewise_eq_of_notMem S a b (fun hz => Set.disjoint_left.mp hd h hz)
  · intro z h
    exact Set.piecewise_eq_of_mem S a b h

theorem homotopy_right_factor {P X Y Q : Type*} [TopologicalSpace P] [TopologicalSpace X]
    [TopologicalSpace Y] [TopologicalSpace Q] {T A B : Set X}
    (s : Separates T A B) {c : X} (hc : c ∉ T)
    (f : C(unitInterval × P,X)) (b : C(unitInterval × P,Y))
    (g : X → Q) (hg : ContinuousOn g {x | x ≠ c}) (r : C(Q,Y))
    (he : ∀ z, f z ∈ T → r (g (f z)) = b z)
    (hA : ∀ x, f (0,x) ∈ A) (hB : ∀ x, f (1,x) ∈ B) :
    ∃ G : C(P,Q), (b.curry 0).Homotopic (r.comp G) := by
  obtain ⟨U,V,hU,hV,hd,hUV,hAU,hBV⟩ := s
  have ep (i : unitInterval) (hi : ∀ x, f (i,x) ≠ c) :
      ∃ G : C(P,Q), ∀ x, G x = g (f (i,x)) := by
    have hh : ContinuousOn (fun x => g (f (i,x))) Set.univ :=
      hg.comp' (f.curry i).continuous.continuousOn (fun x _ => hi x)
    exact ⟨⟨_,continuousOn_univ.mp hh⟩,fun _ => rfl⟩
  rcases (hUV.symm.subset hc : c ∈ U ∪ V) with hcu | hcv
  · obtain ⟨k,kU,kV⟩ := paste_on_side_away hU hV hd hUV hcu f b g hg r he
    obtain ⟨G,hG⟩ := ep 1 (by
      intro x hx
      have hv : f (1,x) ∈ V := hBV (hB x)
      rw [hx] at hv
      exact Set.disjoint_left.mp hd hcu hv)
    refine ⟨G,⟨{ toContinuousMap := k
                 map_zero_left := fun x => kU _ (hAU (hA x))
                 map_one_left := fun x => (kV _ (hBV (hB x))).trans (congrArg r (hG x).symm) }⟩⟩
  · have hVU : V ∪ U = Tᶜ := (Set.union_comm V U).trans hUV
    obtain ⟨k,kV,kU⟩ := paste_on_side_away hV hU hd.symm hVU hcv f b g hg r he
    obtain ⟨G,hG⟩ := ep 0 (by
      intro x hx
      have hu : f (0,x) ∈ U := hAU (hA x)
      rw [hx] at hu
      exact Set.disjoint_left.mp hd hu hcv)
    have hbase : (b.curry 0).Homotopic (b.curry 1) :=
      ⟨{ toContinuousMap := b, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
    have hk : (r.comp G).Homotopic (b.curry 1) :=
      ⟨{ toContinuousMap := k
         map_zero_left := fun x => (kU _ (hAU (hA x))).trans (congrArg r (hG x).symm)
         map_one_left := fun x => kV _ (hBV (hB x)) }⟩
    exact ⟨G,hbase.trans hk.symm⟩

private def cutDirection (z : E) : S2 := by
  classical
  exact if hz : z = 0 then BingOriginalDenseMarks.sphereParameter 0 else
    ⟨NormedSpace.normalize z,mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize hz)⟩

private theorem cutDirection_contOn : ContinuousOn cutDirection {z : E | z ≠ 0} := by
  rw [_root_.Topology.IsInducing.subtypeVal.continuousOn_iff]
  apply ((continuous_norm.continuousOn.inv₀ fun z hz => norm_ne_zero_iff.mpr hz).smul
    continuousOn_id).congr
  intro z hz
  change z ≠ 0 at hz
  simp [cutDirection,hz,NormedSpace.normalize]

private theorem cutDirection_fix (q : S2) : cutDirection (q : E) = q := by
  have h := mem_sphere_zero_iff_norm.mp q.property
  have hn : (q : E) ≠ 0 := by intro he; simp [he] at h
  apply Subtype.ext
  simp [cutDirection,hn,NormedSpace.normalize_eq_self_of_norm_eq_one h]

theorem punctured_retract {T : Set E} (H : E ≃ₜ E)
    (hT : H '' sphere (0 : E) 1 = T) :
    H 0 ∉ T ∧ ∃ g : E → T, ContinuousOn g {x | x ≠ H 0} ∧
      ∀ (x : E) (hx : x ∈ T), g x = (⟨x,hx⟩ : T) := by
  let J : sphere (0 : E) 1 ≃ₜ T := (H.image _).trans (Homeomorph.setCongr hT)
  let g : E → T := fun x => J (cutDirection (H.symm x))
  refine ⟨?_,g,?_,?_⟩
  · intro hc
    obtain ⟨v,hv,he⟩ := hT.symm.subset hc
    simpa [H.injective he] using mem_sphere_zero_iff_norm.mp hv
  · apply J.continuous.comp_continuousOn
    apply cutDirection_contOn.comp H.symm.continuous.continuousOn
    intro x hx he
    exact hx ((H.apply_symm_apply x).symm.trans (congrArg H he))
  · intro x hx
    obtain ⟨v,hv,rfl⟩ := hT.symm.subset hx
    change J (cutDirection (H.symm (H v))) = _
    rw [H.symm_apply_apply,cutDirection_fix (⟨v,hv⟩ : S2)]
    rfl

def restrictedLabel {W T : Set E} (R : C(W,S2)) (hT : T ⊆ W) : C(T,S2) :=
  R.comp (ContinuousMap.inclusion hT)

theorem actual_stage_homotopy_section {W T : Set E} {H : E ≃ₜ E} (F : C(S2,E))
    (R : C(W,S2)) (hin : T ⊆ W) (cW : ∀ z, protectedCylinder F z ∈ W)
    (hBW : fixedWordBoundary ⊆ W)
    (fixes : ∀ p, R ⟨boundaryEmbedding p,hBW (fixedWordBoundary_eq_embedding_range.symm ▸
      mem_range_self p)⟩ = p)
    (hT : H '' sphere (0 : E) 1 = T) (sep : Separates T fixedWordBoundary (range F)) :
    ∃ v : C(S2,T), (ContinuousMap.id S2).Homotopic ((restrictedLabel R hin).comp v) := by
  let X : C(unitInterval × S2,E) :=
    ⟨fun z => protectedCylinder F z.swap,(protectedCylinder F).continuous.comp continuous_swap⟩
  let Z : C(unitInterval × S2,W) :=
    ⟨fun z => ⟨X z,cW z.swap⟩,X.continuous.subtype_mk _⟩
  let b := R.comp Z
  have x₀ (p : S2) : X (0,p) = boundaryEmbedding p := by simp [X,protectedCylinder]
  have x₁ (p : S2) : X (1,p) = F p := by simp [X,protectedCylinder]
  have bid : b.curry 0 = ContinuousMap.id S2 := by
    ext p : 1
    exact (congrArg R (Subtype.ext (x₀ p))).trans (fixes p)
  obtain ⟨hc,g,hg,hfix⟩ := punctured_retract H hT
  rw [← bid]
  apply homotopy_right_factor sep hc X b g hg (restrictedLabel R hin)
  · intro z hz
    rw [hfix (X z) hz]
    rfl
  · intro p
    rw [x₀,fixedWordBoundary_eq_embedding_range]
    exact mem_range_self p
  · intro p
    rw [x₁]
    exact mem_range_self p
end RauzyN4.BingEssentialStageLabels
