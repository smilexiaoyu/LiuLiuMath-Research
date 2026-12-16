import RauzyN4.PlanarOriginalBoundaryBalance
import RauzyN4.PlanarOriginalSingleRim

/-! The multiplicity of a signed regional flag is detected at any exact
sample of its physical edge. The entire closed edge, endpoints included,
belongs to the new rim if and only if the flag occurs alone. -/
noncomputable section
open Set Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarOriginalBoundaryFlags
open Coloured PlanarMesh PlanarOriginalFixedReference PlanarOriginalWallLevels
open R148RegionalWallDrawing (Region regionalPatch)
open PlanarOriginalSideGate (nameAt)
open PlanarOriginalRegionalTrace (toRaw)
open PlanarOriginalGlobalPatch (body skel interval_data)
open PlanarOriginalRegionalFaces (inside)
open PlanarOriginalBoundaryBalance (Single)
open PlanarOriginalSingleRim (present)
open R148LiteralFrameRealization R148ActualSphereCompactification BingLiteralPLFrameRealization
open BingPhysicalColouredTileTransport R148SteppedSurfaceProjection BingActualInitialPLRealization
set_option autoImplicit false

private theorem single_fibre {V F I : Type} (w : PolygonWords V F I) (rel : F → I → Prop)
    (uses : ∀ a, rel a.1 (w.edge a))
    (uniq : ∀ f e, rel f e ↔ ∃! k : Fin (w.size f), w.edge ⟨f,k⟩=e) (a : WordDart w.size) :
    Single w a ↔ {f | rel f (w.edge a)}.Subsingleton := by
  constructor
  · intro only f hf g hg
    obtain ⟨k,hk,_⟩ := (uniq f _).mp hf
    obtain ⟨l,hl,_⟩ := (uniq g _).mp hg
    exact congrArg Sigma.fst ((only ⟨f,k⟩ hk).trans (only ⟨g,l⟩ hl).symm)
  · intro one b eq
    rcases a with ⟨f,k⟩
    rcases b with ⟨g,l⟩
    have hits := uses ⟨g,l⟩
    rw [eq] at hits
    have fg := one hits (uses ⟨f,k⟩)
    change g=f at fg
    subst g
    obtain ⟨i,_,unique⟩ := (uniq f _).mp (uses ⟨f,k⟩)
    exact congrArg (fun v : Fin (w.size f) => (⟨f,v⟩ : WordDart w.size))
      ((unique l eq).trans (unique k rfl).symm)

def wholeEdge (d j : ℕ) (e : Row 1) : Set E3 := {x | e.val⊆nameAt d j x}

private theorem name_raw (d j : ℕ) (x : E3) : physicalName 3 (toRaw d j x)=nameAt d j x :=
  congrArg (name 3) (planeEuclideanHomeomorph.symm_apply_apply _)

theorem sampled (d j : ℕ) (e : Row 1) : ∃ x : E3, nameAt d j x=e.val := by
  obtain ⟨z,hz⟩ := e.property.1
  refine ⟨(toRaw d j).symm (planeEuclideanHomeomorph z),?_⟩
  rw [←name_raw,Homeomorph.apply_symm_apply]
  simpa only [physicalName,Homeomorph.symm_apply_apply] using hz

private theorem raw_mem (d j : ℕ) (e : Row 1) (x : E3) :
    toRaw d j x∈body e ↔ x∈wholeEdge d j e := by
  change e.val⊆physicalName 3 (toRaw d j x) ↔ e.val⊆nameAt d j x
  rw [name_raw]

/-- Openness of a target predicate at an endpoint is never used. Exact
samples exhaust the open parameter interval and hence are dense in
the closed interval after the actual coordinate change. -/
private theorem extend_to_ends (d j : ℕ) (e : Row 1) (H : E3 → E3) (Q : Set E3)
    (closed : IsClosed Q) (cont : ContinuousOn H (wholeEdge d j e))
    (samples : ∀ x, nameAt d j x=e.val → H x∈Q) : H '' wholeEdge d j e ⊆ Q := by
  obtain ⟨q,hq,ends⟩ := interval_data e
  let u := (toRaw d j).symm ∘ q
  have source (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : u t∈wholeEdge d j e := by
    apply (raw_mem d j e _).mp
    simpa only [u,Function.comp_apply,Homeomorph.apply_symm_apply] using hq.bijOn.mapsTo ht
  have exactName (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) : nameAt d j (u t)=e.val := by
    have inside := Ioo_subset_Icc_self ht
    have inE := hq.bijOn.mapsTo inside
    have low : rank (physicalName 3 (q t))≤1 := common_rank_le 3 1 e inE
    have h : q t∉skel 1 := by
      intro bad
      rcases ends.subset ⟨bad,inE⟩ with zero | one
      · exact ht.1.ne' (hq.bijOn.injOn inside (by norm_num : (0:ℝ)∈Icc 0 1) zero)
      · exact ht.2.ne (hq.bijOn.injOn inside (by norm_num : (1:ℝ)∈Icc 0 1) one)
    change ¬rank (physicalName 3 (q t))<1 at h
    rw [←name_raw]
    simp only [u,Function.comp_apply,Homeomorph.apply_symm_apply]
    have one : rank (physicalName 3 (q t)) = 1 := by omega
    exact sourceGeometry.sameRank 1 e (planeEuclideanHomeomorph.symm (q t)) one inE
  have uc : ContinuousOn u (Icc (0:ℝ) 1) :=
    (toRaw d j).symm.continuous.comp_continuousOn hq.isPiecewiseAffineOn.continuousOn
  have hc := cont.comp uc source
  have dense : (H ∘ u) '' Ioo (0:ℝ) 1 ⊆ Q := by
    rintro _ ⟨t,ht,rfl⟩
    exact samples _ (exactName t ht)
  have all : (H ∘ u) '' Icc (0:ℝ) 1 ⊆ Q := by
    have incl : closure (Ioo (0:ℝ) 1) ⊆ Icc 0 1 := by rw [closure_Ioo zero_ne_one]
    simpa only [closure_Ioo zero_ne_one] using (hc.mono incl).image_closure.trans (closure_minimal dense closed)
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨t,ht,eq⟩ := hq.bijOn.surjOn ((raw_mem d j e x).mpr hx)
  have eq' : u t=x := by simp only [u,Function.comp_apply,eq,Homeomorph.symm_apply_apply]
  exact all ⟨t,ht,congrArg H eq'⟩

private theorem rim_closed (P : MeshPatch E3) (c : P.C) : IsClosed (P.rim c) := by
  letI := P.fI
  change IsClosed (P.X.chart c '' stdSimplexBoundary 2)
  rw [P.X.rim c]
  apply isClosed_iUnion_of_finite
  intro i
  rw [←(P.X.arc_pl i.val).image_eq]
  exact (isCompact_Icc.image_of_continuousOn (P.X.arc_pl i.val).isPiecewiseAffineOn.continuousOn).isClosed

private theorem through {d j : ℕ} {P : MeshPatch E3} {H : E3 → E3} {c : P.C}
    (f : Region d j P H c) (e : (regionalPatch d j P H c).I) (x : E3) (sample : nameAt d j x=e.val.val) :
    x∈(A d).closedFace j f.val ↔ (regionalPatch d j P H c).rims f e := by
  change (position d x∈whole g (d+8+j) f.val.val) ↔ f.val.val.val⊆e.val.val
  rw [whole_iff]
  change f.val.val.val⊆nameAt d j x ↔ _
  rw [sample]

set_option maxHeartbeats 6000000 in
/-- One actual word family simultaneously gives every geometric once-only
test, for all flags, all exact samples and the whole closed edge. -/
theorem literal_boundary (d j N : ℕ) (hn : N≤j) (P : MeshPatch E3) (H : E3 → E3)
    (home : IsPLHomeomorphOn H (A d).carrier P.carrier) (hold : ∀ B∈kept d,H '' B=B)
    (graph : P.graph⊆H '' (A d).skeleton N) (c : P.C) (o : WallFace g d 0)
    (within : P.X.disk c⊆(A d).closedFace 0 o) :
    let W := regionalPatch d j P H c
    ∃ (s : Addr) (J : Set (PlanarOriginalGlobalFlags.Face (inside s j)))
      (idx : Region d j P H c ≃ J) (w : PolygonWords Z4 J W.I),
      ∃ same : w.size=((PlanarOriginalGlobalFlags.words false (inside s j)).select J).size,
      (∀ a, w.start a=(((PlanarOriginalGlobalFlags.words false (inside s j)).select J).start
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ a, (w.edge a).val.val=(((PlanarOriginalGlobalFlags.words false (inside s j)).select J).edge
        ⟨a.1,Fin.cast (congrFun same a.1) a.2⟩)) ∧
      (∀ a, W.rims (idx.symm a.1) (w.edge a)) ∧
      (∀ f e, W.rims (idx.symm f) e ↔ ∃! k : Fin (w.size f), w.edge ⟨f,k⟩=e) ∧
      (∀ a x, nameAt d j x=(w.edge a).val.val → (Single w a ↔ H x∈P.rim c)) ∧
      (∀ a, Single w a ↔ H '' wholeEdge d j (w.edge a).val ⊆ P.rim c) := by
  classical
  obtain ⟨s,J,idx,w,same,starts,edges,uses,uniq⟩ :=
    PlanarOriginalIndexedWords.incidence d j P H c o home hold within
  let W := regionalPatch d j P H c
  let faceName (f : J) := (idx.symm f).val.val.val
  have ni : Function.Injective faceName :=
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective)).comp idx.symm.injective
  have faceHas (a : WordDart w.size) : wholeEdge d j (w.edge a).val ⊆ (A d).closedFace j (idx.symm a.1).val := by
    intro x hx
    change position d x ∈ whole g (d+8+j) (idx.symm a.1).val.val
    have incidence : (idx.symm a.1).val.val.val ⊆ (w.edge a).val.val := uses a
    have edge : (w.edge a).val.val ⊆ nameAt d j x := hx
    exact (whole_iff g (d+8+j) (idx.symm a.1).val.val (position d x)).mpr
      (incidence.trans edge)
  have crit (a : WordDart w.size) (x : E3) (sample : nameAt d j x=(w.edge a).val.val) :
      Single w a ↔ H x∈P.rim c := by
    let f := idx.symm a.1
    have inFace := (through f (w.edge a) x sample).mpr (uses a)
    have inOld := region_in_initial d j o f.val H home.bijOn.injOn hold within f.property inFace
    have inDisk := f.property (mem_image_of_mem H inFace)
    let B := {b : J | W.rims (idx.symm b) (w.edge a)}
    have eq : present d j P H c x=faceName '' B := by
      ext L
      constructor
      · rintro ⟨z,hz,rfl⟩
        refine ⟨idx z,?_,?_⟩
        · change W.rims (idx.symm (idx z)) _
          rw [idx.symm_apply_apply]
          exact (through z _ x sample).mp hz
        · simp only [faceName,idx.symm_apply_apply]
      · rintro ⟨b,hb,rfl⟩
        exact ⟨idx.symm b,(through _ _ x sample).mpr hb,rfl⟩
    have count := (PlanarOriginalSingleRim.single_iff_rim d j N hn P H home hold graph c o within
      (w.edge a).val x sample inOld inDisk).2
    rw [eq] at count
    refine (single_fibre w (fun f e => W.rims (idx.symm f) e) uses uniq a).trans (Iff.trans ?_ count)
    constructor
    · rintro sub _ ⟨f,hf,rfl⟩ _ ⟨g,hg,rfl⟩
      exact congrArg faceName (sub hf hg)
    · intro sub f hf g hg
      exact ni (sub (mem_image_of_mem faceName hf) (mem_image_of_mem faceName hg))
  refine ⟨s,J,idx,w,same,starts,edges,uses,uniq,crit,?_⟩
  intro a
  constructor
  · intro one
    apply extend_to_ends d j _ H _ (rim_closed P c)
    · exact home.isPiecewiseAffineOn.continuousOn.mono ((faceHas a).trans ((A d).faces_in j _))
    · exact fun x hx => (crit a x hx).mp one
  · intro all
    obtain ⟨x,hx⟩ := sampled d j (w.edge a).val
    exact (crit a x hx).mpr (all (mem_image_of_mem H hx.symm.subset))

end RauzyN4.PlanarOriginalBoundaryFlags
