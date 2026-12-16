import RauzyN4.PlanarOriginalRegionalTrace

/-! Replace one whole region after the two endpoints have been inserted
as shared ports. Other cells incident to either endpoint retain the
same common side data. -/
noncomputable section
open Set DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarTargetDiskEdit
open PlanarMesh PlanarOriginalRegionalTrace

set_option autoImplicit false
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

structure Geometry (T : MeshPatch E) (c : T.C) where
  a : ℝ → E
  arc : IsPLHomeomorphOn a (Icc 0 1) (a '' Icc 0 1)
  half : Bool → Set E
  chart : Bool → (Fin 3 → ℝ) → E
  charts : ∀ b, IsPLHomeomorphOn (chart b) (stdSimplex ℝ (Fin 3)) (half b)
  cover : half false ∪ half true = T.X.disk c
  both : half false ∩ half true = a '' Icc 0 1
  rim : ∀ b, chart b '' stdSimplexBoundary 2 = (half b ∩ T.rim c) ∪ a '' Icc 0 1
  proper : (a '' Icc 0 1) ∩ T.rim c = {a 0,a 1}
  ends : a 0 ∈ T.ports ∧ a 1 ∈ T.ports

variable {T : MeshPatch E} {c : T.C}

private theorem side_rim (i : T.I) (h : T.rims c i) : T.X.side i ⊆ T.rim c := by
  rw [MeshPatch.rim,T.X.rim]
  exact subset_iUnion (fun j : {j : T.I // T.rims c j} => T.X.side j.val) ⟨i,h⟩

private theorem graph_disk (c : T.C) : T.graph ∩ T.X.disk c ⊆ T.rim c := by
  rintro x ⟨h,hc⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp h
  obtain ⟨b,hb⟩ := T.used i
  by_cases eq : c=b
  · subst b
    exact side_rim i hb hi
  exact T.X.disk_inter c b eq ⟨hc,T.rim_disk b (side_rim i hb hi)⟩

theorem Geometry.half_in (M : Geometry T c) (b : Bool) : M.half b ⊆ T.X.disk c := by
  rw [←M.cover]
  cases b <;> first | exact subset_union_left | exact subset_union_right

theorem Geometry.seam_in (M : Geometry T c) (b : Bool) : M.a '' Icc 0 1 ⊆ M.half b := by
  rw [←M.both]
  cases b <;> first | exact inter_subset_left | exact inter_subset_right

private theorem at_endpoint {i : T.I} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hp : T.X.arc i t ∈ T.ports) : ∃ b : Bool, t=portParam b := by
  have h := (edgeGraph T).endpoints i ⟨(T.X.arc_pl i).bijOn.mapsTo ht,hp⟩
  rcases h with h | h
  · exact ⟨false,(T.X.arc_pl i).bijOn.injOn ht (by norm_num : (0:ℝ)∈Icc 0 1) h⟩
  · exact ⟨true,(T.X.arc_pl i).bijOn.injOn ht (by norm_num : (1:ℝ)∈Icc 0 1) h⟩

private theorem mixed (M : Geometry T c) (i : T.I) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1)
    (u : ℝ) (hu : u ∈ Icc (0:ℝ) 1) (eq : T.X.arc i t=M.a u) :
    (∃ b, t=portParam b) ∧ ∃ d, u=portParam d := by
  have p : M.a u ∈ M.a '' Icc 0 1 := ⟨u,hu,rfl⟩
  have ig : M.a u ∈ T.graph := eq ▸ mem_iUnion.mpr ⟨i,(T.X.arc_pl i).bijOn.mapsTo ht⟩
  have rim := graph_disk c ⟨ig,(M.seam_in false).trans (M.half_in false) p⟩
  rcases M.proper.subset ⟨p,rim⟩ with z | o
  · exact ⟨at_endpoint ht ((eq.trans z).symm ▸ M.ends.1),
      false,M.arc.bijOn.injOn hu (by norm_num : (0:ℝ)∈Icc 0 1) z⟩
  · exact ⟨at_endpoint ht ((eq.trans o).symm ▸ M.ends.2),
      true,M.arc.bijOn.injOn hu (by norm_num : (1:ℝ)∈Icc 0 1) o⟩

theorem Geometry.owns (M : Geometry T c) (i : T.I) (ri : T.rims c i) :
    ∃ b, T.X.side i ⊆ M.half b := by
  let Q := T.X.arc i '' Ioo 0 1
  have h := T.X.arc_pl i
  have cq : IsConnected Q := (isConnected_Ioo (zero_lt_one' ℝ)).image _
    (h.isPiecewiseAffineOn.continuousOn.mono Ioo_subset_Icc_self)
  have clo (b : Bool) := (show IsPLBall 2 (M.half b) from ⟨M.chart b,M.charts b⟩).isPolyhedron.isClosed
  have dense : closure Q = T.X.side i := by
    change closure (T.X.arc i '' Ioo 0 1) = _
    rw [←h.image_closure isCompact_Icc Ioo_subset_Icc_self,closure_Ioo zero_ne_one,h.image_eq]
  have sub : Q ⊆ M.half false ∪ M.half true := by
    rw [M.cover]
    exact (image_mono Ioo_subset_Icc_self).trans
      (h.image_eq.subset.trans ((side_rim i ri).trans (T.rim_disk c)))
  by_cases left : Q ⊆ M.half false
  · exact ⟨false,dense.symm.subset.trans (closure_minimal left (clo false))⟩
  by_cases right : Q ⊆ M.half true
  · exact ⟨true,dense.symm.subset.trans (closure_minimal right (clo true))⟩
  obtain ⟨x,xq,xn⟩ := Set.not_subset.mp left
  obtain ⟨y,yq,yn⟩ := Set.not_subset.mp right
  obtain ⟨z,zq,zl,zr⟩ := isPreconnected_closed_iff.mp cq.isPreconnected _ _ (clo false) (clo true)
    sub ⟨y,yq,(sub yq).resolve_right yn⟩ ⟨x,xq,(sub xq).resolve_left xn⟩
  obtain ⟨t,ht,et⟩ := zq
  obtain ⟨u,hu,eu⟩ := M.both.subset ⟨zl,zr⟩
  obtain ⟨⟨b,eb⟩,_⟩ := mixed M i t ⟨ht.1.le,ht.2.le⟩ u hu (et.trans eu.symm)
  cases b
  · exact (ht.1.ne' eb).elim
  · exact (ht.2.ne eb).elim

abbrev NewCell (T : MeshPatch E) (c : T.C) := {v : T.C // v ≠ c} ⊕ Bool
abbrev NewSide (T : MeshPatch E) := T.I ⊕ Unit

def disk (M : Geometry T c) : NewCell T c → Set E
  | .inl old => T.X.disk old.val
  | .inr b => M.half b

def diskChart (M : Geometry T c) : NewCell T c → (Fin 3 → ℝ) → E
  | .inl old => T.X.chart old.val
  | .inr b => M.chart b

def side (M : Geometry T c) : NewSide T → Set E
  | .inl i => T.X.side i
  | .inr _ => M.a '' Icc 0 1

def arc (M : Geometry T c) : NewSide T → ℝ → E
  | .inl i => T.X.arc i
  | .inr _ => M.a

def incident (M : Geometry T c) : NewCell T c → NewSide T → Prop
  | .inl d,.inl i => T.rims d.val i
  | .inl _,.inr _ => False
  | .inr b,.inl i => T.rims c i ∧ T.X.side i ⊆ M.half b
  | .inr _,.inr _ => True

private theorem edit_rim (M : Geometry T c) (v : NewCell T c) :
    diskChart M v '' stdSimplexBoundary 2 = ⋃ i : {i // incident M v i}, side M i.val := by
  cases v with
  | inl d =>
    rw [show diskChart M (.inl d)=T.X.chart d.val from rfl,T.X.rim]
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨.inl i.val,i.property⟩,hi⟩
    · intro h
      obtain ⟨⟨i,ri⟩,xi⟩ := mem_iUnion.mp h
      cases i with
      | inl i => exact mem_iUnion.mpr ⟨⟨i,ri⟩,xi⟩
      | inr _ => exact False.elim ri
  | inr b =>
    rw [show diskChart M (.inr b)=M.chart b from rfl,M.rim]
    ext x
    constructor
    · rintro (⟨xh,xr⟩ | seam)
      · rw [MeshPatch.rim,T.X.rim] at xr
        obtain ⟨i,xi⟩ := mem_iUnion.mp xr
        obtain ⟨k,owns⟩ := M.owns i.val i.property
        by_cases same : k=b
        · exact mem_iUnion.mpr ⟨⟨.inl i.val,i.property,same ▸ owns⟩,xi⟩
        · have seam : x ∈ M.a '' Icc 0 1 := M.both.subset (by
            have xk := owns xi
            cases k <;> cases b <;> simp_all)
          exact mem_iUnion.mpr ⟨⟨.inr (),trivial⟩,seam⟩
      · exact mem_iUnion.mpr ⟨⟨.inr (),trivial⟩,seam⟩
    · intro h
      obtain ⟨⟨i,ri⟩,xi⟩ := mem_iUnion.mp h
      cases i with
      | inl i => exact Or.inl ⟨ri.2 xi,side_rim i ri.1 xi⟩
      | inr _ => exact Or.inr xi

/-- Physical replacement of one disk by its two named children. The new
seam is indexed once for both disks, irrespective of incidence at the two ports. -/
def afterCut (M : Geometry T c) : MeshPatch E := by
  classical
  letI := T.fC
  letI := T.fI
  let ends (i : NewSide T) (b : Bool) := arc M i (portParam b)
  let X : FaceDrawing E ends (incident M) := {
    vertex := id, vertex_inj := Function.injective_id, side := side M, arc := arc M, port := fun _ _ => rfl,
    arc_pl := fun i => by cases i with
      | inl i => exact T.X.arc_pl i
      | inr _ => exact M.arc,
    edge_inter := by
      intro i j ne t ht u hu eq
      cases i with
      | inl i =>
        cases j with
        | inl j => exact T.X.edge_inter i j (fun e => ne (congrArg Sum.inl e)) t ht u hu eq
        | inr _ => exact mixed M i t ht u hu eq
      | inr a =>
        cases j with
        | inl j => exact (mixed M j u hu t ht eq.symm).symm
        | inr b => exact (ne (congrArg Sum.inr (Subsingleton.elim a b))).elim,
    disk := disk M, chart := diskChart M, rim := edit_rim M,
    chart_pl := fun v => by cases v with
      | inl d => exact T.X.chart_pl d.val
      | inr b => exact M.charts b,
    disk_inter := by
      intro v w ne x h
      cases v with
      | inl d =>
        cases w with
        | inl e => exact T.X.disk_inter d.val e.val (fun eq => ne (congrArg Sum.inl (Subtype.ext eq))) h
        | inr b => exact T.X.disk_inter d.val c d.property ⟨h.1,M.half_in b h.2⟩
      | inr b =>
        change x ∈ M.chart b '' stdSimplexBoundary 2
        rw [M.rim]
        cases w with
        | inl e => exact Or.inl ⟨h.1,T.X.disk_inter c e.val e.property.symm ⟨M.half_in b h.1,h.2⟩⟩
        | inr k =>
          apply Or.inr
          apply M.both.subset
          cases b <;> cases k <;> first | exact h | exact ⟨h.2,h.1⟩ | exact (ne rfl).elim }
  refine ⟨E,NewSide T,NewCell T c,inferInstance,inferInstance,ends,incident M,X,?_⟩
  intro i
  cases i with
  | inr _ => exact ⟨.inr false,trivial⟩
  | inl i =>
    obtain ⟨d,hd⟩ := T.used i
    by_cases e : d=c
    · subst d
      obtain ⟨b,hb⟩ := M.owns i hd
      exact ⟨.inr b,hd,hb⟩
    · exact ⟨.inl ⟨d,e⟩,hd⟩

theorem after_carrier (M : Geometry T c) : (afterCut M).carrier = T.carrier := by
  ext x
  constructor
  · intro h
    obtain ⟨v,hv⟩ := mem_iUnion.mp h
    cases v with
    | inl d => exact mem_iUnion.mpr ⟨d.val,hv⟩
    | inr b => exact mem_iUnion.mpr ⟨c,M.half_in b hv⟩
  · intro h
    obtain ⟨d,hd⟩ := mem_iUnion.mp h
    by_cases e : d=c
    · subst d
      rcases M.cover.symm.subset hd with h | h
      · exact mem_iUnion.mpr ⟨.inr false,h⟩
      · exact mem_iUnion.mpr ⟨.inr true,h⟩
    · exact mem_iUnion.mpr ⟨.inl ⟨d,e⟩,hd⟩

theorem after_graph (M : Geometry T c) : (afterCut M).graph = T.graph ∪ M.a '' Icc 0 1 := by
  ext x
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    cases i with
    | inl i => exact Or.inl (mem_iUnion.mpr ⟨i,hi⟩)
    | inr _ => exact Or.inr hi
  · rintro (h | h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨.inl i,hi⟩
    · exact mem_iUnion.mpr ⟨.inr (),h⟩

theorem after_ports (M : Geometry T c) : (afterCut M).ports = T.ports := by
  ext x
  constructor
  · rintro ⟨i,b,rfl⟩
    cases i with
    | inl i => exact ⟨i,b,rfl⟩
    | inr _ => cases b <;> first | exact M.ends.1 | exact M.ends.2
  · rintro ⟨i,b,rfl⟩
    exact ⟨.inl i,b,rfl⟩

theorem after_labels (M : Geometry T c) {B : Set E} (held : FromCells T B) : FromCells (afterCut M) B := by
  classical
  obtain ⟨cs,es,vs,hv,rfl⟩ := held
  let sc : Set (NewCell T c) := {v | match v with | .inl d => d.val ∈ cs | .inr _ => c ∈ cs}
  let se : Set (NewSide T) := Sum.inl '' es
  refine ⟨sc,se,vs,hv.trans (after_ports M).symm.subset,?_⟩
  have dc : (⋃ f : cs, T.X.disk f.val) = ⋃ b : sc, disk M b.val := by
    ext x
    constructor
    · intro h
      obtain ⟨f,hf⟩ := mem_iUnion.mp h
      by_cases e : f.val = c
      · have hc : c ∈ cs := e ▸ f.property
        rcases M.cover.symm.subset (e ▸ hf) with h | h
        · exact mem_iUnion.mpr ⟨⟨.inr false,hc⟩,h⟩
        · exact mem_iUnion.mpr ⟨⟨.inr true,hc⟩,h⟩
      · exact mem_iUnion.mpr ⟨⟨.inl ⟨f.val,e⟩,f.property⟩,hf⟩
    · intro h
      obtain ⟨⟨v,hv⟩,xv⟩ := mem_iUnion.mp h
      cases v with
      | inl f => exact mem_iUnion.mpr ⟨⟨f.val,hv⟩,xv⟩
      | inr b => exact mem_iUnion.mpr ⟨⟨c,hv⟩,M.half_in b xv⟩
  have ec : (⋃ i : es, T.X.side i.val) = ⋃ e : se, side M e.val := by
    ext x
    constructor
    · intro h
      obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨.inl i.val,⟨i.val,i.property,rfl⟩⟩,hi⟩
    · intro h
      obtain ⟨⟨e,i,ie,rfl⟩,hi⟩ := mem_iUnion.mp h
      exact mem_iUnion.mpr ⟨⟨i,ie⟩,hi⟩
  change _ = ((⋃ b : sc, disk M b.val) ∪ (⋃ e : se, side M e.val)) ∪ vs
  rw [dc,ec]

end RauzyN4.PlanarTargetDiskEdit
