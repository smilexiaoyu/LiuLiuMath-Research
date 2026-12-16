import RauzyN4.PlanarPatchEditChain

/-! Realize the labelled rectangle forest, one cut at a time, on the full
shared patch. The exact current set of ports accounts for both sides of
each old edge and all endpoints created by preceding cuts. -/
noncomputable section
open Set DifferentialGeometry.Topology DifferentialGeometry.Topology.PiecewiseLinear
namespace RauzyN4.PlanarMarkedForestReplay
open PlanarMesh PlanarTaggedRectangleExecution PlanarStaggeredCutFreshness
open PlanarCurrentRectanglePorts PlanarGlobalGridForest PlanarPatchEditChain

variable {F E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {m : ℕ}
set_option autoImplicit false

def imageLabel (q : F → (ℝ×ℝ)→E) (z : Label F) : Set E := q z.1 '' z.2

def endSet (q : F → (ℝ×ℝ)→E) (G : F → SquareGrid m) (k : Key F m) : Set E :=
  range (fun b => q k.1 (endpoint (G k.1) k.2 b))

def used (q : F → (ℝ×ℝ)→E) (G : F → SquareGrid m) (old : Set E) (past : Set (Key F m)) :=
  old ∪ ⋃ h : past, endSet q G h.val

private theorem add_used (q : F → (ℝ×ℝ)→E) (G : F → SquareGrid m) (old : Set E)
    (past : Set (Key F m)) (k : Key F m) :
    used q G old (insert k past)=used q G old past ∪ endSet q G k := by
  ext x
  constructor
  · rintro (hx|hx)
    · exact Or.inl (Or.inl hx)
    · obtain ⟨⟨a,ha⟩,h⟩ := mem_iUnion.mp hx
      rcases Set.mem_insert_iff.mp ha with rfl|inPast
      · exact Or.inr h
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨a,inPast⟩,h⟩))
  · rintro ((hx|hx)|hk)
    · exact Or.inl hx
    · obtain ⟨a,h⟩ := mem_iUnion.mp hx
      exact Or.inr (mem_iUnion.mpr ⟨⟨a.val,Set.mem_insert_of_mem _ a.property⟩,h⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨k,Set.mem_insert _ _⟩,hk⟩)

private theorem seam_ends (q : F → (ℝ×ℝ)→E) (G : F → SquareGrid m) (k : Key F m) :
    q k.1 '' ((operation (G k.1) k.2).segment ∩ frontier (operation (G k.1) k.2).parent) =
      endSet q G k := by
  rw [tagged_ends,Set.image_pair]
  ext x
  constructor
  · rintro (h|h)
    · exact ⟨false,h.symm⟩
    · exact ⟨true,h.symm⟩
  · rintro ⟨b,rfl⟩
    cases b <;> simp

def legal (q : F → (ℝ×ℝ) → E) (T : MeshPatch E) (z : Label F) : Prop :=
  IsPolyhedron z.2 ∧ z.2 ⊆ squareDomain ∧ q z.1 '' corners z.2 ⊆ T.ports

/-- The only inputs about the grid are its pointwise rectangular charts
and the finite choice of fresh levels. All current disks, new side witnesses
and next drawings are obtained from actual edits. -/
theorem replay (hm : 0< m) (q : F → (ℝ×ℝ)→E) (G : F → SquareGrid m)
    (rootDisk : F → Set E) (charts : ∀f, IsPLHomeomorphOn (q f) squareDomain (rootDisk f))
    (st : ∀f, PlanarGridPorts.staggered (G f)) (old : Set E)
    (avoid : ∀f, Disjoint (PlanarGridPorts.ports (q f) (G f)) old)
    (apart : ∀f g, f≠g → Disjoint (PlanarGridPorts.ports (q f) (G f)) (PlanarGridPorts.ports (q g) (G g)))
    {S out : Multiset (Label F)} {keys : List (Key F m)}
    (forest : Forest (parent G) (left G) (right G) S keys out) :
    ∀ (T : MeshPatch E) (past : Set (Key F m)),
      disks T = S.map (imageLabel q) → T.ports=used q G old past →
      (∀z∈S,legal q T z) → keys.Nodup → (∀k∈keys, k∉past) →
      ∃R : MeshPatch E, Chain T keys.length R ∧ disks R=out.map (imageLabel q) := by
  induction forest with
  | done S =>
      intro T past bag _ _ _ _
      exact ⟨T,.done T,bag⟩
  | @next k s keys out _ ih =>
      intro T past bag oldPorts laws nd unspent
      let op := operation (G k.1) k.2
      have pk : parent G k ∈ ({parent G k} + s : Multiset (Label F)) := by simp
      obtain ⟨poly,inc,marked⟩ := laws (parent G k) pk
      have mem : imageLabel q (parent G k) ∈ disks T := by
        rw [bag]
        exact Multiset.mem_map.mpr ⟨_,pk,rfl⟩
      obtain ⟨c,eqC⟩ := (disk_mem T _).mp mem
      have eqDisk : T.X.disk c = q k.1 '' op.parent := eqC
      have hqD : IsPLHomeomorphOn (q k.1) op.parent (T.X.disk c) := by
        rw [eqDisk]
        exact (charts k.1).restrict poly inc
      have ee : q k.1 '' (op.segment∩frontier op.parent) = endSet q G k := seam_ends q G k
      have fresh : Disjoint (q k.1 '' (op.segment ∩ frontier op.parent)) T.ports := by
        rw [ee,oldPorts]
        apply disjoint_left.mpr
        rintro _ ⟨b,rfl⟩
        exact fresh_from_prior hm q G (fun f => (charts f).bijOn.injOn) st old avoid apart past
          (unspent k (List.mem_cons_self ..)) b
      obtain ⟨N⟩ := PlanarRectangleWhereEnds.step op.edit T c (q k.1) hqD marked fresh
      obtain ⟨Y⟩ := PlanarTargetRectangle.rectangle_data op.edit
      have union := op.edit.exact_sets.1
      have inter := op.edit.exact_sets.2
      have ileft : op.left⊆op.parent := Set.subset_union_left.trans union.subset
      have iright : op.right⊆op.parent := Set.subset_union_right.trans union.subset
      have iseg : op.segment⊆op.parent := inter.symm.subset.trans (inter_subset_left.trans ileft)
      have cf := Y.parent.isPolyhedron.isClosed.frontier_subset
      have rim : q k.1 '' frontier op.parent=T.rim c := by
        obtain ⟨r,hr⟩ := Y.parent
        rw [←BingMarkedSquareCharts.planar_chart_rim hr,←image_comp]
        exact (hr.trans hqD).image_stdSimplexBoundary_congr (T.X.chart_pl c)
      have newEnds : {N.b.curve 0,N.b.curve 1}=endSet q G k := calc
        _ = (N.b.curve '' Icc 0 1) ∩ T.rim N.b.c := N.b.boundary.symm
        _ = (q k.1 '' op.segment) ∩ (q k.1 '' frontier op.parent) := by rw [N.seam,N.parent,rim]
        _ = q k.1 '' (op.segment ∩ frontier op.parent) := (hqD.bijOn.injOn.image_inter iseg cf).symm
        _ = _ := ee
      have nports : N.next.ports=T.ports∪endSet q G k := by rw [N.ports,newEnds]
      have portsNext : N.next.ports=used q G old (insert k past) := by
        rw [nports,oldPorts,add_used]
      have nb : disks N.next=({left G k}+{right G k}+s).map (imageLabel q) := by
        have equal : disks N.next + {T.X.disk c} =
            ({left G k}+{right G k}+s).map (imageLabel q) + {T.X.disk c} := calc
          _ = disks T + {q k.1 '' op.left} + {q k.1 '' op.right} := next_disks N
          _ = _ := by
            rw [bag,eqC]
            simp only [Multiset.map_add,Multiset.map_singleton]
            change ({imageLabel q (parent G k)}+s.map (imageLabel q)) + {imageLabel q (left G k)} +
              {imageLabel q (right G k)} = (({imageLabel q (left G k)}+{imageLabel q (right G k)})+
                s.map (imageLabel q))+{imageLabel q (parent G k)}
            ac_rfl
        exact add_right_cancel equal
      have cb : q k.1 '' (corners op.left ∪ corners op.right) ⊆ N.next.ports := by
        intro x hx
        obtain ⟨v,hv,rfl⟩ := hx
        rw [nports]
        rcases child_corners op.edit hv with h|h
        · exact Or.inl (marked (mem_image_of_mem _ h))
        · exact Or.inr (ee.subset (mem_image_of_mem _ h))
      have lawNext : ∀z∈({left G k}+{right G k}+s : Multiset (Label F)),legal q N.next z := by
        intro z hz
        simp only [Multiset.mem_add,Multiset.mem_singleton] at hz
        rcases hz with ((rfl|rfl)|hs)
        · exact ⟨(Y.children false).isPolyhedron,ileft.trans inc,(image_mono subset_union_left).trans cb⟩
        · exact ⟨(Y.children true).isPolyhedron,iright.trans inc,(image_mono subset_union_right).trans cb⟩
        · obtain ⟨zp,zi,zc⟩ := laws z (Multiset.mem_add.mpr (Or.inr hs))
          exact ⟨zp,zi,zc.trans (Set.subset_union_left.trans nports.symm.subset)⟩
      have nd' := List.nodup_cons.mp nd
      have nextFresh : ∀u∈keys,u∉insert k past := by
        intro u hu hu'
        rcases Set.mem_insert_iff.mp hu' with rfl|inPast
        · exact nd'.1 hu
        · exact unspent _ (List.mem_cons_of_mem _ hu) inPast
      obtain ⟨R,C,finish⟩ := ih N.next (insert k past) nb portsNext lawNext nd'.2 nextFresh
      exact ⟨R,.step N.b N.carrier N.graph N.ports N.labels C,finish⟩

end RauzyN4.PlanarMarkedForestReplay
