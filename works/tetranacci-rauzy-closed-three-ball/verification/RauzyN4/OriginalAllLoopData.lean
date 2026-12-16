import RauzyN4.BoundedLoopCarrier
import RauzyN4.CofaceChildClosure
import RauzyN4.PositiveCofaceKeyConnections

/-! The index set consists of ALL continuous loops in the 1220 ORIGINAL
coface carriers. It is deliberately discrete and need not be finite. Uniform
boundedness follows from the finite carrier atlas, not from regularity of loops. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1
open Cofaces Cofaces.Faces
set_option maxHeartbeats 4000000
abbrev CoId := Fin 1220
abbrev K (i : CoId) : Set R4 := carrier (Cofaces.Table.row i).members

theorem carrier_plane (L : Cells) : carrier L ⊆ stablePlane := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  exact placed_plane c hx

theorem carrier_mono {A B : Cells} (h : ∀ c ∈ A,c ∈ B) : carrier A ⊆ carrier B := by
  intro x hx
  obtain ⟨c,hc,hx⟩ := mem_iUnion₂.mp hx
  exact mem_iUnion₂.mpr ⟨c,h c hc,hx⟩

theorem carrier_shift (b : Z4) (L : Cells) :
    carrier (shiftCells b L)=vectorTranslate (proj b) '' carrier L := by
  ext x
  constructor
  · intro hx
    obtain ⟨c,hc,z,hz,hzx⟩ := mem_iUnion₂.mp hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    refine ⟨proj d.2+z,mem_iUnion₂.mpr ⟨d,hd,z,hz,rfl⟩,?_⟩
    change proj b+(proj d.2+z)=x
    change proj (b+d.2)+z=x at hzx
    simpa only [proj_add,add_assoc] using hzx
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨c,hc,z,hz,hzy⟩ := mem_iUnion₂.mp hy
    apply mem_iUnion₂.mpr
    refine ⟨(c.1,b+c.2),List.mem_map.mpr ⟨c,hc,rfl⟩,z,hz,?_⟩
    change proj (b+c.2)+z=proj b+y
    change proj c.2+z=y at hzy
    rw [proj_add,add_assoc,hzy]

theorem K_compact (i : CoId) : IsCompact (K i) := carrier_compact _
theorem K_nonempty (i : CoId) : (K i).Nonempty := (Cofaces.Table.row i).original_carrier_pathConnected.nonempty

theorem uniform_carrier_bound : ∃ B : ℝ,0<B ∧ ∀ i : CoId,∀ x ∈ K i,‖x‖≤B := by
  have hc : IsCompact (⋃ i : CoId,K i) := isCompact_iUnion K_compact
  obtain ⟨B,hB,h⟩ := hc.isBounded.exists_pos_norm_le
  exact ⟨B,hB,fun i x hx => h x (mem_iUnion.mpr ⟨i,hx⟩)⟩

def atlasBound : ℝ := Classical.choose uniform_carrier_bound
theorem atlasBound_pos : 0<atlasBound := (Classical.choose_spec uniform_carrier_bound).1
theorem atlasBound_le (i : CoId) (x : R4) (hx : x ∈ K i) : ‖x‖≤atlasBound :=
  (Classical.choose_spec uniform_carrier_bound).2 i x hx

structure LoopIndex where
  row : CoId
  base : K row
  loop : Path base base

instance : TopologicalSpace LoopIndex := ⊥
instance : DiscreteTopology LoopIndex := ⟨rfl⟩

def boundary : AllLoopFill.BoundaryData LoopIndex where
  base s := s.base.val
  base_plane s := carrier_plane _ s.base.property
  loop s := s.loop.map continuous_subtype_val
  loop_plane s t := carrier_plane _ (s.loop t).property
  bound := atlasBound
  bound_nonneg := atlasBound_pos.le
  loop_bound s t := atlasBound_le s.row (s.loop t).val (s.loop t).property

/-- A child inclusion ALWAYS has a full factor H. No existing contraction
of that child is requested: its arbitrary original loop is another index. -/
def carriers : AllLoopFill.Carriers LoopIndex where
  K s := K s.row
  compact s := K_compact s.row
  nonempty s := K_nonempty s.row
  plane s := carrier_plane _
  bound := atlasBound
  bound_nonneg := atlasBound_pos.le
  norm_le s := atlasBound_le s.row
  child s t l := branchAffine l '' K t.row ⊆ K s.row
  child_subset _ _ _ h := h

theorem normalized_child_subset (i j : CoId) (b : Z4) (B : Cells)
    (hB : ∀ c ∈ B,c ∈ (Cofaces.Table.row i).expanded)
    (he : sameCells B (shiftCells b (Cofaces.Table.row j).members)) :
    branchAffine (integerM b) '' K j ⊆ K i := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := hx
  rw [K,(Cofaces.Table.row i).original_complete_expansion]
  refine ⟨proj b+y,?_,?_⟩
  · apply carrier_mono hB
    rw [carrier_same he,carrier_shift]
    exact ⟨y,hy,rfl⟩
  · change H (proj b+y)=proj (integerM b)+H y
    rw [H_add,proj_integerM]

/-- Reindex any actual loop in a normalized full coface carrier. The entire
loop is retained, with its actual parameter, not approximated by graph edges. -/
def normalizedLoop (j : CoId) (b : Z4) {x : R4} (p : Path x x)
    (hp : ∀ t,p t ∈ vectorTranslate (proj b) '' K j) : LoopIndex where
  row := j
  base := ⟨x-proj b,by
    obtain ⟨y,hy,he⟩ := hp 0
    have hx : proj b+y=x := by
      change proj b+y=p 0 at he
      rwa [Path.source] at he
    rwa [← hx,add_sub_cancel_left]⟩
  loop := {
    toFun t := ⟨p t-proj b,by
      obtain ⟨y,hy,he⟩ := hp t
      have hx : proj b+y=p t := he
      rwa [← hx,add_sub_cancel_left]⟩
    continuous_toFun := (p.continuous.sub continuous_const).subtype_mk _
    source' := Subtype.ext (congrArg (fun x : R4 => x-proj b) p.source)
    target' := Subtype.ext (congrArg (fun x : R4 => x-proj b) p.target) }

end RauzyN4.Coloured.Common.OriginalLC1
