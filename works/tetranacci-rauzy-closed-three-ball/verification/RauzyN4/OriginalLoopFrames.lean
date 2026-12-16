import RauzyN4.OriginalLoopExpansion
import RauzyN4.UnionKeyTransport

/-! Each original point is joined inside one actual child to that child's
graph root. Segments in a positive open coface use finite original-key words
between these roots. Shared sample points use exactly the SAME spoke. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4.Coloured.Common.OriginalLC1.Expanded
open Cofaces Cofaces.Shared KeyWords
set_option maxHeartbeats 5000000
variable {i : CoId} (E : Expanded i)

def rootKey (x : E.Y) : Z4 := nodeNum (E.hit x).val 0

theorem root_vertex (x : E.Y) : KeyWords.VertexIn E.certificate.raw.members (E.rootKey x) :=
  ⟨(E.hit x).val,(E.hit x).property,Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

def anchor (x : E.Y) : UnionGraphs.V :=
  Classical.choose (UnionCertificate.vertex_represented E.certificate (E.rootKey x) (E.root_vertex x))

theorem anchor_num (x : E.Y) : E.certificate.raw.num (E.anchor x)=E.rootKey x :=
  (Classical.choose_spec (UnionCertificate.vertex_represented E.certificate (E.rootKey x) (E.root_vertex x))).1

theorem anchor_canonical (x : E.Y) : E.certificate.raw.stemTarget (E.anchor x)=E.anchor x :=
  (Classical.choose_spec (UnionCertificate.vertex_represented E.certificate (E.rootKey x) (E.root_vertex x))).2

theorem anchor_member (x : E.Y) : (E.certificate.point (E.anchor x)).val ∈ placed (E.hit x).val := by
  change Kernel.rationalPoint (E.certificate.raw.num (E.anchor x)) ∈ _
  rw [E.anchor_num]
  exact node_in_member _ 0

theorem spoke_exists (x : E.Y) :
    ∃ p : Path x.val (E.certificate.point (E.anchor x)).val,∀ t,p t ∈ placed (E.hit x).val :=
  (placed_pathConnected (E.hit x).val).joinedIn x.val (E.hit_has x)
    (E.certificate.point (E.anchor x)).val (E.anchor_member x)

def spoke (x : E.Y) : Path x (E.certificate.point (E.anchor x)) where
  toFun t := ⟨Classical.choose (E.spoke_exists x) t,mem_iUnion₂.mpr
    ⟨(E.hit x).val,(E.hit x).property,Classical.choose_spec (E.spoke_exists x) t⟩⟩
  continuous_toFun := (Classical.choose (E.spoke_exists x)).continuous.subtype_mk _
  source' := Subtype.ext (Classical.choose (E.spoke_exists x)).source
  target' := Subtype.ext (Classical.choose (E.spoke_exists x)).target

theorem spoke_member (x : E.Y) (t : unitInterval) : (E.spoke x t).val ∈ placed (E.hit x).val :=
  Classical.choose_spec (E.spoke_exists x) t

theorem spoke_coface (B : E.Label) {x : E.Y} (hx : x ∈ E.openLabel B) (t : unitInterval) :
    (E.spoke x t).val ∈ carrier (E.cells B) :=
  mem_iUnion₂.mpr ⟨(E.hit x).val,E.hit_in_label B hx,E.spoke_member x t⟩

abbrev Subdivision {a : E.Y} (p : Path a a) := LoopSubdivision.CoverSubdivision p.toContinuousMap E.openLabel

def subdivision {a : E.Y} (p : Path a a) : E.Subdivision p :=
  Classical.choice (LoopSubdivision.exists_subdivision p.toContinuousMap E.openLabel E.openLabel_isOpen
    (fun t => E.openLabel_cover (p t)))

variable {a : E.Y} {p : Path a a} (D : E.Subdivision p)

abbrev sample (k : ℕ) : E.Y := p.toContinuousMap (D.time k)

theorem sample_start (k : ℕ) : E.sample D k ∈ E.openLabel (D.label k) :=
  D.covers k _ ⟨le_rfl,D.monotone (Nat.le_succ k)⟩

theorem sample_end (k : ℕ) : E.sample D (k+1) ∈ E.openLabel (D.label k) :=
  D.covers k _ ⟨D.monotone (Nat.le_succ k),le_rfl⟩

def connection (k : ℕ) : KeyWords.Connection (E.cells (D.label k))
    (E.rootKey (E.sample D k)) (E.rootKey (E.sample D (k+1))) :=
  KeyWords.connect _ (E.cells_recognized (D.label k)) _ _
    (E.hit_in_label _ (E.sample_start D k)) (E.hit_in_label _ (E.sample_end D k))

def bridgeWord (k : ℕ) : UnionGraphs.W :=
  (E.connection D k).word.map (fun b => (UnionCertificate.slot E.certificate b.1,b.2))

theorem connection_supported (k : ℕ) :
    KeyWords.Supported E.certificate.raw.members (E.connection D k).word := by
  intro b hb
  obtain ⟨c,hc,hk⟩ := (E.connection D k).supported b hb
  exact ⟨c,E.cells_subset (D.label k) c hc,hk⟩

theorem bridgeCheck (k : ℕ) : E.certificate.raw.check
    (E.anchor (E.sample D k)) (E.anchor (E.sample D (k+1))) (E.bridgeWord D k)=true := by
  rw [← E.certificate.checked_binding]
  exact UnionCertificate.checked_transport E.certificate _ _ _ (E.connection D k).checked
    (E.connection_supported D k) _ _ (E.anchor_num _) (E.anchor_num _)
    (E.anchor_canonical _) (E.anchor_canonical _)

def bridge (k : ℕ) : Path (E.certificate.point (E.anchor (E.sample D k)))
    (E.certificate.point (E.anchor (E.sample D (k+1)))) :=
  E.certificate.path _ _ (E.bridgeWord D k) (E.bridgeCheck D k)

theorem bridge_coface (k : ℕ) (t : unitInterval) : (E.bridge D k t).val ∈ carrier (E.cells (D.label k)) := by
  have h := UnionCertificate.mapped_word_values E.certificate _ _ _ (E.connection D k).checked
    (E.connection_supported D k) _ _ (E.anchor_num _) (E.anchor_num _)
    (E.anchor_canonical _) (E.anchor_canonical _) t
  change (E.bridge D k t).val=_ at h
  rw [h]
  apply KeyWords.word_mem _ _ _ (E.connection D k).checked _ (E.connection D k).supported
  exact ⟨(E.hit (E.sample D k)).val,E.hit_in_label _ (E.sample_start D k),
    Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩⟩

def replacement (k : ℕ) : Path (E.sample D k) (E.sample D (k+1)) :=
  ((E.spoke (E.sample D k)).trans (E.bridge D k)).trans (E.spoke (E.sample D (k+1))).symm

theorem replacement_coface (k : ℕ) (t : unitInterval) : (E.replacement D k t).val ∈ carrier (E.cells (D.label k)) := by
  unfold replacement
  simp only [Path.trans_apply]
  split_ifs
  · exact E.spoke_coface _ (E.sample_start D k) _
  · exact E.bridge_coface D k _
  · exact E.spoke_coface _ (E.sample_end D k) _

end RauzyN4.Coloured.Common.OriginalLC1.Expanded
