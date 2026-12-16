import RauzyN4.UnionGraphContractions

/-! Finite words on physical original keys. Every point and parameter of a
word is retained; a complete finite union certificate can contract any such
supported closed word, independent of duplicate vertex slots. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.KeyWords
open Cofaces Cofaces.Shared PathWords
set_option maxHeartbeats 5000000

abbrev Word := PathWords.Word Key
abbrev graph : PathWords.Graph Z4 Key R4 where
  point := Kernel.rationalPoint
  source k := keyEnd k 0
  target k := keyEnd k 1
  edge := keyPath

def Supported (L : Cells) (w : Word) : Prop := ∀ a ∈ w,∃ c ∈ L,a.1 ∈ edgeKeys c
def VertexIn (L : Cells) (q : Z4) : Prop := ∃ c ∈ L,q ∈ vertexKeys c

theorem vertex_mem {L : Cells} {q : Z4} (h : VertexIn L q) : Kernel.rationalPoint q ∈ carrier L := by
  obtain ⟨c,hc,hq⟩ := h
  exact mem_iUnion₂.mpr ⟨c,hc,vertexKey_in_member hq⟩

theorem word_mem {L : Cells} (q z : Z4) (w : Word) (h : PathWords.checked graph q z w=true)
    (hq : VertexIn L q) (hw : Supported L w) (t : unitInterval) :
    PathWords.path graph q z w h t ∈ carrier L := by
  apply PathWords.path_mem graph q z w h (vertex_mem hq)
  intro a ha t
  obtain ⟨c,hc,hk⟩ := hw a ha
  exact mem_iUnion₂.mpr ⟨c,hc,keyValue_in_member hk t⟩

namespace UnionCertificate
open UnionGraphs
variable (C : UnionGraphs.Certificate)

def slot (k : Key) : E := if h : ∃ e : E,C.raw.key e=k then Classical.choose h else 0

theorem slot_key {k : Key} (hk : ∃ e : E,C.raw.key e=k) : C.raw.key (slot C k)=k := by
  simp only [slot,dif_pos hk]
  exact Classical.choose_spec hk

theorem supported_slot (w : Word) (h : Supported C.raw.members w) (a : Key × Bool) (ha : a ∈ w) :
    C.raw.key (slot C a.1)=a.1 := by
  obtain ⟨c,hc,hk⟩ := h a ha
  obtain ⟨e,_,he⟩ := Finset.mem_image.mp hk
  have hh := C.member_edge_exists c hc e
  rw [he] at hh
  exact slot_key C hh

theorem canonical_idempotent (v : V) : C.raw.stemTarget (C.raw.stemTarget v)=C.raw.stemTarget v :=
  C.node_unique _ _ (C.trees.1 v).2

theorem oriented_canonical (a : E × Bool) :
    C.raw.stemTarget (PathWords.start C.graph a)=PathWords.start C.graph a ∧
    C.raw.stemTarget (PathWords.stop C.graph a)=PathWords.stop C.graph a := by
  rcases a with ⟨e,b⟩
  cases b
  · exact ⟨(C.trees.2.2.1 e).2.1,(C.trees.2.2.1 e).1⟩
  · exact ⟨(C.trees.2.2.1 e).1,(C.trees.2.2.1 e).2.1⟩

theorem oriented_nums (a : Key × Bool) (h : C.raw.key (slot C a.1)=a.1) :
    C.raw.num (PathWords.start C.graph (slot C a.1,a.2))=PathWords.start graph a ∧
    C.raw.num (PathWords.stop C.graph (slot C a.1,a.2))=PathWords.stop graph a := by
  have he := C.geometry.2.1 (slot C a.1)
  rw [h] at he
  rcases a with ⟨k,b⟩
  cases b
  · exact ⟨he.2,he.1⟩
  · exact he

theorem checked_transport (q z : Z4) (w : Word) (h : PathWords.checked graph q z w=true)
    (hs : Supported C.raw.members w) (v u : V)
    (hv : C.raw.num v=q) (hu : C.raw.num u=z)
    (hcv : C.raw.stemTarget v=v) (hcu : C.raw.stemTarget u=u) :
    PathWords.checked C.graph v u (w.map (fun a => (slot C a.1,a.2)))=true := by
  induction w generalizing q v with
  | nil =>
    have hqz : q=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).2
    have hnum : C.raw.num v=C.raw.num u := hv.trans (hqz.trans hu.symm)
    have he := C.node_unique v u hnum
    rw [hcv,hcu] at he
    subst u
    exact PathWords.checked_nil C.graph v
  | cons a w ih =>
    have hk := supported_slot C (a::w) hs a (by simp)
    have hn := oriented_nums C a hk
    have hc := oriented_canonical C (slot C a.1,a.2)
    have hstart := PathWords.checked_start graph h
    have he := C.node_unique v (PathWords.start C.graph (slot C a.1,a.2))
      (hv.trans (hstart.trans hn.1.symm))
    rw [hcv,hc.1] at he
    have ht := ih (PathWords.stop graph a) (PathWords.checked_tail graph h)
      (fun b hb => hs b (List.mem_cons_of_mem a hb))
      (PathWords.stop C.graph (slot C a.1,a.2)) hn.2 hc.2
    rw [he]
    change PathWords.checked C.graph (PathWords.start C.graph (slot C a.1,a.2)) u
      ([(slot C a.1,a.2)]++w.map (fun a => (slot C a.1,a.2)))=true
    exact PathWords.checked_append C.graph (PathWords.checked_single C.graph _) ht

theorem vertex_represented (q : Z4) (hq : VertexIn C.raw.members q) :
    ∃ v : V,C.raw.num v=q ∧ C.raw.stemTarget v=v := by
  obtain ⟨c,hc,qc⟩ := hq
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp qc
  have he := FillingData.geometry_checked (FillingData.library c.1) |>.2.2 j
  let e := FillingData.vertexEdge (FillingData.library c.1) j
  let side := FillingData.vertexSide (FillingData.library c.1) j
  have hendpoint : keyEnd (edgeKey c e) side=q := by
    rw [← hj,nodeNum,edgeKey,keyEnd]
    have hh := congrArg (fun x : Z4 => (3:ℤ) • c.2+x) he
    simp only [FillingData.physicalEndpoint,library_unscaled,Bool.false_eq_true,ite_false] at hh
    simpa only [smul_add,add_assoc] using hh.symm
  obtain ⟨a,ha⟩ := C.member_edge_exists c hc e
  let v : V := if side=0 then C.raw.source a else C.raw.target a
  have hv : C.raw.num v=q := by
    have hh := C.geometry.2.1 a
    rw [ha] at hh
    by_cases hs : side=0
    · change C.raw.num (if side=0 then C.raw.source a else C.raw.target a)=q
      rw [if_pos hs]
      exact hh.1.trans (by simpa only [hs] using hendpoint)
    · have hs1 : side=1 := by omega
      change C.raw.num (if side=0 then C.raw.source a else C.raw.target a)=q
      rw [if_neg hs]
      exact hh.2.trans (by simpa only [hs1] using hendpoint)
  exact ⟨C.raw.stemTarget v,(C.trees.1 v).2.trans hv,canonical_idempotent C v⟩

theorem map_back (w : Word) (hw : Supported C.raw.members w) :
    (w.map (fun a => (slot C a.1,a.2))).map (fun a => (C.raw.key a.1,a.2))=w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [List.map_cons]
    rw [supported_slot C (a::w) hw a (by simp)]
    congr 1
    exact ih (fun b hb => hw b (List.mem_cons_of_mem a hb))

/-- No graph lift of an arbitrary geometric loop is assumed. This theorem
only contracts a supplied, checked finite word on complete original keys. -/
theorem key_word_null (q : Z4) (w : Word) (h : PathWords.checked graph q q w=true)
    (hq : VertexIn C.raw.members q) (hw : Supported C.raw.members w) :
    ∃ H : (PathWords.path graph q q w h).Homotopy (Path.refl (Kernel.rationalPoint q)),
      ∀ x,H x ∈ carrier C.raw.members := by
  obtain ⟨v,hv,hcv⟩ := vertex_represented C q hq
  let u := w.map (fun a => (slot C a.1,a.2))
  have hu := checked_transport C q q w h hw v v hv hv hcv hcv
  have eqw : u.map (fun a => (C.raw.key a.1,a.2))=w := map_back C w hw
  have hback : PathWords.checked graph q q (u.map (fun a => (C.raw.key a.1,a.2)))=true := by rwa [eqw]
  have hp : (C.path v v u (by rwa [C.checked_binding] at hu)).map continuous_subtype_val=
      (PathWords.path graph q q w h).cast (congrArg Kernel.rationalPoint hv) (congrArg Kernel.rationalPoint hv) := by
    apply Path.ext
    funext t
    have hkey : ∀ e s,graph.edge (C.raw.key e) s=((C.graph.edge e s):R4) := fun _ _ => rfl
    have hh := path_values_map C.graph graph C.raw.key Subtype.val hkey v v q q u hu hback
      (congrArg Kernel.rationalPoint hv).symm t
    have hwpath := PathWords.path_word_congr graph q q hback h eqw
    exact hh.symm.trans (congrArg (fun p => p t) hwpath)
  obtain ⟨H⟩ := C.every_word_null v u (by rwa [C.checked_binding] at hu)
  let H' := H.map (⟨Subtype.val,continuous_subtype_val⟩ : C(C.Carrier,R4))
  have heq : Kernel.rationalPoint q=(C.point v).val := (congrArg Kernel.rationalPoint hv).symm
  let out := H'.pathCast heq heq
  have hzero : ((C.path v v u (by rwa [C.checked_binding] at hu)).map continuous_subtype_val).cast heq heq=
      PathWords.path graph q q w h := by
    rw [hp]
    apply Path.ext
    funext t
    rfl
  have hone : ((Path.refl (C.point v)).map continuous_subtype_val).cast heq heq=
      Path.refl (Kernel.rationalPoint q) := by apply Path.ext; funext t; exact heq.symm
  exact ⟨out.cast hzero hone,fun x => (H x).property⟩

end UnionCertificate
end RauzyN4.Coloured.Common.KeyWords
