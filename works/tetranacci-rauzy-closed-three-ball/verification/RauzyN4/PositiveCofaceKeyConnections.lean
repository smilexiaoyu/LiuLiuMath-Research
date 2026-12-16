import RauzyN4.UnionKeyWords
import RauzyN4.CofaceSharedTable
import RauzyN4.CofaceParentTransport

/-! Finite checked physical-key paths through one common coface vertex.
These are forward original paths, not lifts of arbitrary geometric paths. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.KeyWords
open Cofaces Cofaces.Shared PathWords
set_option maxHeartbeats 5000000

structure Connection (L : Cells) (q z : Z4) where
  word : Word
  checked : PathWords.checked graph q z word=true
  supported : Supported L word

namespace Connection
variable {L : Cells} {q z a : Z4}

def trans (p : Connection L q z) (r : Connection L z a) : Connection L q a where
  word := p.word++r.word
  checked := PathWords.checked_append graph p.checked r.checked
  supported b hb := by
    rcases List.mem_append.mp hb with hb|hb
    · exact p.supported b hb
    · exact r.supported b hb

def symm (p : Connection L q z) : Connection L z q where
  word := FreeGroup.invRev p.word
  checked := PathWords.checked_inverse graph p.checked
  supported b hb := by
    unfold FreeGroup.invRev at hb
    obtain ⟨c,hc,hb⟩ := List.mem_map.mp (List.mem_reverse.mp hb)
    have hc' : c ∈ p.word := hc
    subst b
    exact p.supported c hc'

def mono {M : Cells} (p : Connection L q z) (h : ∀ c ∈ L,c ∈ M) : Connection M q z :=
  ⟨p.word,p.checked,fun b hb => by
    obtain ⟨c,hc,hk⟩ := p.supported b hb
    exact ⟨c,h c hc,hk⟩⟩
end Connection

theorem member_endpoints (c : Cell) (e : FillingData.EdgeSlot) :
    nodeNum c (FillingData.source (FillingData.library c.1) e)=keyEnd (edgeKey c e) 0 ∧
    nodeNum c (FillingData.target (FillingData.library c.1) e)=keyEnd (edgeKey c e) 1 := by
  have he := (FillingData.geometry_checked (FillingData.library c.1)).2.1 e
  constructor
  · have h := congrArg (fun q : Z4 => (3:ℤ) • c.2+q) he.1
    simpa only [nodeNum,keyEnd,edgeKey,FillingData.physicalEndpoint,library_unscaled,
      Bool.false_eq_true,ite_false,smul_add,add_assoc] using h
  · have h := congrArg (fun q : Z4 => (3:ℤ) • c.2+q) he.2
    simpa only [nodeNum,keyEnd,edgeKey,FillingData.physicalEndpoint,library_unscaled,
      Bool.false_eq_true,ite_false,smul_add,add_assoc] using h

theorem member_checked (c : Cell) (v z : FillingData.VertexId) (w : FillingData.EdgeWord)
    (h : FillingData.walkChecked (FillingData.library c.1) v z w=true) :
    PathWords.checked graph (nodeNum c v) (nodeNum c z) (w.map (fun a => (edgeKey c a.1,a.2)))=true := by
  have h' : PathWords.checked (ParentGraphs.graph c.1 false) v z w=true := by rwa [ParentGraphs.checked_binding]
  clear h
  induction w generalizing v with
  | nil =>
    have hvz : v=z := of_decide_eq_true ((Bool.and_eq_true _ _).mp h').2
    subst v
    exact PathWords.checked_nil graph _
  | cons a w ih =>
    have hv := PathWords.checked_start (ParentGraphs.graph c.1 false) h'
    have ht := ih _ (PathWords.checked_tail (ParentGraphs.graph c.1 false) h')
    have he := member_endpoints c a.1
    have hstart : nodeNum c (PathWords.start (ParentGraphs.graph c.1 false) a)=
        PathWords.start graph (edgeKey c a.1,a.2) := by
      rcases a with ⟨e,b⟩;cases b
      · exact he.2
      · exact he.1
    have hstop : nodeNum c (PathWords.stop (ParentGraphs.graph c.1 false) a)=
        PathWords.stop graph (edgeKey c a.1,a.2) := by
      rcases a with ⟨e,b⟩;cases b
      · exact he.1
      · exact he.2
    rw [hstop] at ht
    rw [hv,hstart]
    change PathWords.checked graph (PathWords.start graph (edgeKey c a.1,a.2)) (nodeNum c z)
      ([(edgeKey c a.1,a.2)]++w.map (fun a => (edgeKey c a.1,a.2)))=true
    exact PathWords.checked_append graph (PathWords.checked_single graph _) ht

def memberStem (c : Cell) (q : Z4) (hq : q ∈ vertexKeys c) : Connection [c] (nodeNum c 0) q := by
  let v := Classical.choose (Finset.mem_image.mp hq)
  have hv : nodeNum c v=q := (Classical.choose_spec (Finset.mem_image.mp hq)).2
  let w := FillingData.stemWord (FillingData.library c.1) v
  have hc := member_checked c 0 (FillingData.stemTarget (FillingData.library c.1) v) w
    ((FillingData.tree_checked (FillingData.library c.1)).1 v).1
  have htarget : nodeNum c (FillingData.stemTarget (FillingData.library c.1) v)=q := by
    rw [nodeNum,((FillingData.tree_checked (FillingData.library c.1)).1 v).2]
    exact hv
  refine ⟨w.map (fun a => (edgeKey c a.1,a.2)),by rwa [htarget] at hc,?_⟩
  intro b hb
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hb
  exact ⟨c,by simp,Finset.mem_image.mpr ⟨a.1,Finset.mem_univ _,rfl⟩⟩

theorem recognized_center (L : Cells) (h : Faces.Recognized L) : ∃ q : Z4,∀ c ∈ L,q ∈ vertexKeys c := by
  obtain ⟨i,b,hi⟩ := h
  refine ⟨moveNum b ((Shared.Table.atlas i).center),?_⟩
  intro c hc
  have hm := (Faces.same_mem hi c).mp hc
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hm
  change moveNum b _ ∈ vertexKeys (move b d)
  rw [vertexKeys_move]
  exact Finset.mem_image.mpr ⟨(Shared.Table.atlas i).center,(Shared.Table.atlas i).center_mem d hd,rfl⟩

def connect (L : Cells) (h : Faces.Recognized L) (a b : Cell) (ha : a ∈ L) (hb : b ∈ L) :
    Connection L (nodeNum a 0) (nodeNum b 0) := by
  let q := Classical.choose (recognized_center L h)
  have hq : ∀ c ∈ L,q ∈ vertexKeys c := Classical.choose_spec (recognized_center L h)
  let pa := (memberStem a q (hq a ha)).mono (M:=L) (fun c hc => by
    have he := List.mem_singleton.mp hc
    rwa [he])
  let pb := (memberStem b q (hq b hb)).mono (M:=L) (fun c hc => by
    have he := List.mem_singleton.mp hc
    rwa [he])
  exact pa.trans pb.symm

end RauzyN4.Coloured.Common.KeyWords
