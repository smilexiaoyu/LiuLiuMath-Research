import RauzyN4.R148ReachableRootMarkings
import RauzyN4.R148AmbientMacroStages

/-! A finite prefix-free stopping family in the genuine seven-edge tree.
The starting depth is arbitrary. Every leaf of the full depth m+8
partition has exactly one chosen ancestor of depth m+4 through m+8. -/

noncomputable section
open Set

namespace RauzyN4.R148ActualMarkedStopping

open R148LiteralMacroVertexOracle R148AmbientMacroStages R148GlobalFacetParents
open R148ReachableRootMarkings R148CompleteMacroContexts R148SteppedSurfaceProjection

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

abbrev Addr := R148LiteralMacroVertexOracle.Address

def Good (root : Addr) (n : ℕ) (t : Addr) : Prop :=
  ∃ s : StateId, Describes root n t s ∧ (kind s = 0 ∨ kind s = 2)

private theorem kind_le : ∀ s : StateId, kind s ≤ 3 := by decide

private structure Walk (root : Addr) (m : ℕ) (a : Addr) (s : StateId) (n : ℕ) (t : Addr) where
  node : ℕ → Addr
  tag : ℕ → StateId
  first_node : node 0 = a
  first_tag : tag 0 = s
  actual : ∀ k ≤ n, Describes root (m+k) (node k) (tag k)
  legal : ∀ k < n, MarkStep (tag k) (tag (k+1))
  suffix : ∀ k ≤ n, t ∈ tiles (node k) (n-k)

private theorem exists_walk {root : Addr} (vr : ValidFacet root.1 root.2) :
    ∀ (n m : ℕ) (a t : Addr) (s : StateId), Describes root m a s → t ∈ tiles a n →
      Nonempty (Walk root m a s n t) := by
  intro n
  induction n with
  | zero =>
    intro m a t s ha ht
    exact ⟨⟨fun _ => a,fun _ => s,rfl,rfl,fun k hk => by
      have eq : k = 0 := by omega
      simpa only [eq,Nat.add_zero] using ha,fun k hk => by omega,
      fun k hk => by simpa only [Nat.zero_sub] using ht⟩⟩
  | succ n ih =>
    intro m a t s hs ht
    have hsplit : t ∈ tiles a (1+n) := by simpa only [Nat.one_add] using ht
    obtain ⟨v,hv,hvt⟩ := (tiles_split a t 1 n).mp hsplit
    have hvo : v ∈ outgoing a := by simpa [tiles] using hv
    obtain ⟨e,he,ev⟩ := (mem_outgoing_iff _ _).mp hvo
    subst v
    let y : Addr := (step a.1 e,Coloured.edgeTarget e)
    have hsy := extend vr hs e he
    obtain ⟨r⟩ := ih (m+1) y t (childState s e) hsy hvt
    let node : ℕ → Addr | 0 => a | k+1 => r.node k
    let tag : ℕ → StateId | 0 => s | k+1 => r.tag k
    refine ⟨⟨node,tag,rfl,rfl,?_,?_,?_⟩⟩
    · intro k hk
      cases k with
      | zero => simpa only [Nat.add_zero] using hs
      | succ k =>
        have h := r.actual k (by omega)
        simpa only [show m+(k+1)=m+1+k by omega] using h
    · intro k hk
      cases k with
      | zero =>
        change MarkStep s (r.tag 0)
        rw [r.first_tag]
        exact ⟨e,he.trans hs.colour,rfl⟩
      | succ k => exact r.legal k (by omega)
    · intro k hk
      cases k with
      | zero => simpa only [Nat.sub_zero] using ht
      | succ k => exact (show t ∈ tiles (r.node k) ((n+1)-(k+1)) by
          rw [Nat.succ_sub_succ_eq_sub]; exact r.suffix k (by omega))

private theorem hits {root : Addr} {m : ℕ} {a : Addr} {s : StateId} {t : Addr}
    (r : Walk root m a s 8 t) : ∃ k, 4 ≤ k ∧ k ≤ 8 ∧ Good root (m+k) (r.node k) := by
  have proper (i : ℕ) (hi : i+4 ≤ 8) : kind (r.tag (i+4)) ≠ 1 :=
    proper_after_four (r.legal i (by omega)) (r.legal (i+1) (by omega))
      (r.legal (i+2) (by omega)) (r.legal (i+3) (by omega))
  have finish (i : ℕ) (hi : i+4 ≤ 8) (notbad : kind (r.tag (i+4)) ≠ 3) :
      Good root (m+(i+4)) (r.node (i+4)) := by
    refine ⟨r.tag (i+4),r.actual _ hi,?_⟩
    have lo := kind_le (r.tag (i+4))
    have p := proper i hi
    omega
  rcases good_within_four (r.legal 4 (by decide)) (r.legal 5 (by decide))
      (r.legal 6 (by decide)) (r.legal 7 (by decide)) with h | h | h | h | h
  · exact ⟨4,by decide,by decide,finish 0 (by decide) h⟩
  · exact ⟨5,by decide,by decide,finish 1 (by decide) h⟩
  · exact ⟨6,by decide,by decide,finish 2 (by decide) h⟩
  · exact ⟨7,by decide,by decide,finish 3 (by decide) h⟩
  · exact ⟨8,by decide,by decide,finish 4 (by decide) h⟩

theorem good_ancestor (root : Addr) (vr : ValidFacet root.1 root.2) (m : ℕ)
    (t : Addr) (ht : t ∈ tiles root (m+8)) :
    ∃ j, 4 ≤ j ∧ j ≤ 8 ∧ Good root (m+j) (ancestor t (8-j)) := by
  obtain ⟨a,ha,hat⟩ := (tiles_split root t m 8).mp ht
  obtain ⟨s,hs⟩ := registered_descendant root vr m a ha
  obtain ⟨r⟩ := exists_walk vr 8 m a t s hs hat
  obtain ⟨k,lo,hi,good⟩ := hits r
  have va := descendant_valid vr ((mem_tiles_iff _ _ _).mp (r.actual k hi).descendant)
  have eq := ancestor_of_descendant va ((mem_tiles_iff _ _ _).mp (r.suffix k hi))
  exact ⟨k,lo,hi,eq.symm ▸ good⟩

theorem ancestor_add (t : Addr) (a b : ℕ) :
    ancestor (ancestor t a) b = ancestor t (a+b) := by
  induction a generalizing t with
  | zero => simp only [Nat.zero_add]; rfl
  | succ a ih =>
    rw [show (a+1)+b=(a+b)+1 by omega]
    exact ih (parent t)

def First (root : Addr) (m : ℕ) (v : ℕ × Addr) : Prop :=
  Good root (m+v.1) v.2 ∧ ∀ j, 4 ≤ j → j < v.1 → ¬ Good root (m+j) (ancestor v.2 (v.1-j))

def cut (root : Addr) (m : ℕ) : Finset (ℕ × Addr) := by
  classical
  exact ((Finset.Icc 4 8).biUnion (fun j => (tiles root (m+j)).image (fun t => (j,t)))).filter (First root m)

theorem mem_cut_iff (root : Addr) (m : ℕ) (j : ℕ) (t : Addr) :
    (j,t) ∈ cut root m ↔ 4 ≤ j ∧ j ≤ 8 ∧ t ∈ tiles root (m+j) ∧ First root m (j,t) := by
  classical
  unfold cut
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨hu,first⟩
    obtain ⟨k,hk,ht⟩ := Finset.mem_biUnion.mp hu
    obtain ⟨r,hr,eq⟩ := Finset.mem_image.mp ht
    cases eq
    exact ⟨(Finset.mem_Icc.mp hk).1,(Finset.mem_Icc.mp hk).2,hr,first⟩
  · rintro ⟨lo,hi,ht,first⟩
    exact ⟨Finset.mem_biUnion.mpr ⟨j,Finset.mem_Icc.mpr ⟨lo,hi⟩,Finset.mem_image.mpr ⟨t,ht,rfl⟩⟩,first⟩

/-- This is the actual mixed-depth antichain. The unique parent is proved
on the genuine global ancestor address, including single-child delays. -/
theorem unique_stop (root : Addr) (vr : ValidFacet root.1 root.2) (m : ℕ)
    (t : Addr) (ht : t ∈ tiles root (m+8)) :
    ∃! v : ℕ × Addr, v ∈ cut root m ∧ t ∈ tiles v.2 (8-v.1) := by
  classical
  let Q (j : ℕ) := 4 ≤ j ∧ j ≤ 8 ∧ Good root (m+j) (ancestor t (8-j))
  have existsQ : ∃ j, Q j := good_ancestor root vr m t ht
  let j := Nat.find existsQ
  have h := Nat.find_spec existsQ
  change Q j at h
  let p := ancestor t (8-j)
  have vt := descendant_valid vr ((mem_tiles_iff _ _ _).mp ht)
  have down : t ∈ tiles p (8-j) := (mem_tiles_iff _ _ _).mpr (ancestor_reaches t vt _)
  have earlier (k : ℕ) (hk : 4 ≤ k) (before : k < j) : ¬Good root (m+k) (ancestor p (j-k)) := by
    intro g
    have sum : (8-j)+(j-k) = 8-k := by have h8 := h.2.1; omega
    have ga : Good root (m+k) (ancestor t (8-k)) := by
      change Good root (m+k) (ancestor (ancestor t (8-j)) (j-k)) at g
      simpa only [ancestor_add,sum] using g
    exact Nat.not_le_of_lt before (Nat.find_min' existsQ ⟨hk,by have hj := h.2.1; omega,ga⟩)
  have first : First root m (j,p) := ⟨h.2.2,earlier⟩
  obtain ⟨s,hs,_⟩ := h.2.2
  have mem := (mem_cut_iff root m j p).mpr ⟨h.1,h.2.1,hs.descendant,first⟩
  refine ⟨(j,p),⟨mem,down⟩,?_⟩
  rintro ⟨k,q⟩ ⟨inCut,dq⟩
  obtain ⟨lo,hi,hq,fq⟩ := (mem_cut_iff root m k q).mp inCut
  have vq := descendant_valid vr ((mem_tiles_iff _ _ _).mp hq)
  have eqQ := ancestor_of_descendant vq ((mem_tiles_iff _ _ _).mp dq)
  have qgood : Q k := ⟨lo,hi,eqQ.symm ▸ fq.1⟩
  have jk : j ≤ k := Nat.find_min' existsQ qgood
  have kj : k ≤ j := by
    by_contra! before
    apply fq.2 j h.1 before
    rw [← eqQ,ancestor_add,show (8-k)+(k-j)=8-j by omega]
    exact h.2.2
  have same := Nat.le_antisymm kj jk
  subst k
  exact Prod.ext rfl eqQ.symm

end RauzyN4.R148ActualMarkedStopping
