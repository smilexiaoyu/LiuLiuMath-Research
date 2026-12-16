import RauzyN4.BingDiskCoincidence
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Order.Zorn

/-! Compact connected carriers for sphere labels. All continuous tests have
the same source. A carrier chosen for a parent works for every subsequent
refinement, including infinite trees of closed contractible target patches. -/
noncomputable section
open Set Topology Metric
namespace RauzyN4.BingNestedLabelCarriers
open BingSphereLabelBarrier (S2)
open BingDiskCoincidence
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3000000

def HitsTests {X D Y : Type*} [TopologicalSpace X] [TopologicalSpace D] [TopologicalSpace Y]
    (f : C(X,Y)) (j : C(D,Y)) (K : Set X) : Prop :=
  ∀ g : C(X,D), ∃ x ∈ K, f x = j (g x)

theorem exists_preconnected_hitsTests {X D Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] [TopologicalSpace D] [ContractibleSpace D] [TopologicalSpace Y] [T2Space Y]
    (f : C(X,Y)) (j : C(D,Y)) {K : Set X} (hK : IsClosed K) (hh : HitsTests f j K) :
    ∃ M ⊆ K, IsClosed M ∧ IsPreconnected M ∧ HitsTests f j M := by
  classical
  let S : Set (Set X) := {A | IsClosed A ∧ HitsTests f j A}
  obtain ⟨M,hMK,hM⟩ := zorn_superset_nonempty S (x := K) (hx := ⟨hK,hh⟩) (by
    intro c hc hchain hne
    let _ : Nonempty c := hne.to_subtype
    let A (i:c) : Set X := i.val
    have hclosed (i:c) : IsClosed (A i) := (hc i.property).1
    have htest (i:c) : HitsTests f j (A i) := (hc i.property).2
    refine ⟨⋂ i:c, A i, ⟨isClosed_iInter hclosed,?_⟩,fun d hd => iInter_subset A ⟨d,hd⟩⟩
    intro g
    let L (i:c) : Set X := A i ∩ {x | f x = j (g x)}
    have hL (i:c) : IsClosed (L i) := (hclosed i).inter
      (isClosed_eq f.continuous (j.continuous.comp g.continuous))
    have hLn (i:c) : (L i).Nonempty := by
      obtain ⟨x,hx,he⟩ := htest i g
      exact ⟨x,hx,he⟩
    have hdir : Directed (· ⊇ ·) L := by
      intro i k
      rcases hchain.total i.property k.property with h | h
      · exact ⟨i,Subset.rfl,inter_subset_inter h Subset.rfl⟩
      · exact ⟨k,inter_subset_inter h Subset.rfl,Subset.rfl⟩
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      L hdir hLn (fun i => (hL i).isCompact) hL
    exact ⟨x,mem_iInter.mpr (fun i => (mem_iInter.mp hx i).1),
      (mem_iInter.mp hx (Classical.choice inferInstance)).2⟩)
  have hm : IsClosed M ∧ HitsTests f j M := hM.prop
  refine ⟨M,hMK,hm.1,?_,hm.2⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed hm.1).mpr
  intro U V hU hV hcov hdis
  by_cases hu : HitsTests f j (M ∩ U)
  · have heq := hM.eq_of_le (y := M ∩ U) ⟨hm.1.inter hU,hu⟩ inter_subset_left
    exact Or.inl (heq ▸ (inter_subset_right : M ∩ U ⊆ U))
  right
  have hv : HitsTests f j (M ∩ V) := by
    by_contra hn
    unfold HitsTests at hu hn
    push Not at hu hn
    obtain ⟨g₀,h₀⟩ := hu
    obtain ⟨g₁,h₁⟩ := hn
    obtain ⟨p,hp⟩ := id_nullhomotopic D
    have h₀p : g₀.Homotopic (ContinuousMap.const X p) := hp.comp (ContinuousMap.Homotopic.refl g₀)
    have h₁p : g₁.Homotopic (ContinuousMap.const X p) := hp.comp (ContinuousMap.Homotopic.refl g₁)
    obtain ⟨H⟩ := h₀p.trans h₁p.symm
    obtain ⟨w,w₀,w₁,wr⟩ := exists_continuous_zero_one_of_isClosed hU hV hdis
    let t : C(X,unitInterval) := ⟨fun x => ⟨w x,wr x⟩,w.continuous.subtype_mk _⟩
    let g : C(X,D) := H.toContinuousMap.comp (t.prodMk (ContinuousMap.id X))
    obtain ⟨x,hx,he⟩ := hm.2 g
    change f x = j (H (t x,x)) at he
    rcases hcov hx with h | h
    · have ht : t x = 0 := Subtype.ext (w₀ h)
      rw [ht] at he
      exact h₀ x ⟨hx,h⟩ (he.trans (congrArg j (H.map_zero_left x)))
    · have ht : t x = 1 := Subtype.ext (w₁ h)
      rw [ht] at he
      exact h₁ x ⟨hx,h⟩ (he.trans (congrArg j (H.map_one_left x)))
  have heq := hM.eq_of_le (y := M ∩ V) ⟨hm.1.inter hV,hv⟩ inter_subset_left
  exact heq ▸ (inter_subset_right : M ∩ V ⊆ V)

def inclusion {Y : Type*} [TopologicalSpace Y] (D : Set Y) : C(D,Y) :=
  ⟨Subtype.val,continuous_subtype_val⟩

structure Carrier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) (D : Set Y) where
  points : Set X
  closed : IsClosed points
  connected : IsConnected points
  maps : MapsTo f points D
  tests : HitsTests f (inclusion D) points

theorem Carrier.image_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X,Y)} {D : Set Y} (C : Carrier f D) : f '' C.points = D := by
  refine Subset.antisymm C.maps.image_subset ?_
  intro y hy
  obtain ⟨x,hx,he⟩ := C.tests (ContinuousMap.const _ ⟨y,hy⟩)
  exact ⟨x,hx,he⟩

private theorem select_carrier {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) {D : Set Y} [ContractibleSpace D]
    {K : Set X} (hK : IsClosed K) (hm : MapsTo f K D) (ht : HitsTests f (inclusion D) K) :
    ∃ C : Carrier f D, C.points ⊆ K := by
  obtain ⟨M,hMK,hcl,hconn,htest⟩ := exists_preconnected_hitsTests f _ hK ht
  let y : D := Classical.choice inferInstance
  obtain ⟨x,hx,_⟩ := htest (ContinuousMap.const _ y)
  exact ⟨⟨M,hcl,⟨⟨x,hx⟩,hconn⟩,fun _ hx => hm (hMK hx),htest⟩,hMK⟩

theorem Carrier.child {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] {f : C(X,Y)} {D D' : Set Y} (C : Carrier f D)
    (hd : IsClosed D') (hsub : D' ⊆ D) [ContractibleSpace D'] :
    ∃ C' : Carrier f D', C'.points ⊆ C.points := by
  let K := C.points ∩ f ⁻¹' D'
  have test : HitsTests f (inclusion D') K := by
    intro g
    obtain ⟨x,hx,he⟩ := C.tests ((ContinuousMap.inclusion hsub).comp g)
    refine ⟨x,⟨hx,?_⟩,he⟩
    change f x ∈ D'
    exact (show f x = (g x : Y) from he) ▸ (g x).property
  obtain ⟨c,hc⟩ := select_carrier (D := D') f (C.closed.inter (hd.preimage f.continuous))
    (fun _ hx => hx.2) test
  exact ⟨c,hc.trans inter_subset_left⟩

theorem has_sphere_carrier {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    (r : C(X,S2)) (v : C(S2,X)) (h : (ContinuousMap.id S2).Homotopic (r.comp v))
    (D : Set S2) (hD : IsClosed D) [ContractibleSpace D] : Nonempty (Carrier r D) := by
  have hh : HitsTests r (inclusion D) (r ⁻¹' D) := by
    intro g
    obtain ⟨x,hx⟩ := meets_contractible_test r v h D g
    have hxin : r x ∈ D := hx ▸ (g x).property
    exact ⟨x,hxin,hx⟩
  obtain ⟨c,_⟩ := select_carrier (D := D) r (hD.preimage r.continuous) (fun _ hx => hx) hh
  exact ⟨c⟩

/-- Every node is chosen just once, before all of its descendants. -/
theorem Carrier.refine_tree {X Y I : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) (D : List I → Set Y)
    (hc : ∀ p, IsClosed (D p)) (hd : ∀ p, ContractibleSpace ↥(D p))
    (hsub : ∀ i p, D (i::p) ⊆ D p) (root : Carrier f (D [])) :
    ∃ C : ∀ p, Carrier f (D p), C [] = root ∧ ∀ i p, (C (i::p)).points ⊆ (C p).points := by
  let child (i : I) (p : List I) (m : Carrier f (D p)) := by
    letI := hd (i::p)
    exact m.child (hc (i::p)) (hsub i p)
  let C : (p : List I) → Carrier f (D p) := List.rec root (fun i p m => (child i p m).choose)
  exact ⟨C,rfl,fun i p => (child i p (C p)).choose_spec⟩
/-- A label in every patch of a single nested path has one point in all
its chosen carriers. No new point choices are made at successive depths. -/
theorem branch_fiber {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] (f : C(X,Y)) (D : ℕ → Set Y)
    (C : ∀ n, Carrier f (D n)) (hsub : ∀ n, (C (n+1)).points ⊆ (C n).points)
    {y : Y} (hy : ∀ n, y ∈ D n) : ∃ x, (∀ n, x ∈ (C n).points) ∧ f x = y := by
  let K (n : ℕ) := (C n).points ∩ f ⁻¹' {y}
  have hc (n : ℕ) : IsClosed (K n) := (C n).closed.inter (isClosed_singleton.preimage f.continuous)
  have hne (n : ℕ) : (K n).Nonempty := by
    obtain ⟨x,hx,he⟩ := (C n).image_eq.symm.subset (hy n)
    exact ⟨x,hx,he⟩
  have dec : Antitone K := antitone_nat_of_succ_le (fun n => inter_subset_inter (hsub n) Subset.rfl)
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    dec.directed_ge hne (fun n => (hc n).isCompact) hc
  exact ⟨x,fun n => (mem_iInter.mp hx n).1,(mem_iInter.mp hx 0).2⟩
end RauzyN4.BingNestedLabelCarriers
