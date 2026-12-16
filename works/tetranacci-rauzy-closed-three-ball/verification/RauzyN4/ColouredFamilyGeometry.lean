import RauzyN4.ColouredPairCoding

/-! List-based complete original coloured intersections and synchronous
children. Lists retain occurrences; equality of finite placement sets is
used only for a proved common translation, never for changing an overlap. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common
set_option maxHeartbeats 4000000
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three

abbrev Placement := Colour × Z4
abbrev Family := List Placement

def realize (L : Family) : Set R4 := {x | x ∈ stablePlane ∧ ∀ p ∈ L,x-proj p.2 ∈ tile p.1}
def sourceEdges (c : Colour) : List (Fin 7) := (List.finRange 7).filter (fun e => edgeSource e=c)
def rawPlace (p : Placement) (e : Fin 7) : Placement :=
  (edgeTarget e,carryNext p.2 (edgeDigit e) false)
def children : Family → List Family
  | [] => [[]]
  | p::L => (sourceEdges p.1).flatMap (fun e => (children L).map (fun T => rawPlace p e::T))

theorem sourceEdges_mem (c : Colour) (e : Fin 7) : e ∈ sourceEdges c ↔ edgeSource e=c := by
  simp [sourceEdges]

theorem rawPlace_identity (p : Placement) (e : Fin 7) :
    H (proj (rawPlace p e).2)=proj p.2+(if edgeDigit e then (1:ℝ) else 0) • v := by
  simpa only [rawPlace,proj,Bool.false_eq_true,ite_false,sub_zero] using carryNext_projection p.2 (edgeDigit e) false

theorem rawPlace_difference (p q : Placement) (a b : Fin 7) :
    (rawPlace q b).2-(rawPlace p a).2=carryNext (q.2-p.2) (edgeDigit b) (edgeDigit a) := by
  ext i
  fin_cases i <;> simp [rawPlace,carryNext] <;> ring

theorem children_origin {L T : Family} (hT : T ∈ children L) {q : Placement} (hq : q ∈ T) :
    ∃ p ∈ L,∃ e ∈ sourceEdges p.1,rawPlace p e=q := by
  induction L generalizing T with
  | nil => simp [children] at hT; subst T; simp at hq
  | cons p L ih =>
    obtain ⟨e,he,hEq⟩ := List.mem_flatMap.mp hT
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hEq
    rcases List.mem_cons.mp hq with rfl|hqu
    · exact ⟨p,by simp,e,he,rfl⟩
    · obtain ⟨r,hr,f,hf,hv⟩ := ih hU hqu
      exact ⟨r,List.mem_cons_of_mem p hr,f,hf,hv⟩

theorem rawPlace_forward (p : Placement) {x : R4} (hxP : x ∈ stablePlane)
    (hx : x-proj p.2 ∈ tile p.1) :
    ∃ e ∈ sourceEdges p.1,G x-proj (rawPlace p e).2 ∈ tile (rawPlace p e).1 := by
  obtain ⟨e,he,z,hz,hval⟩ := edge_preimage hx
  refine ⟨e,(sourceEdges_mem _ _).mpr he,?_⟩
  have hzP := originalTile_subset_plane (tile_subset _ hz)
  have hid : G x-proj (rawPlace p e).2=z := by
    apply H_injective_on_plane (stable_difference (G_mem_plane _) (total_P _)) hzP
    have hsub : H (G x-proj (rawPlace p e).2)=H (G x)-H (proj (rawPlace p e).2) := by simp [H,M_sub,P_sub]
    change H (G x-proj (rawPlace p e).2)=H z
    rw [hsub,H_G,P_eq_self hxP,rawPlace_identity]
    change (if edgeDigit e then (1:ℝ) else 0) • v+H z=x-proj p.2 at hval
    have hh : x=proj p.2+((if edgeDigit e then (1:ℝ) else 0) • v+H z) := by rw [hval]; abel
    rw [hh]
    abel
  rw [hid]
  exact hz

theorem rawPlace_reverse (p : Placement) (e : Fin 7) (he : e ∈ sourceEdges p.1)
    {y : R4} (hy : y-proj (rawPlace p e).2 ∈ tile (rawPlace p e).1) :
    H y-proj p.2 ∈ tile p.1 := by
  have hh := edge_image_subset e ⟨_,hy,rfl⟩
  rw [(sourceEdges_mem _ _).mp he] at hh
  have hid : digitMap (edgeDigit e) (y-proj (rawPlace p e).2)=H y-proj p.2 := by
    unfold digitMap
    have hsub : H (y-proj (rawPlace p e).2)=H y-H (proj (rawPlace p e).2) := by simp [H,M_sub,P_sub]
    rw [hsub,rawPlace_identity]
    abel
  rwa [hid] at hh

theorem children_forward (L : Family) {x : R4} (hx : x ∈ realize L) :
    ∃ T ∈ children L,G x ∈ realize T := by
  induction L with
  | nil => exact ⟨[],by simp [children],G_mem_plane _,by simp⟩
  | cons p L ih =>
    obtain ⟨e,he,hge⟩ := rawPlace_forward p hx.1 (hx.2 p (by simp))
    obtain ⟨T,hT,hg⟩ := ih ⟨hx.1,fun q hq => hx.2 q (List.mem_cons_of_mem _ hq)⟩
    refine ⟨rawPlace p e::T,List.mem_flatMap.mpr ⟨e,he,List.mem_map.mpr ⟨T,hT,rfl⟩⟩,hg.1,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hge
    · exact hg.2 q hq

theorem children_reverse (L : Family) {T : Family} (hT : T ∈ children L)
    {y : R4} (hy : y ∈ realize T) : H y ∈ realize L := by
  refine ⟨H_mem_plane _,?_⟩
  induction L generalizing T with
  | nil => simp
  | cons p L ih =>
    obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hT
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact rawPlace_reverse q e he (hy.2 _ (by simp))
    · exact ih hU ⟨hy.1,fun a ha => hy.2 a (List.mem_cons_of_mem _ ha)⟩ q hq

end RauzyN4.Coloured.Common
