import RauzyN4.OriginalCofaceExactStrata

/-! Complete descendant cylinders certify exact singleton hit strata. Negative
pair tests are used only for cells of the SAME actual root level. No arbitrary
translated pair is rejected merely because its difference leaves a carry list. -/
noncomputable section
open Set
namespace RauzyN4.Coloured.Common.Cofaces.ExactStrata
open Faces Faces.Finite
set_option autoImplicit false
set_option maxHeartbeats 12000000

theorem fullFamily_same {A B : Cells} (h : sameCells A B) :
    SamePlacements (fullFamily A) (fullFamily B) := by
  apply Finset.ext
  intro p
  simp only [List.mem_toFinset,fullFamily,List.mem_flatMap,Faces.same_mem h]

theorem pairwiseCarries_same {L T : Family} (h : SamePlacements L T)
    (hc : PairwiseCarries T) : PairwiseCarries L := by
  have he (p : Placement) : p ∈ L ↔ p ∈ T := by
    simpa only [List.mem_toFinset] using
      Iff.of_eq (congrArg (fun s : Finset Placement => p ∈ s) h)
  intro p hp q hq
  exact hc p ((he p).mp hp) q ((he q).mp hq)

theorem pairwiseCarries_translated (b : Z4) (L : Family)
    (h : PairwiseCarries L) : PairwiseCarries (translated b L) := by
  intro p hp q hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hp
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
  change (b+c.2)-(b+a.2) ∈ binaryCarries
  simpa only [add_sub_add_left_eq_sub] using h a ha c hc

theorem actual_level_joint_viable (r : Fin 12) (n : ℕ) (A : Cells)
    (ha : A ≠ []) (hsub : ∀ c ∈ A, c ∈ level r n)
    (hp : (joint A).Nonempty) : Viable (fullFamily A) := by
  obtain ⟨i,b,he⟩ := all_level_cofaces r n A ha hsub hp
  have hc : PairwiseCarries (fullFamily A) := by
    apply pairwiseCarries_same (fullFamily_same he)
    rw [shifted_family]
    apply pairwiseCarries_translated
    exact pairwiseCarries_same (Table.row i).normalization (Data.config_carries _)
  obtain ⟨x,hx⟩ := hp
  have hx' : x ∈ realize (fullFamily A) := by rwa [← joint_eq_family]
  intro p hp q hq
  exact ⟨hc p hp q hq,actual_pair_rank hx' hp hq (hc p hp q hq)⟩

theorem actual_level_joint_empty_of_not_viable (r : Fin 12) (n : ℕ) (A : Cells)
    (ha : A ≠ []) (hsub : ∀ c ∈ A, c ∈ level r n)
    (hbad : ¬ Viable (fullFamily A)) : joint A = ∅ := by
  apply Set.not_nonempty_iff_eq_empty.mp
  exact fun hp => hbad (actual_level_joint_viable r n A ha hsub hp)

/-- Compressed full expansion, with every child checked at each step. -/
inductive FullExpansion (L : Cells) : ℕ → Cells → Prop where
  | zero : FullExpansion L 0 L
  | step {n : ℕ} {A B : Cells} : FullExpansion L n A →
      sameCells B (children A) → FullExpansion L (n+1) B

theorem FullExpansion.carrier_eq {L A : Cells} {n : ℕ}
    (E : FullExpansion L n A) : carrier L = (H^[n]) '' carrier A := by
  induction E with
  | zero => simp
  | @step n A B E h ih =>
    rw [ih,complete_children,← carrier_same h,image_image]
    congr 1

theorem FullExpansion.members_in_level {r : Fin 12} {k n : ℕ} {L A : Cells}
    (E : FullExpansion L n A) (hL : ∀ c ∈ L, c ∈ level r k) :
    ∀ c ∈ A, c ∈ level r (k+n) := by
  induction E with
  | zero => simpa using hL
  | @step n A B E h ih =>
    intro c hc
    have hc' := (same_mem h c).mp hc
    obtain ⟨p,hp,j,hj⟩ := (mem_children A c).mp hc'
    change c ∈ children (level r (k+n))
    exact (mem_children _ _).mpr ⟨p,ih p hp,j,hj⟩

theorem singleton_cylinder_exact (r : Fin 12) (c : Cell)
    (hc : c ∈ (rootCover r).members) (n : ℕ) (A B : Cells) (d : Cell)
    (EA : FullExpansion [c] n A)
    (EB : FullExpansion ((rootCover r).members.filter (fun e => decide (e ≠ c))) n B)
    (hd : d ∈ A) (hbad : ∀ e ∈ B, ¬ Viable (fullFamily [d,e])) :
    (exactStratum (rootCover r).members [c]).Nonempty := by
  have hA : ∀ e ∈ A, e ∈ level r n := by
    simpa using EA.members_in_level (r := r) (k := 0)
      (fun e he => by
        have he' : e = c := by simpa using he
        exact he' ▸ hc)
  have hB : ∀ e ∈ B, e ∈ level r n := by
    simpa using EB.members_in_level (r := r) (k := 0)
      (fun e he => (List.mem_filter.mp he).1)
  obtain ⟨y,hy⟩ := (placed_pathConnected d).nonempty
  have hz : (H^[n]) y ∈ placed c := by
    have hh : (H^[n]) y ∈ carrier [c] := by
      rw [EA.carrier_eq]
      exact ⟨y,mem_iUnion₂.mpr ⟨d,hd,hy⟩,rfl⟩
    simpa [carrier] using hh
  refine ⟨(H^[n]) y,⟨placed_plane c hz,?_⟩,?_⟩
  · intro e he
    have he' : e = c := by simpa using he
    exact he' ▸ hz
  · intro e he hze
    by_contra hec
    have hec' : e ≠ c := by simpa using hec
    have hb : (H^[n]) y ∈ carrier ((rootCover r).members.filter (fun e => decide (e ≠ c))) :=
      mem_iUnion₂.mpr ⟨e,List.mem_filter.mpr ⟨he,by simpa using hec'⟩,hze⟩
    rw [EB.carrier_eq] at hb
    obtain ⟨z,hzB,heq⟩ := hb
    obtain ⟨f,hf,hzf⟩ := mem_iUnion₂.mp hzB
    have hzy : z = y := H_iterate_injective n (placed_plane f hzf) (placed_plane d hy) heq
    subst z
    have hp : (joint [d,f]).Nonempty := by
      refine ⟨y,placed_plane d hy,?_⟩
      intro t ht; simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact hy
      · exact hzf
    apply hbad f hf
    exact actual_level_joint_viable r n [d,f] (by simp)
      (fun t ht => by
        simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
        rcases ht with ht | ht
        · simpa only [ht] using hA d hd
        · simpa only [ht] using hB f hf) hp

end RauzyN4.Coloured.Common.Cofaces.ExactStrata
