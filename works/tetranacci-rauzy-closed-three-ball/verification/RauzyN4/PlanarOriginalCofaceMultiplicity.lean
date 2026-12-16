import RauzyN4.PlanarOriginalEdgeCofaces

/-! The local count at one open edge of a coarse disk depends only
on whether its complete triple has two or three different old parents. -/
noncomputable section
open Set
namespace RauzyN4.PlanarOriginalCofaceMultiplicity
open PlanarOriginalEdgeCofaces PlanarOriginalGlobalFlags
open R148LiteralFrameRealization R148GlobalFacetParents R148AmbientMacroStages
set_option autoImplicit false

theorem add_third (e : Row 1) {a b : Addr} (ha : a∈e.val) (hb : b∈e.val) (ab : a≠b) :
    ∃ c, a≠c ∧ b≠c ∧ e.val={a,b,c} := by
  classical
  have r := e.property.2
  unfold rank at r
  have count : e.val.ncard=3 := by omega
  obtain ⟨x,hx⟩ := e.property.1
  have fin : e.val.Finite := hx ▸ name_finite 3 x
  have miss : ¬e.val ⊆ {a,b} := by
    intro sub
    have le := Set.ncard_le_ncard sub ((Set.finite_singleton b).insert a)
    rw [count,Set.ncard_pair ab] at le
    omega
  obtain ⟨c,hc,apart⟩ := Set.not_subset.mp miss
  have ac : a≠c := fun eq => apart (by simp [eq])
  have bc : b≠c := fun eq => apart (by simp [eq])
  have sub : ({a,b,c}:Set Addr)⊆e.val := insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have card : ({a,b,c}:Set Addr).ncard=3 := Set.ncard_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  exact ⟨c,ac,bc,(Set.eq_of_subset_of_ncard_le sub (by rw [count,card]) fin).symm⟩

theorem classification {g : Ambient} (hg : Advances g) (k r : ℕ) (old : Row 2) (e : Row 1)
    (inh : (cofaces g k r old e).Nonempty) :
    let C := cofaces g k r old e
    (C.Subsingleton ↔ (fun p : Addr => ancestor p r) '' e.val ≠ old.val) ∧
    ∀ U∈C, ∀ V∈C, U≠V → ∀ W∈C, W=U ∨ W=V := by
  classical
  have ord := old.property.2
  unfold rank at ord
  obtain ⟨s,t,st,parents⟩ := Set.ncard_eq_two.mp (show old.val.ncard=2 by omega)
  obtain ⟨U,hU⟩ := inh
  obtain ⟨a,ha,b,hb,pa,pb,_⟩ := (coface_iff hg k r old e st parents U).mp hU
  have ab : a≠b := by rintro rfl; exact st (pa.symm.trans pb)
  obtain ⟨c,ac,bc,three⟩ := add_third e ha hb ab
  have eq := list_cofaces hg k r old e st parents three pa pb
  let P : Set Addr := {a,b}
  let Q : Set Addr := {c,b}
  let R : Set Addr := {a,c}
  have pq : P≠Q := by
    intro same
    have h : a∈Q := same.subset (by simp [P])
    exact (mem_insert_iff.mp h).elim ac (fun z => ab (mem_singleton_iff.mp z))
  have pr : P≠R := by
    intro same
    have h : b∈R := same.subset (by simp [P])
    exact (mem_insert_iff.mp h).elim ab.symm (fun z => bc (mem_singleton_iff.mp z))
  have many (X Y : Set Addr) (hne : X≠Y) : ¬({X,Y}:Set (Set Addr)).Subsingleton :=
    fun small => hne (small (by simp) (by simp))
  have bound (X Y : Set Addr) : ∀ U∈({X,Y}:Set (Set Addr)), ∀ V∈({X,Y}:Set (Set Addr)),
      U≠V → ∀ W∈({X,Y}:Set (Set Addr)), W=U ∨ W=V := by
    simp only [mem_insert_iff,mem_singleton_iff]
    grind
  have oldImage : (fun p : Addr => ancestor p r) '' e.val={s,t,ancestor c r} := by
    rw [three,Set.image_insert_eq,Set.image_insert_eq,Set.image_singleton,pa,pb]
  change ((cofaces g k r old e).Subsingleton ↔ _) ∧ _
  rw [oldImage,parents,eq]
  by_cases cs : ancestor c r=s
  · have nt : ancestor c r≠t := fun ct => st (cs.symm.trans ct)
    simp only [if_pos cs,if_neg nt,union_empty]
    rw [cs]
    have co : ({P}:Set (Set Addr))∪{Q}={P,Q} := singleton_union
    have same : ({s,t,s}:Set Addr)={s,t} := by ext x; simp; tauto
    rw [co,same]
    exact ⟨⟨fun h => (many P Q pq h).elim,fun h => (h rfl).elim⟩,bound P Q⟩
  · by_cases ct : ancestor c r=t
    · simp only [if_neg cs,if_pos ct,union_empty]
      rw [ct]
      have co : ({P}:Set (Set Addr))∪{R}={P,R} := singleton_union
      have same : ({s,t,t}:Set Addr)={s,t} := by simp
      rw [co,same]
      exact ⟨⟨fun h => (many P R pr h).elim,fun h => (h rfl).elim⟩,bound P R⟩
    · simp only [if_neg cs,if_neg ct,union_empty]
      have diff : ({s,t,ancestor c r}:Set Addr)≠{s,t} := by
        intro eq
        have mem := eq.subset (by simp : ancestor c r∈({s,t,ancestor c r}:Set Addr))
        exact (mem_insert_iff.mp mem).elim cs (fun z => ct (mem_singleton_iff.mp z))
      exact ⟨⟨fun _ => diff,fun _ => subsingleton_singleton⟩,fun U u V v neq =>
        (neq (subsingleton_singleton u v)).elim⟩

end RauzyN4.PlanarOriginalCofaceMultiplicity
