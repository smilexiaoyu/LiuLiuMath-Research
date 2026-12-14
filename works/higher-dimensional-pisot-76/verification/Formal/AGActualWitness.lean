import AGInput

/-! The return and the permanently bad overlap occur in an explicitly built
legal full-plane tiling. The initial overlap is fixed before all depths. -/
noncomputable section
open Set
namespace Aperiodic76.Concrete

private theorem AC_zero_child : Path (rule K) AC 1 AC 0 := by
  have hp : Path (rule K) AC 0 AC 0 := .root
  have he : (AC,(0:P)) ∈ digits AC := by
    norm_num [digits,hDigits,vDigits,digitMap,eval,point]
    left
    rfl
  simpa [child,rule] using hp.next he

theorem levelFive_in_seed {i : Label} {x : P}
    (hp : Path (rule K) AC 5 i x) :
    (i,x-inflate (rule K) 6 seedPoint) ∈ seedTiling := by
  have h := AC_zero_child.append hp
  refine ⟨2,?_⟩
  simpa [seedStage] using h

theorem seed_actual_return : ∃ a b : P,
    (AC,a) ∈ seedTiling ∧ (AC,b) ∈ seedTiling ∧ returnVector=b-a := by
  refine ⟨point 1 (beta+1)-inflate (rule K) 6 seedPoint,
    point alpha (2*beta+1)-inflate (rule K) 6 seedPoint,
    levelFive_in_seed (witness_a K),levelFive_in_seed (witness_b K),?_⟩
  apply Complex.ext <;> simp [returnVector,point] <;> ring

theorem seed_true_overlap : ∃ a b x : P,
    (AC,a) ∈ seedTiling ∧ (AC,b) ∈ shift returnVector seedTiling ∧
    b-a=point 1 0 ∧ x-a ∈ interior (K AC) ∧ x-b ∈ interior (K AC) := by
  let o := inflate (rule K) 6 seedPoint
  let a := badLeft-o
  let b := badRight-o-returnVector
  let p := point (5/2) (beta/2)
  let x := a+p
  have ha : (AC,a) ∈ seedTiling := levelFive_in_seed (witness_c K)
  have hb0 : (AC,badRight-o) ∈ seedTiling := levelFive_in_seed (witness_d K)
  have hb : (AC,b) ∈ shift returnVector seedTiling := by
    simpa [shift,b] using hb0
  have hba : b-a=point 1 0 := by
    calc b-a=badRight-returnVector-badLeft := by dsimp [a,b]; abel
         _=point 1 0 := witness_shift
  have hx0 : x-a=p := by dsimp [x]; abel
  have hx1 : x-b=point (3/2) (beta/2) := by
    calc x-b=p-(b-a) := by dsimp [x]; abel
         _=point (3/2) (beta/2) := by
           rw [hba]
           apply Complex.ext <;> norm_num [p,point]
  refine ⟨a,b,x,ha,hb,hba,?_,?_⟩
  · rw [hx0]
    apply K_interior_core <;> norm_num [p,hLength,vLength]
    · linarith [two_lt_alpha]
    · linarith [beta_pos]
    · linarith [beta_pos]
  · rw [hx1]
    apply K_interior_core <;> norm_num [hLength,vLength]
    · linarith [two_lt_alpha]
    · linarith [beta_pos]
    · linarith [beta_pos]

/-- A single true overlap in the actual full-plane tiling stays noncoincident
    for all depths and all actual descendant choices on both sides. -/
theorem seed_permanent_true_overlap : ∃ a b x : P,
    (AC,a) ∈ seedTiling ∧ (AC,b) ∈ shift returnVector seedTiling ∧
    x-a ∈ interior (K AC) ∧ x-b ∈ interior (K AC) ∧
    ∀ (n : ℕ) (i j : Label) (u v : P),
      Path (rule K) AC n i u → Path (rule K) AC n j v →
      inflate (rule K) n b+v ≠ inflate (rule K) n a+u := by
  obtain ⟨a,b,x,ha,hb,hba,hx,hy⟩ := seed_true_overlap
  refine ⟨a,b,x,ha,hb,hx,hy,?_⟩
  intro n i j u v hp hq he
  apply path_anchors_ne hp hq
  have hs : inflate (rule K) n (point 1 0)=
      inflate (rule K) n b-inflate (rule K) n a := by
    rw [←hba,inflate_sub]
  rw [hs]
  linear_combination he

#print axioms seed_actual_return
#print axioms seed_true_overlap
#print axioms seed_permanent_true_overlap
end Aperiodic76.Concrete
