import RauzyN4.BoundedLoopTemplates

/-! The all-loop template operator is a self-map of a COMPLETE bounded
function space, even when the loop index set is uncountable. Exact child
inclusion supplies a uniform affine bound; there is no finite-index assumption. -/
noncomputable section
open Set Filter Topology
open scoped BoundedContinuousFunction
namespace RauzyN4.AllLoopFill
set_option maxHeartbeats 4000000
variable {S : Type*} [TopologicalSpace S] [DiscreteTopology S]
variable (D : BoundaryData S) (C : Carriers S)

theorem H_uniform_norm (x : R4) : ‖H x‖ ≤ ‖Hn 1‖*‖x‖ := (Hn 1).le_opNorm x

theorem Carriers.child_bound (s t : S) (l : Z4) (hl : C.child s t l) (x : R4) :
    ‖branchAffine l x‖ ≤ C.bound+‖Hn 1‖*(‖x‖+C.bound) := by
  obtain ⟨y,hy⟩ := C.nonempty t
  have hz := C.norm_le s (branchAffine l y) (C.child_subset s t l hl ⟨y,hy,rfl⟩)
  have he : branchAffine l x=branchAffine l y+H (x-y) := by
    have h := branchAffine_difference l x y
    rw [← h]
    abel
  rw [he]
  calc
    _ ≤ ‖branchAffine l y‖+‖H (x-y)‖ := norm_add_le _ _
    _ ≤ C.bound+‖Hn 1‖*‖x-y‖ := add_le_add hz (H_uniform_norm _)
    _ ≤ C.bound+‖Hn 1‖*(‖x‖+C.bound) := by
      apply add_le_add le_rfl
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_sub_le _ _).trans (add_le_add le_rfl (C.norm_le t y hy))

theorem family_norm_bound (F : Space D) (s : S) (x : Square) : ‖F.val s x‖ ≤ ‖F.val‖ :=
  (ContinuousMap.norm_coe_le_norm (F.val s) x).trans (BoundedContinuousFunction.norm_coe_le_norm F.val s)

theorem Rule.norm_bound {s : S} {f : Space D → R4} (h : Rule D C s f) (F : Space D) :
    ‖f F‖ ≤ C.bound+‖Hn 1‖*(‖F.val‖+C.bound) := by
  rcases h with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
  · rw [he F]
    exact (C.norm_le s v hv).trans (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _)
      (add_nonneg (norm_nonneg F.val) C.bound_nonneg)))
  · rw [he F]
    exact (C.child_bound s t l hl _).trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add (family_norm_bound D F t y) le_rfl) (norm_nonneg (Hn 1))))

variable (T : ∀ s,Template D C s (D.loop s) (Path.refl (D.base s)))

def templateFunctions (F : Space D) : Functions (S := S) :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun s => ((T s).run F).toHomotopy.toContinuousMap)
    (C.bound+‖Hn 1‖*(‖F.val‖+C.bound)) (fun s =>
      (ContinuousMap.norm_le _ (add_nonneg C.bound_nonneg
        (mul_nonneg (norm_nonneg (Hn 1)) (add_nonneg (norm_nonneg F.val) C.bound_nonneg)))).mpr (fun x => (T s).rule x |>.norm_bound D C F))

def templateOperator : Operator D where
  apply F := ⟨templateFunctions D C T F,by
    constructor
    · intro s t
      exact ⟨((T s).run F).apply_zero t,((T s).run F).apply_one t,
        ((T s).run F).source t,((T s).run F).target t⟩
    · intro s x
      rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
      · change (T s).run F x ∈ stablePlane
        have hf : (T s).run F x=v := he F
        rw [hf]
        exact C.plane s hv
      · change (T s).run F x ∈ stablePlane
        have hf : (T s).run F x=branchAffine l (F.val t y) := he F
        rw [hf]
        change total (proj l+H (F.val t y))=0
        rw [total_add]
        have hproj : total (proj l)=0 := total_P _
        have hh : total (H (F.val t y))=0 := H_mem_plane _
        rw [hproj,hh,add_zero]⟩
  difference F G s x := by
    rcases (T s).rule x with ⟨v,hv,he⟩|⟨t,l,y,hl,he⟩
    · left
      change (T s).run F x-(T s).run G x=0
      have hf : (T s).run F x=v := he F
      have hg : (T s).run G x=v := he G
      rw [hf,hg,sub_self]
    · right
      refine ⟨t,y,?_⟩
      change (T s).run F x-(T s).run G x=_
      have hf : (T s).run F x=branchAffine l (F.val t y) := he F
      have hg : (T s).run G x=branchAffine l (G.val t y) := he G
      rw [hf,hg,branchAffine_difference]

end RauzyN4.AllLoopFill
