import RauzyN4.Symbolic
import RauzyN4.Contraction

/-! The original infinite series, not a finite mesh and not a replacement tile. -/
noncomputable section
open Set Filter Topology
namespace RauzyN4
set_option maxHeartbeats 2000000

abbrev DigitsReal := ℕ → ℝ

def originalTerm (d : Digits) (k : ℕ) : R4 := (if d k then (1 : ℝ) else 0) • (H^[k]) v

def originalCode (d : Digits) : R4 := ∑' k, originalTerm d k

def originalPartial (d : Digits) (n : ℕ) : R4 := ∑ k ∈ Finset.range n, originalTerm d k

def originalTile : Set R4 := {x | ∃ d, Admissible d ∧ originalCode d=x}

theorem norm_term_le (d : Digits) (k : ℕ) : ‖originalTerm d k‖ ≤ ‖(H^[k]) v‖ := by
  cases h : d k <;> simp [originalTerm,h]

theorem summable_term (d : Digits) : Summable (originalTerm d) :=
  Summable.of_norm_bounded summable_majorant (fun k => (norm_term_le d k).trans (iterate_v_geometric k))

theorem continuous_term (k : ℕ) : Continuous (fun d : Digits => originalTerm d k) := by
  have hc : Continuous (fun a : Bool => if a then (1 : ℝ) else 0) := continuous_of_discreteTopology
  exact (hc.comp (continuous_apply k)).smul continuous_const

theorem continuous_originalCode : Continuous originalCode :=
  continuous_tsum continuous_term summable_majorant
    (fun k d => (norm_term_le d k).trans (iterate_v_geometric k))

theorem originalTile_isCompact : IsCompact originalTile :=
  admissible_isCompact.image continuous_originalCode

theorem originalTile_isClosed : IsClosed originalTile := originalTile_isCompact.isClosed

def totalLinear : R4 →ₗ[ℝ] ℝ where
  toFun := total
  map_add' := total_add
  map_smul' r x := total_smul r x

def totalContinuous : R4 →L[ℝ] ℝ :=
  ⟨totalLinear,by unfold totalLinear total; fun_prop⟩

theorem originalTerm_total (d : Digits) (n : ℕ) : total (originalTerm d n)=0 := by
  rw [originalTerm,total_smul]
  have h := iterate_mem_plane v_mem_plane n
  change total ((H^[n]) v)=0 at h
  rw [h,mul_zero]

theorem originalCode_mem_plane (d : Digits) : originalCode d ∈ stablePlane := by
  calc
    total (originalCode d)=∑' k,total (originalTerm d k) := totalContinuous.map_tsum (summable_term d)
    _ = 0 := by simp [originalTerm_total]

theorem originalTile_subset_plane : originalTile ⊆ stablePlane := by
  rintro x ⟨d,_,rfl⟩
  exact originalCode_mem_plane d

theorem originalTerm_shift (d : Digits) (n : ℕ) :
    (fun k => originalTerm d (k+n))=(fun k => Hn n (originalTerm (drop n d) k)) := by
  funext k
  simp only [Hn_apply,originalTerm,iterate_smul,← Function.iterate_add_apply,drop,Nat.add_comm k n]
  rfl

theorem originalCode_split (d : Digits) (n : ℕ) :
    originalCode d=originalPartial d n+(H^[n]) (originalCode (drop n d)) := by
  have hh := Summable.sum_add_tsum_nat_add n (summable_term d)
  rw [originalTerm_shift,← (Hn n).map_tsum (summable_term (drop n d))] at hh
  simpa only [Hn_apply,originalCode,originalPartial] using hh.symm

theorem partial_tendsto (d : Digits) : Tendsto (originalPartial d) atTop (𝓝 (originalCode d)) :=
  (summable_term d).hasSum.tendsto_sum_nat

@[simp] theorem code_zero : originalCode (fun _ => false)=0 := by simp [originalCode,originalTerm]

theorem zero_mem_tile : (0 : R4) ∈ originalTile := ⟨fun _ => false,admissible_zero,code_zero⟩

theorem code_cons (a : Bool) (d : Digits) :
    originalCode (cons a d)=(if a then (1 : ℝ) else 0) • v+H (originalCode d) := by
  have hs := originalCode_split (cons a d) 1
  simp only [originalPartial,Finset.sum_range_one,drop_one_cons,Function.iterate_one] at hs
  change originalCode (cons a d)=originalTerm (cons a d) 0+H (originalCode d) at hs
  exact hs

def f0 (z : R4) : R4 := H z

def f1 (z : R4) : R4 := v+H (H z)

def f2 (z : R4) : R4 := v+H (v+H (H z))

def f3 (z : R4) : R4 := v+H (v+H (v+H (H z)))

@[simp] theorem code_cons0 (d : Digits) : originalCode (cons false d)=f0 (originalCode d) := by
  simp [code_cons,f0]
@[simp] theorem code_cons10 (d : Digits) :
    originalCode (cons true (cons false d))=f1 (originalCode d) := by simp [code_cons,f1]
@[simp] theorem code_cons110 (d : Digits) :
    originalCode (cons true (cons true (cons false d)))=f2 (originalCode d) := by simp [code_cons,f2]
@[simp] theorem code_cons1110 (d : Digits) :
    originalCode (cons true (cons true (cons true (cons false d))))=f3 (originalCode d) := by simp [code_cons,f3]

theorem f0_mem {z : R4} (hz : z ∈ originalTile) : f0 z ∈ originalTile := by
  rcases hz with ⟨d,hd,rfl⟩
  exact ⟨cons false d,(admissible_cons_false_iff d).mpr hd,code_cons0 d⟩
theorem f1_mem {z : R4} (hz : z ∈ originalTile) : f1 z ∈ originalTile := by
  rcases hz with ⟨d,hd,rfl⟩
  exact ⟨cons true (cons false d),(admissible_cons10_iff d).mpr hd,code_cons10 d⟩
theorem f2_mem {z : R4} (hz : z ∈ originalTile) : f2 z ∈ originalTile := by
  rcases hz with ⟨d,hd,rfl⟩
  exact ⟨cons true (cons true (cons false d)),(admissible_cons110_iff d).mpr hd,code_cons110 d⟩
theorem f3_mem {z : R4} (hz : z ∈ originalTile) : f3 z ∈ originalTile := by
  rcases hz with ⟨d,hd,rfl⟩
  exact ⟨cons true (cons true (cons true (cons false d))),(admissible_cons1110_iff d).mpr hd,code_cons1110 d⟩

/-- Four complete return copies, with all legal infinite tails. -/
theorem originalTile_selfSimilarity :
    originalTile=f0 '' originalTile ∪ f1 '' originalTile ∪ f2 '' originalTile ∪ f3 '' originalTile := by
  apply Set.Subset.antisymm
  · rintro x ⟨d,hd,rfl⟩
    rcases address_cases hd with ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩ | ⟨e,he,rfl⟩
    · exact Or.inl (Or.inl (Or.inl ⟨originalCode e,⟨e,he,rfl⟩,(code_cons0 e).symm⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨originalCode e,⟨e,he,rfl⟩,(code_cons10 e).symm⟩))
    · exact Or.inl (Or.inr ⟨originalCode e,⟨e,he,rfl⟩,(code_cons110 e).symm⟩)
    · exact Or.inr ⟨originalCode e,⟨e,he,rfl⟩,(code_cons1110 e).symm⟩
  · rintro x (((⟨z,hz,rfl⟩|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)|⟨z,hz,rfl⟩)
    · exact f0_mem hz
    · exact f1_mem hz
    · exact f2_mem hz
    · exact f3_mem hz

def coding : Address → originalTile := fun d => ⟨originalCode d,⟨d,d.property,rfl⟩⟩

theorem coding_continuous : Continuous coding :=
  (continuous_originalCode.comp continuous_subtype_val).subtype_mk _

theorem coding_surjective : Function.Surjective coding := by
  rintro ⟨z,d,hd,hz⟩
  exact ⟨⟨d,hd⟩,Subtype.ext hz⟩

end RauzyN4
