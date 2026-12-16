import RauzyN4.ArcAtlasSemantics

/-! Three exact macro-copies of one complete original triple contact.
Finite exits are absorbed by proved original endpoints, not discarded. -/
noncomputable section
open Set
attribute [local simp] Matrix.cons_val_two Matrix.cons_val_three
namespace RauzyN4
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem atlasChild_subset (e : Fin 58) :
    branchAffine (atlasLabel e) '' atlasSet (atlasTarget e) ⊆ atlasSet (atlasSource e) := by
  rintro x ⟨y,hy,hxy⟩
  exact (atlasSet_step _ _).mpr ⟨e,rfl,y,hy,hxy⟩

theorem atlas_single_edge (s : Fin 44) (e : Fin 58) (he : atlasSource e=s)
    (huniq : ∀ f : Fin 58,atlasSource f=s → f=e) :
    atlasSet s=branchAffine (atlasLabel e) '' atlasSet (atlasTarget e) := by
  ext x
  constructor
  · intro hx
    obtain ⟨f,hf,y,hy,hxy⟩ := (atlasSet_step _ _).mp hx
    have hh := huniq f hf
    subst f
    exact ⟨y,hy,hxy⟩
  · intro hx
    have hh := atlasChild_subset e hx
    rwa [he] at hh

theorem atlas17_unary : atlasSet 17=branchAffine ![1,0,-1,0] '' atlasSet 26 :=
  atlas_single_edge 17 26 (by decide) (by decide)

theorem atlas26_unary : atlasSet 26=branchAffine ![1,0,0,-1] '' atlasSet 9 :=
  atlas_single_edge 26 37 (by decide) (by decide)

theorem atlas9_unary : atlasSet 9=branchAffine ![1,0,0,-1] '' atlasSet 2 :=
  atlas_single_edge 9 14 (by decide) (by decide)

theorem atlas11_subset17 : atlasSet 11 ⊆ atlasSet 17 := by
  have he := finite_atlas_points_exact 8
  change atlasSet 11={thirdPoint (atlasEndNum 17 0)} at he
  rw [he]
  rintro x rfl
  exact atlasEnd_mem 17 0

theorem atlas23_subset20 : atlasSet 23 ⊆ atlasSet 20 := by
  have he := finite_atlas_points_exact 17
  change atlasSet 23={thirdPoint (atlasEndNum 20 0)} at he
  rw [he]
  rintro x rfl
  exact atlasEnd_mem 20 0

theorem atlas20_unary : atlasSet 20=branchAffine ![1,0,-1,1] '' atlasSet 17 := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,y,hy,hxy⟩ := (atlasSet_step _ _).mp hx
    have cases_e : e=29 ∨ e=30 := (by decide : ∀ e : Fin 58,atlasSource e=20 → e=29 ∨ e=30) e he
    rcases cases_e with rfl|rfl
    · exact ⟨y,atlas11_subset17 hy,hxy⟩
    · exact ⟨y,hy,hxy⟩
  · rintro ⟨y,hy,hxy⟩
    exact (atlasSet_step _ _).mpr ⟨30,by decide,y,hy,hxy⟩

def principalEdge : Fin 3 → Fin 58 := ![3,4,7]
def principalChild (k : Fin 3) : Set R4 :=
  branchAffine (atlasLabel (principalEdge k)) '' atlasSet (atlasTarget (principalEdge k))

theorem principal_children_cover : atlasSet 2=⋃ k : Fin 3,principalChild k := by
  ext x
  constructor
  · intro hx
    obtain ⟨e,he,y,hy,hxy⟩ := (atlasSet_step _ _).mp hx
    have cases_e : e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7 :=
      (by decide : ∀ e : Fin 58,atlasSource e=2 → e=3 ∨ e=4 ∨ e=5 ∨ e=6 ∨ e=7) e he
    rcases cases_e with rfl|rfl|rfl|rfl|rfl
    · exact mem_iUnion.mpr ⟨0,y,hy,hxy⟩
    · exact mem_iUnion.mpr ⟨1,y,hy,hxy⟩
    · exact mem_iUnion.mpr ⟨1,y,atlas23_subset20 hy,hxy⟩
    · exact mem_iUnion.mpr ⟨2,y,atlas11_subset17 hy,hxy⟩
    · exact mem_iUnion.mpr ⟨2,y,hy,hxy⟩
  · intro hx
    obtain ⟨k,hk⟩ := mem_iUnion.mp hx
    have he : atlasSource (principalEdge k)=2 := (by decide : ∀ k : Fin 3,atlasSource (principalEdge k)=2) k
    have hh := atlasChild_subset (principalEdge k) hk
    rwa [he] at hh

def macroAffine (n : ℕ) (l : Z4) (x : R4) : R4 := proj l+(H^[n]) x

theorem iterate_proj (n : ℕ) (q : Z4) : (H^[n]) (proj q)=proj ((integerM^[n]) q) := by
  simp only [proj,H_iterate_P,latticeVec_integerM_iterate]

theorem macroAffine_comp (n m : ℕ) (l q : Z4) (x : R4) :
    macroAffine n l (macroAffine m q x)=macroAffine (n+m) (l+(integerM^[n]) q) x := by
  simp only [macroAffine,iterate_add,iterate_proj,proj_add,Function.iterate_add_apply]
  abel

theorem branch_eq_macro (l : Z4) : branchAffine l=macroAffine 1 l := by
  funext x
  simp [branchAffine,macroAffine]

def principalTranslations : Fin 3 → Z4 := ![![3,2,1,0],![7,4,2,0],![4,2,1,0]]
def principalDepth : Fin 3 → ℕ := ![4,5,4]
def principalMap (k : Fin 3) : R4 → R4 := macroAffine (principalDepth k) (principalTranslations k)

theorem atlas17_macro : atlasSet 17=macroAffine 3 ![2,1,0,0] '' atlasSet 2 := by
  rw [atlas17_unary,atlas26_unary,atlas9_unary]
  simp only [branch_eq_macro,image_image]
  apply image_congr
  intro x _
  simp only [Function.comp_apply,macroAffine_comp]
  have he : (![1,0,-1,0] : Z4)+(integerM^[1]) (![1,0,0,-1]+(integerM^[1]) ![1,0,0,-1])=![2,1,0,0] := by decide
  change macroAffine 3 _ x=macroAffine 3 _ x
  rw [he]

theorem principal_child_macro (k : Fin 3) : principalChild k=principalMap k '' atlasSet 2 := by
  fin_cases k
  · change branchAffine ![0,0,0,0] '' atlasSet 17=macroAffine 4 ![3,2,1,0] '' atlasSet 2
    rw [atlas17_macro,branch_eq_macro,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,macroAffine_comp]
    have he : (![0,0,0,0] : Z4)+(integerM^[1]) ![2,1,0,0]=![3,2,1,0] := by decide
    rw [he]
  · change branchAffine ![0,0,0,0] '' atlasSet 20=macroAffine 5 ![7,4,2,0] '' atlasSet 2
    rw [atlas20_unary,atlas17_macro]
    simp only [branch_eq_macro,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,macroAffine_comp]
    have he : (![0,0,0,0] : Z4)+(integerM^[1]) (![1,0,-1,1]+(integerM^[1]) ![2,1,0,0])=![7,4,2,0] := by decide
    rw [he]
  · change branchAffine intE0 '' atlasSet 17=macroAffine 4 ![4,2,1,0] '' atlasSet 2
    rw [atlas17_macro,branch_eq_macro,image_image]
    apply image_congr
    intro x _
    simp only [Function.comp_apply,macroAffine_comp]
    have he : intE0+(integerM^[1]) ![2,1,0,0]=![4,2,1,0] := by decide
    rw [he]

/-- Full original principal contact, including every finite exit. -/
theorem principal_macro_equation : atlasSet 2=⋃ k : Fin 3,principalMap k '' atlasSet 2 := by
  calc
    atlasSet 2=⋃ k : Fin 3,principalChild k := principal_children_cover
    _=⋃ k : Fin 3,principalMap k '' atlasSet 2 := by simp only [principal_child_macro]

end RauzyN4
