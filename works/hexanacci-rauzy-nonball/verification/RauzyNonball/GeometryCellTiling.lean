import RauzyNonball.GeometryProjection
import RauzyNonball.GeometryTiling

/-! Coordinate charts for the interiors and shared facets of the projected cells. -/

open scoped Topology BigOperators
namespace RauzyNonball.Geometry
open Set
noncomputable section

variable {n p : ℕ}

private def sliceLift (i : Fin n) (c : ℝ) (y : Plane n) : Fin n → ℝ :=
  y.val + ((c-y.val i) / perronVector n i) • perronVector n

private theorem sliceLift_pin (i : Fin n) (c : ℝ) (y : Plane n) :
    sliceLift i c y i = c := by
  change y.val i + ((c-y.val i)/perronVector n i)*perronVector n i = c
  rw [div_mul_cancel₀ _ (perronVector_pos i).ne']
  ring

private theorem sliceLift_project {i : Fin n} {x : Fin n → ℝ} {c : ℝ} (hx : x i = c) :
    sliceLift i c (project n x) = x := by
  have hs : (c-(project n x).val i)/perronVector n i = ∑ j, x j := by
    apply (div_eq_iff (perronVector_pos i).ne').mpr
    change c-(x i-(∑ j, x j)*perronVector n i) = _
    rw [← hx]; ring
  rw [sliceLift,hs,project_val,sub_add_cancel]

private def sliceInsert (i : Fin n) (c : ℝ) (u : {j : Fin n // j ≠ i} → ℝ) (k : Fin n) : ℝ :=
  if h : k=i then c else u ⟨k,h⟩

/-- Erasing the fixed coordinate after lifting along the positive Perron direction
is a chart on the entire model plane. -/
def faceCoordinateChart (i : Fin n) (c : ℝ) : Plane n ≃ₜ ({j : Fin n // j ≠ i} → ℝ) where
  toFun y j := sliceLift i c y j.val
  invFun u := project n (sliceInsert i c u)
  left_inv y := by
    have he : sliceInsert i c (fun j => sliceLift i c y j.val) = sliceLift i c y := by
      funext k
      by_cases h : k=i
      · subst k; simp [sliceInsert,sliceLift_pin]
      · simp [sliceInsert,h]
    change project n (sliceInsert i c (fun j => sliceLift i c y j.val)) = y
    rw [he]
    simp [sliceLift]
  right_inv u := by
    funext j
    change sliceLift i c (project n (sliceInsert i c u)) j.val = u j
    rw [sliceLift_project (show sliceInsert i c u i = c by simp [sliceInsert])]
    simp [sliceInsert,j.property]
  continuous_toFun := by
    apply continuous_pi
    intro j
    change Continuous (fun y : Plane n => y.val j.val +
      ((c-y.val i)/perronVector n i)*perronVector n j.val)
    have ev (k : Fin n) : Continuous (fun y : Plane n => y.val k) :=
      (continuous_apply k).comp continuous_subtype_val
    exact (ev j.val).add (((continuous_const.sub (ev i)).div_const _).mul_const _)
  continuous_invFun := by
    apply (project n).continuous.comp
    apply continuous_pi
    intro k
    by_cases h : k=i
    · simpa only [sliceInsert,dif_pos h] using (continuous_const (y := c))
    · simpa only [sliceInsert,dif_neg h] using (continuous_apply (⟨k,h⟩ : {j : Fin n // j≠i}))

private def faceBox (z : Fin n → ℤ) (i : Fin n) : Set ({j : Fin n // j ≠ i} → ℝ) :=
  univ.pi fun j => Icc (z j.val : ℝ) ((z j.val:ℝ)+1)

private theorem chart_image_projectedCell (z : Fin n → ℤ) (i : Fin n) :
    (faceCoordinateChart i (z i:ℝ)) '' projectedCell n z i = faceBox z i := by
  ext u
  constructor
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩ j _
    change sliceLift i (z i:ℝ) (project n x) j.val ∈ _
    rw [sliceLift_project ((hx i).2.2 (Finset.mem_singleton_self _))]
    exact ⟨(hx j.val).1,(hx j.val).2.1⟩
  · intro hu
    let e := faceCoordinateChart i (z i:ℝ)
    refine ⟨e.symm u,⟨sliceInsert i (z i:ℝ) u,?_,rfl⟩,e.apply_symm_apply u⟩
    intro k
    by_cases h : k=i
    · subst k; simp [sliceInsert]
    · have h' := hu (⟨k,h⟩ : {j : Fin n // j≠i}) (mem_univ _)
      simpa [sliceInsert,h] using h'

theorem closure_interior_projectedCell (z : Fin n → ℤ) (i : Fin n) :
    closure (interior (projectedCell n z i)) = projectedCell n z i := by
  let e := faceCoordinateChart i (z i:ℝ)
  apply Set.image_injective.mpr e.injective
  rw [e.image_closure,e.image_interior,chart_image_projectedCell,faceBox,
    interior_pi_set finite_univ,closure_pi_set]
  apply pi_congr rfl
  intro j _
  rw [interior_Icc,closure_Ioo (by linarith)]

theorem interior_projectedCell_nonempty (z : Fin n → ℤ) (i : Fin n) :
    (interior (projectedCell n z i)).Nonempty := by
  apply Set.Nonempty.of_closure
  rw [closure_interior_projectedCell]
  exact ⟨_,_,corner_mem_cubicalFace z {i},rfl⟩

abbrev ActiveCellIndex (n : ℕ) :=
  {q : (Fin n → ℤ) × Fin n // ActiveFace n q.1 q.2}

/-- Local finiteness with each orientation indexed as an individual cell. -/
theorem locallyFinite_activeCells (p : ℕ) :
    LocallyFinite (fun q : ActiveCellIndex (p+1) => projectedCell (p+1) q.val.1 q.val.2) := by
  intro x
  obtain ⟨V,hV,hfin⟩ := locallyFinite_projected_faces p x
  have hprod := hfin.prod (finite_univ (α := Fin (p+1)))
  refine ⟨V,hV,(hprod.preimage (f := fun q : ActiveCellIndex (p+1) => q.val)
    Subtype.val_injective.injOn).subset ?_⟩
  rintro q ⟨y,hy,hyV⟩
  exact ⟨⟨y,mem_iUnion.mpr ⟨⟨q.val.2,q.property⟩,hy⟩,hyV⟩,mem_univ _⟩

private theorem strict_of_mem_cell_interior {z : Fin n → ℤ} {i : Fin n} {x : Fin n → ℝ}
    (hx : x ∈ lowerFace z i) (hy : project n x ∈ interior (projectedCell n z i))
    {j : Fin n} (hj : j≠i) : (z j:ℝ) < x j ∧ x j < (z j:ℝ)+1 := by
  let e := faceCoordinateChart i (z i:ℝ)
  have hs : e (project n x) ∈ e '' interior (projectedCell n z i) := ⟨_,hy,rfl⟩
  rw [e.image_interior,chart_image_projectedCell,faceBox,interior_pi_set finite_univ] at hs
  have hh := hs (⟨j,hj⟩ : {j : Fin n // j≠i}) (mem_univ _)
  change sliceLift i (z i:ℝ) (project n x) j ∈ interior (Icc (z j:ℝ) ((z j:ℝ)+1)) at hh
  rwa [sliceLift_project ((hx i).2.2 (Finset.mem_singleton_self _)),interior_Icc] at hh

theorem projectedCells_disjoint_interior {z w : Fin (p+1) → ℤ} {i j : Fin (p+1)}
    (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j) (hne : (z,i) ≠ (w,j)) :
    Disjoint (interior (projectedCell (p+1) z i)) (projectedCell (p+1) w j) := by
  apply Set.disjoint_left.mpr
  intro y h1 h2
  obtain ⟨x,⟨hxz,hxw⟩,rfl⟩ := (projectedCell_inter hz hw).le (show y ∈ projectedCell (p+1) z i ∩ projectedCell (p+1) w j from ⟨interior_subset h1,h2⟩)
  have hiz := (hxz i).2.2 (Finset.mem_singleton_self _)
  have hjw := (hxw j).2.2 (Finset.mem_singleton_self _)
  have hji : j = i := by
    by_contra h
    obtain ⟨hl,hr⟩ := strict_of_mem_cell_interior hxz h1 h
    rw [hjw] at hl hr
    have hlow : z j < w j := by exact_mod_cast hl
    have hhigh : w j < z j+1 := by exact_mod_cast hr
    omega
  subst j
  apply hne
  congr 1
  funext k
  by_cases hki : k=i
  · subst k; exact_mod_cast hiz.symm.trans hjw
  · obtain ⟨hl,hr⟩ := strict_of_mem_cell_interior hxz h1 hki
    have ha : (z k:ℝ) < (w k:ℝ)+1 := hl.trans_le (hxw k).2.1
    have hb : (w k:ℝ) < (z k:ℝ)+1 := (hxw k).1.trans_lt hr
    have hlow : z k < w k+1 := by exact_mod_cast ha
    have hhigh : w k < z k+1 := by exact_mod_cast hb
    omega

/-- A full projected elementary ridge shared by two active cells gives the
literal hinge bound on their integer corners. -/
theorem projected_ridge_hinge {a z w : Fin (p+1) → ℤ} {u v i j : Fin (p+1)}
    (huv : u≠v) (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j)
    (hsub : cubicalFace a {u,v} ⊆ lowerFace z i)
    (hshared : project (p+1) '' cubicalFace a {u,v} ⊆ projectedCell (p+1) w j) :
    nu (z-w) ≤ 1 := by
  apply nu_le_one_of_common_ridge (l := j) huv hsub
  intro x hx
  obtain ⟨t,ht,he⟩ := hshared ⟨x,hx,rfl⟩
  have hr := (rho_spec (Nat.succ_pos p)).1
  have hzx := (frontier_eq_stepped_faces hr x).mpr ⟨z,i,hz.1,hz.2,hsub hx⟩
  have hwt := (frontier_eq_stepped_faces hr t).mpr ⟨w,j,hw.1,hw.2,ht⟩
  have he' := (frontier_project_bijective p).1 (a₁ := ⟨t,hwt⟩) (a₂ := ⟨x,hzx⟩) he
  have htx : t = x := congrArg Subtype.val he'
  exact htx ▸ ht

/-- Corners whose level parents have hinge greater than one cannot share a
projected cubical facet at any finer depth. -/
theorem projected_descendant_facet_excluded {a z w : Fin (p+1) → ℤ} {u v i j : Fin (p+1)}
    (m : ℕ) (huv : u≠v) (hz : ActiveFace (p+1) z i) (hw : ActiveFace (p+1) w j)
    (hsub : cubicalFace a {u,v} ⊆ lowerFace z i)
    (hlarge : 1 < nu ((parent (rho (p+1)))^[m] z - (parent (rho (p+1)))^[m] w)) :
    ¬ project (p+1) '' cubicalFace a {u,v} ⊆ projectedCell (p+1) w j := by
  intro hs
  have hn := Nat.succ_pos p
  have hstrip {t : Fin (p+1) → ℤ} {k : Fin (p+1)} (h : ActiveFace (p+1) t k) :
      InStrip (rho (p+1)) t :=
    ⟨h.1,h.2.trans_le (weight_le_one (rho_spec hn).1.le (standard_root hn) k)⟩
  exact hlarge.not_ge ((nu_ancestor_le (half_lt_rho hn) (standard_root hn) (hstrip hz) (hstrip hw) m).trans
    (projected_ridge_hinge huv hz hw hsub hs))

def scaledCell (n m : ℕ) (q : ActiveCellIndex n) : Set (Plane n) :=
  (H n ^ m) '' projectedCell n q.val.1 q.val.2

theorem scaledCells_cover (p m : ℕ) : (⋃ q, scaledCell (p+1) m q) = univ := by
  apply eq_univ_of_forall
  intro y
  obtain ⟨t,ht⟩ := H_pow_surjective (p+1) m y
  obtain ⟨z,i,hzi,ht'⟩ := projectedCells_cover p t
  exact mem_iUnion.mpr ⟨⟨(z,i),hzi⟩,t,ht',ht⟩

theorem locallyFinite_scaledCells (p m : ℕ) : LocallyFinite (scaledCell (p+1) m) := by
  let e := HpowEquiv (p+1) m
  apply ((locallyFinite_activeCells p).preimage_continuous e.symm.continuous).subset
  rintro q x ⟨t,ht,he⟩
  change e t = x at he
  rw [← he]
  exact (show e.symm (e t) ∈ projectedCell (p+1) q.val.1 q.val.2 by simpa using ht)

theorem scaledCells_face_to_face (m : ℕ) {q t : ActiveCellIndex (p+1)}
    (hi : (scaledCell (p+1) m q ∩ scaledCell (p+1) m t).Nonempty) :
    ∃ (a : Fin (p+1) → ℤ) (s : Finset (Fin (p+1))),
      scaledCell (p+1) m q ∩ scaledCell (p+1) m t =
        (H (p+1) ^ m) '' (project (p+1) '' cubicalFace a s) := by
  have hinj : Function.Injective (H (p+1) ^ m) := (HpowEquiv (p+1) m).injective
  unfold scaledCell at hi ⊢
  rw [← image_inter hinj] at hi ⊢
  obtain ⟨a,s,he⟩ := projectedCells_face_to_face q.property t.property hi.of_image
  exact ⟨a,s,congrArg (fun A => (H (p+1) ^ m) '' A) he⟩

/-- A single vanishing bound controls the diameter of every cubical cell at level m. -/
theorem scaledCell_diameter_le (m : ℕ) (q : ActiveCellIndex (p+1)) :
    Metric.diam (scaledCell (p+1) m q) ≤ ‖meshMap (p+1) 0 m‖ := by
  let L := meshMap (p+1) 0 m
  apply Metric.diam_le_of_forall_dist_le L.opNorm_nonneg
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩
  have hxy : ‖x-y‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro k
    change |x k-y k| ≤ 1
    rw [abs_le]
    exact ⟨by linarith [(hx k).1,(hy k).2.1],by linarith [(hy k).1,(hx k).2.1]⟩
  have hh : dist (L x) (L y) ≤ ‖L‖ := by
    rw [dist_eq_norm,← map_sub]
    exact (L.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_left hxy L.opNorm_nonneg)
  simpa [L,meshMap] using hh

#print axioms scaledCells_cover
#print axioms locallyFinite_scaledCells
#print axioms scaledCells_face_to_face
#print axioms scaledCell_diameter_le
#print axioms faceCoordinateChart
#print axioms interior_projectedCell_nonempty
#print axioms locallyFinite_activeCells
#print axioms closure_interior_projectedCell
#print axioms projectedCells_disjoint_interior
#print axioms projected_ridge_hinge
#print axioms projected_descendant_facet_excluded
end
end RauzyNonball.Geometry
